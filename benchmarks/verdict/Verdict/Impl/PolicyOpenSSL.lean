import Verdict.Impl.PolicyCommon
import Verdict.Impl.UnicodeLower

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# Verdict.Impl.PolicyOpenSSL

Lean 4 port of `verdict/src/policy/openssl.rs` — the OpenSSL
X.509 path validation policy. Ports `verdict_old/Verdict/Policy/OpenSSL.lean`
into the new-format layout.

Note: OpenSSL has no policy environment — it is a **unit policy**
with fixed rules. The Verus source declares `struct Policy;` (a
unit struct) and the Lean API signatures therefore take no env
argument (unlike Chrome's `ChromePolicyEnv` or Firefox's
`FirefoxPolicyEnv`).

Shape:

* Curator-given: seven helper predicates (`checkCertKeyLevel`,
  `checkCertTime`, `checkCa`, `checkBasicConstraints`,
  `checkKeyUsage`, `checkSan`, `checkDuplicateExts`) live in
  `namespace Verdict.Policy.OpenSSL`. Each takes
  `Verdict.Policy.AbstractCertificate` (not the parser-layer
  `Verdict.Certificate`). `checkDuplicateExts` is a re-export of
  `Verdict.Policy.checkDuplicateExtensions`.
* Benchmark tasks: seven `!benchmark code` stubs
  (`opensslValidLeaf`, `opensslValidIntermediate`, `opensslValidRoot`,
  `opensslCheckNameConstraints`, `opensslCheckHostname`,
  `opensslLikelyIssued`, `opensslValidChain`) flat-namespaced under
  `Verdict` with matching `*Sig` type abbreviations. Signatures
  use `Verdict.Policy.PolicyTask` in place of Verus's `InternalTask`.

Upstream: `verdict/src/policy/openssl.rs`.
-/

/-! ## § 1  OpenSSL Helper Predicates (Curator-Given) -/

namespace Verdict.Policy.OpenSSL

open Verdict.Policy

/-- Check certificate key security level (≥80 bits ⟹ RSA ≥ 1024).
    Verus: `check_cert_key_level` (openssl.rs:128). -/
def checkCertKeyLevel (cert : AbstractCertificate) : Bool :=
  match cert.subjectKey with
  | .rsa modLength => modLength ≥ 1024
  | _ => true

/-- Check certificate time validity against current time.
    Verus: `check_cert_time` (openssl.rs:141). -/
def checkCertTime (cert : AbstractCertificate) (now : UInt64) : Bool :=
  cert.notBefore ≤ now && cert.notAfter > now

/-- OpenSSL CA classification (0=notCA, 1=CA, 2=other).
    Verus: `check_ca` (openssl.rs:158). -/
def checkCa (cert : AbstractCertificate) : UInt32 :=
  if cert.extKeyUsage.any (fun ku => !ku.keyCertSign) then 0
  else if cert.extBasicConstraints.any (fun bc => bc.isCA) then 1
  else if cert.extBasicConstraints.any (fun bc => !bc.isCA) then 0
  else if cert.version == 1 || cert.extKeyUsage.isSome then 2
  else 0

/-- Check basic constraints validity.
    Verus: `check_basic_constraints` (openssl.rs:174). -/
def checkBasicConstraints (cert : AbstractCertificate) : Bool :=
  match cert.extBasicConstraints with
  | none => true
  | some bc =>
    (match bc.pathLen with
     | some _ => bc.isCA && cert.extKeyUsage.any (fun ku => ku.keyCertSign)
     | none => true) &&
    (if bc.isCA then bc.critical == some true else true)

/-- Check key usage for CA vs end-entity.
    Verus: `check_key_usage` (openssl.rs:187). -/
def checkKeyUsage (cert : AbstractCertificate) : Bool :=
  match cert.extBasicConstraints with
  | some bc =>
    if bc.isCA then cert.extKeyUsage.isSome
    else match cert.extKeyUsage with
         | some ku => !ku.keyCertSign
         | none => true
  | none => match cert.extKeyUsage with
            | some ku => !ku.keyCertSign
            | none => true

/-- Check SAN is non-empty if present.
    Verus: `check_san` (openssl.rs:197). -/
def checkSan (cert : AbstractCertificate) : Bool :=
  match cert.extSubjectAltName with
  | none => true
  | some san => san.names.length > 0

/-- No duplicate extension OIDs — alias for `Verdict.Policy.checkDuplicateExtensions`. -/
def checkDuplicateExts := Verdict.Policy.checkDuplicateExtensions

end Verdict.Policy.OpenSSL

/-! ## § 2  API Signatures (DO NOT MODIFY) -/

namespace Verdict

/-- Verify a leaf certificate under OpenSSL policy.
    Verus: `valid_leaf` (openssl.rs ~350). -/
abbrev OpensslValidLeafSig :=
  Verdict.Policy.PolicyTask → Verdict.Policy.AbstractCertificate → Bool

/-- Verify an intermediate certificate under OpenSSL policy.
    Verus: `valid_intermediate` (openssl.rs ~380). -/
abbrev OpensslValidIntermediateSig :=
  Verdict.Policy.PolicyTask → Verdict.Policy.AbstractCertificate → Nat → Bool

/-- Verify a root certificate under OpenSSL policy.
    Verus: `valid_root` (openssl.rs ~410). -/
abbrev OpensslValidRootSig :=
  Verdict.Policy.PolicyTask → Verdict.Policy.AbstractCertificate → Nat → Bool

/-- Check name constraints across the OpenSSL chain.
    Verus: `check_name_constraints` in `openssl.rs`. -/
abbrev OpensslCheckNameConstraintsSig :=
  List Verdict.Policy.AbstractCertificate → Bool

/-- Check hostname against leaf certificate SAN.
    Verus: `check_hostname` (openssl.rs ~470). -/
abbrev OpensslCheckHostnameSig :=
  Verdict.Policy.AbstractCertificate → String → Bool

/-- OpenSSL `likely_issued`: DN match (normalized) + AKI check.
    Verus: `likely_issued` (openssl.rs:540). -/
abbrev OpensslLikelyIssuedSig :=
  Verdict.Policy.AbstractCertificate → Verdict.Policy.AbstractCertificate → Bool

/-- OpenSSL `valid_chain`: compose per-cert checks, name constraints,
    and hostname matching.
    Verus: `valid_chain` (openssl.rs:529). -/
abbrev OpensslValidChainSig :=
  List Verdict.Policy.AbstractCertificate → Verdict.Policy.PolicyTask → Bool

end Verdict

-- !benchmark @start global_aux
namespace Verdict.Policy.OpenSSL

private def checkAuthSubjectKeyId (cert : AbstractCertificate) (isRoot isLeaf : Bool) : Bool :=
  !(cert.extAuthorityKeyId.any fun aki => aki.critical == some true) &&
  !(cert.extSubjectKeyId.any fun ski => ski.critical == some true) &&
  if cert.version ≥ 2 then
    (isRoot || cert.extAuthorityKeyId.any (·.keyId.isSome)) &&
    (isLeaf || cert.extSubjectKeyId.isSome)
  else
    cert.allExts.isNone && cert.extAuthorityKeyId.isNone && cert.extSubjectKeyId.isNone &&
    cert.extExtendedKeyUsage.isNone && cert.extBasicConstraints.isNone &&
    cert.extKeyUsage.isNone && cert.extSubjectAltName.isNone && cert.extNameConstraints.isNone &&
    cert.extCertPolicies.isNone && cert.extAuthorityInfoAccess.isNone

private def checkPurpose (cert : AbstractCertificate) (isLeaf : Bool) : Bool :=
  (cert.extExtendedKeyUsage.all fun eku => eku.usages.contains .serverAuth) &&
  if isLeaf then
    cert.extKeyUsage.all fun ku => ku.digitalSignature || ku.keyEncipherment || ku.keyAgreement
  else
    checkCa cert == 1

private def checkUnhandledExtensions (cert : AbstractCertificate) : Bool :=
  let handled := [
    "2.16.840.1.113730.1.1", -- NetscapeCertType
    "2.5.29.15", -- KeyUsage
    "2.5.29.17", -- SubjectAltName
    "2.5.29.19", -- BasicConstraints
    "2.5.29.32", -- CertificatePolicies
    "2.5.29.31", -- CRLDistributionPoints
    "2.5.29.37", -- ExtendedKeyUsage
    "1.3.6.1.5.5.7.48.1.5", -- OCSPNoCheck
    "2.5.29.36", -- PolicyConstraints
    "1.3.6.1.5.5.7.1.14", -- ProxyCertInfo
    "2.5.29.30", -- NameConstraints
    "2.5.29.33", -- PolicyMappings
    "2.5.29.54" -- InhibitAnyPolicy
  ]
  cert.allExts.all fun exts => exts.all fun ext =>
    ext.critical != some true || handled.contains ext.oid

private def checkEmptySubject (cert : AbstractCertificate) : Bool :=
  !cert.subject.rdns.isEmpty ||
    ((cert.extSubjectAltName.any fun san => !san.names.isEmpty && san.critical == some true) &&
      (cert.extBasicConstraints.all fun bc => !bc.isCA) &&
      (cert.extKeyUsage.all fun ku => !ku.keyCertSign))

private def validCertCommon (task : PolicyTask) (cert : AbstractCertificate)
    (isLeaf isRoot : Bool) (depth : Nat) : Bool :=
  checkCertKeyLevel cert &&
  checkCertTime cert task.now &&
  checkBasicConstraints cert &&
  checkKeyUsage cert &&
  (if isLeaf then checkCa cert != 2 else checkCa cert == 1) &&
  !cert.issuer.rdns.isEmpty &&
  checkEmptySubject cert &&
  checkSan cert &&
  cert.sigAlgInner.bytes == cert.sigAlgOuter.bytes &&
  checkPurpose cert isLeaf &&
  checkAuthSubjectKeyId cert isRoot isLeaf &&
  (cert.extBasicConstraints.all fun bc => bc.pathLen.all fun pathLen =>
    pathLen ≥ (if isLeaf then 0 else Int.ofNat depth)) &&
  checkUnhandledExtensions cert &&
  checkDuplicateExts cert

private def sanHasDns (cert : AbstractCertificate) : Bool :=
  cert.extSubjectAltName.any fun san => san.names.any fun
    | .dnsName _ => true
    | _ => false

private def commonNames (cert : AbstractCertificate) : List String :=
  cert.subject.rdns.flatMap fun rdn => rdn.filterMap fun attr =>
    if attr.oid == "2.5.4.3" then some attr.value else none

private def matchDnsName (pattern name : String) : Bool :=
  pattern.isEmpty ||
  (name.length > pattern.length &&
    (pattern.startsWith "." || name.toList[name.length - pattern.length - 1]? == some '.') &&
    name.endsWith pattern) ||
  (name.length == pattern.length && UnicodeLower.stringLower pattern == UnicodeLower.stringLower name)

private def isGeneralSubtreeOf (constraint name : GeneralName) : Bool :=
  match constraint, name with
  | .dnsName pattern, .dnsName dns => matchDnsName pattern dns
  | .directoryName directory, .directoryName subject => isSubtreeOf directory subject true
  | .ipAddr range, .ipAddr addr => ipAddrInRange range addr
  | _, _ => false

private def matchesNameConstraints (nc : NameConstraints) (name : GeneralName) : Bool :=
  match name with
  | .otherName => false
  | _ =>
    let hasConstraint := match name with
      | .dnsName _ => nc.permitted.any fun
        | .dnsName _ => true
        | _ => false
      | .directoryName _ => nc.permitted.any fun
        | .directoryName _ => true
        | _ => false
      | .ipAddr _ => nc.permitted.any fun
        | .ipAddr _ => true
        | _ => false
      | _ => false
    (!hasConstraint || nc.permitted.any (isGeneralSubtreeOf · name)) &&
    !(nc.excluded.any (isGeneralSubtreeOf · name))

private def checkNameConstraints (nc : NameConstraints) (cert : AbstractCertificate)
    (isLeaf : Bool) : Bool :=
  let nameCount := cert.subject.rdns.length + (cert.extSubjectAltName.map (·.names.length)).getD 0
  let constraintCount := nc.permitted.length + nc.excluded.length
  (nameCount == 0 || constraintCount ≤ 1048576 / nameCount) &&
  matchesNameConstraints nc (.directoryName cert.subject) &&
  (cert.extSubjectAltName.all fun san => san.names.all (matchesNameConstraints nc)) &&
  (!isLeaf || sanHasDns cert || (commonNames cert).all fun cn =>
    matchesNameConstraints nc (.dnsName cn))

private def checkIssuerConstraints (subordinates : List (AbstractCertificate × Bool)) :
    List AbstractCertificate → Bool
  | [] => true
  | issuer :: rest =>
    (issuer.extNameConstraints.all fun nc => subordinates.all fun (cert, isLeaf) =>
      sameDN cert.subject cert.issuer true || checkNameConstraints nc cert isLeaf) &&
    checkIssuerConstraints ((issuer, false) :: subordinates) rest

private def matchesHostname (hostname pattern : String) : Bool :=
  (!pattern.startsWith "*." || (pattern.toList.drop 2).contains '.') &&
  matchName (UnicodeLower.stringLower pattern) hostname

end Verdict.Policy.OpenSSL
-- !benchmark @end global_aux

/-! ## § 3  OpenSSL Per-Certificate Verification (LLM Implements) -/

-- !benchmark @start code_aux def=opensslValidLeaf
-- !benchmark @end code_aux def=opensslValidLeaf

def Verdict.opensslValidLeaf : Verdict.OpensslValidLeafSig :=
-- !benchmark @start code def=opensslValidLeaf
  fun task cert => Verdict.Policy.OpenSSL.validCertCommon task cert true false 0
-- !benchmark @end code def=opensslValidLeaf

-- !benchmark @start code_aux def=opensslValidIntermediate
-- !benchmark @end code_aux def=opensslValidIntermediate

def Verdict.opensslValidIntermediate : Verdict.OpensslValidIntermediateSig :=
-- !benchmark @start code def=opensslValidIntermediate
  fun task cert depth => Verdict.Policy.OpenSSL.validCertCommon task cert false false depth
-- !benchmark @end code def=opensslValidIntermediate

-- !benchmark @start code_aux def=opensslValidRoot
-- !benchmark @end code_aux def=opensslValidRoot

def Verdict.opensslValidRoot : Verdict.OpensslValidRootSig :=
-- !benchmark @start code def=opensslValidRoot
  fun task cert depth => Verdict.Policy.OpenSSL.validCertCommon task cert false true depth
-- !benchmark @end code def=opensslValidRoot

-- !benchmark @start code_aux def=opensslCheckNameConstraints
-- !benchmark @end code_aux def=opensslCheckNameConstraints

def Verdict.opensslCheckNameConstraints : Verdict.OpensslCheckNameConstraintsSig :=
-- !benchmark @start code def=opensslCheckNameConstraints
  fun chain => match chain with
    | [] => true
    | leaf :: issuers => Verdict.Policy.OpenSSL.checkIssuerConstraints [(leaf, true)] issuers
-- !benchmark @end code def=opensslCheckNameConstraints

-- !benchmark @start code_aux def=opensslCheckHostname
-- !benchmark @end code_aux def=opensslCheckHostname

def Verdict.opensslCheckHostname : Verdict.OpensslCheckHostnameSig :=
-- !benchmark @start code def=opensslCheckHostname
  fun cert hostname =>
    let hostname := Verdict.UnicodeLower.stringLower hostname
    let matchesHost := Verdict.Policy.OpenSSL.matchesHostname hostname
    (cert.extSubjectAltName.any fun san => san.names.any fun
      | .dnsName dns => matchesHost dns
      | _ => false) ||
    (!Verdict.Policy.OpenSSL.sanHasDns cert && (Verdict.Policy.OpenSSL.commonNames cert).any matchesHost)
-- !benchmark @end code def=opensslCheckHostname

/-! ## § 4  OpenSSL Policy Composition (LLM Implements) -/

-- !benchmark @start code_aux def=opensslLikelyIssued
-- !benchmark @end code_aux def=opensslLikelyIssued

def Verdict.opensslLikelyIssued : Verdict.OpensslLikelyIssuedSig :=
-- !benchmark @start code def=opensslLikelyIssued
  fun issuer subject =>
    Verdict.Policy.sameDN issuer.subject subject.issuer true &&
    Verdict.Policy.checkAuthKeyId issuer subject
-- !benchmark @end code def=opensslLikelyIssued

-- !benchmark @start code_aux def=opensslValidChain
-- !benchmark @end code_aux def=opensslValidChain

def Verdict.opensslValidChain : Verdict.OpensslValidChainSig :=
-- !benchmark @start code def=opensslValidChain
  fun chain task => match chain with
    | [] => false
    | leaf :: issuers => match issuers.getLast? with
      | none => false
      | some root =>
        Verdict.opensslValidLeaf task leaf &&
        (issuers.dropLast.zipIdx.all fun (cert, depth) =>
          Verdict.opensslValidIntermediate task cert depth) &&
        Verdict.opensslValidRoot task root (issuers.length - 1) &&
        Verdict.opensslCheckNameConstraints chain &&
        (task.hostname.all (Verdict.opensslCheckHostname leaf))
-- !benchmark @end code def=opensslValidChain
