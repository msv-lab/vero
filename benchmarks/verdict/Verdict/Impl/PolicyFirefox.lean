import Verdict.Impl.PolicyCommon
import Verdict.Impl.PolicyChrome

-- !benchmark @start imports
import Verdict.Impl.UnicodeLower
-- !benchmark @end imports

/-!
# Verdict.Impl.PolicyFirefox

Lean 4 port of `verdict/src/policy/firefox.rs` — the Firefox
NSS-based certificate validation policy. Ports
`verdict_old/Verdict/Policy/Firefox.lean` into the new-format layout.

Shape:

* Curator-given: `FirefoxPolicyEnv` struct and the five helper
  predicates (`checkEkuLeaf`, `checkKeyUsageLeaf`,
  `checkKeyUsageIntermediate`, `strongSignature`, `sigAlgMatch`)
  live in `namespace Verdict.Policy.Firefox`. The last two are
  re-exports of their Chrome counterparts. Each helper takes
  `Verdict.Policy.AbstractCertificate` (not the parser-layer
  `Verdict.Certificate`).
* Benchmark tasks: six `!benchmark code` stubs
  (`firefoxCertVerifiedLeaf`, `firefoxCertVerifiedIntermediate`,
  `firefoxCertVerifiedRoot`, `firefoxCheckAllNameConstraints`,
  `firefoxLikelyIssued`, `firefoxValidChain`) flat-namespaced under
  `Verdict` with matching `*Sig` type abbreviations. Signatures
  use `Verdict.Policy.PolicyTask` in place of Verus's
  `InternalTask`.

Upstream: `verdict/src/policy/firefox.rs`.
-/

namespace Verdict.Policy

/-! ## § 1  Firefox Policy Environment -/

/-- Firefox policy environment. Similar to Chrome but with different
    trust anchors and international certificate restrictions (Tubitak,
    ANSSI).  Verus: `struct Policy` in `firefox.rs` internal module. -/
structure FirefoxPolicyEnv where
  /-- Certificate revocation list fingerprints -/
  crl : List String
  /-- Symantec root fingerprints (distrusted) -/
  symantecRoots : List String
  /-- Symantec exception fingerprints -/
  symantecExceptions : List String
  /-- Tubitak root fingerprints (restricted issuer) -/
  tubitakFingerprints : List String
  /-- Tubitak restricted domains -/
  tubitakDomains : List String
  /-- ANSSI root fingerprints (restricted issuer) -/
  anssiFingerprints : List String
  /-- ANSSI restricted domains -/
  anssiDomains : List String
  deriving Inhabited

end Verdict.Policy

/-! ## § 2  Firefox Helper Predicates (Curator-Given) -/

namespace Verdict.Policy.Firefox

open Verdict.Policy

/-- Firefox leaf EKU check. Must have serverAuth, or no EKU extension.
    Verus: `check_eku_leaf` in `firefox.rs`. -/
def checkEkuLeaf (cert : AbstractCertificate) : Bool :=
  match cert.extExtendedKeyUsage with
  | none => true
  | some eku => eku.usages.any fun u => match u with
    | .serverAuth => true
    | _ => false

/-- Firefox leaf key usage check.
    Verus: `check_key_usage_leaf` in `firefox.rs`. -/
def checkKeyUsageLeaf (cert : AbstractCertificate) : Bool :=
  match cert.extKeyUsage with
  | none => true
  | some ku => ku.digitalSignature || ku.keyEncipherment || ku.keyAgreement

/-- Firefox intermediate key usage check. Must have keyCertSign.
    Verus: `check_key_usage_intermediate` in `firefox.rs`. -/
def checkKeyUsageIntermediate (cert : AbstractCertificate) : Bool :=
  match cert.extKeyUsage with
  | none => true
  | some ku => ku.keyCertSign

/-- Strong signature — re-export of Chrome's `strongSignature`.
    Verus: `strong_signature` (firefox.rs:180). -/
def strongSignature := Verdict.Policy.Chrome.strongSignature

/-- Signature algorithm OIDs match — re-export of Chrome's `sigAlgMatch`. -/
def sigAlgMatch := Verdict.Policy.Chrome.sigAlgMatch

end Verdict.Policy.Firefox

/-! ## § 3  API Signatures (DO NOT MODIFY) -/

namespace Verdict

/-- Verify a leaf certificate under Firefox policy. The extra `ev : Bool`
    flag distinguishes Extended-Validation leaves.
    Verus: `cert_verified_leaf` (firefox.rs:574). -/
abbrev FirefoxCertVerifiedLeafSig :=
  Verdict.Policy.FirefoxPolicyEnv → Verdict.Policy.PolicyTask →
    Verdict.Policy.AbstractCertificate → Bool → Bool

/-- Verify an intermediate certificate under Firefox policy.
    Verus: `cert_verified_intermediate` (firefox.rs:566). -/
abbrev FirefoxCertVerifiedIntermediateSig :=
  Verdict.Policy.FirefoxPolicyEnv → Verdict.Policy.PolicyTask →
    Verdict.Policy.AbstractCertificate → Verdict.Policy.AbstractCertificate →
    Nat → Bool

/-- Verify a root certificate under Firefox policy. Unlike Chrome, Firefox
    passes both the last intermediate and the leaf through so Tubitak/ANSSI
    domain restrictions can be enforced against the leaf.
    Verus: `cert_verified_root` (firefox.rs:440). -/
abbrev FirefoxCertVerifiedRootSig :=
  Verdict.Policy.FirefoxPolicyEnv → Verdict.Policy.PolicyTask →
    Verdict.Policy.AbstractCertificate → Verdict.Policy.AbstractCertificate →
    Verdict.Policy.AbstractCertificate → Nat → Bool

/-- Check name constraints across the chain.
    Verus: `check_all_name_constraints` (firefox.rs:615). -/
abbrev FirefoxCheckAllNameConstraintsSig :=
  List Verdict.Policy.AbstractCertificate → Bool

/-- Firefox `likely_issued`: exact (un-normalized) DN match + AKI check.
    Verus: `likely_issued` (firefox.rs:638). -/
abbrev FirefoxLikelyIssuedSig :=
  Verdict.Policy.AbstractCertificate → Verdict.Policy.AbstractCertificate → Bool

/-- Firefox `valid_chain`: compose per-cert checks + name constraints.
    Verus: `valid_chain` (firefox.rs:625). -/
abbrev FirefoxValidChainSig :=
  Verdict.Policy.FirefoxPolicyEnv → List Verdict.Policy.AbstractCertificate →
    Verdict.Policy.PolicyTask → Bool

end Verdict

-- !benchmark @start global_aux
open Verdict.Policy

private def firefoxValidPki (cert : AbstractCertificate) : Bool :=
  match cert.subjectKey with
  | .rsa modLength => modLength ≥ 2048
  | .dsa _ _ _ => false
  | .other => true

private def firefoxSignatureAllowed (cert : AbstractCertificate) : Bool :=
  ["1.2.840.10045.4.3.2", "1.2.840.10045.4.3.3", "1.2.840.10045.4.3.4",
    "1.2.840.113549.1.1.11", "1.2.840.113549.1.1.12", "1.2.840.113549.1.1.13"].contains
      cert.sigAlgInner.id

private def firefoxNotInCrl (env : FirefoxPolicyEnv) (cert : AbstractCertificate) : Bool :=
  !env.crl.contains cert.fingerprint

private def firefoxExtensionsAllowed (cert : AbstractCertificate) : Bool :=
  let supportedOids := ["2.5.29.9", "2.5.29.14", "2.5.29.15", "2.5.29.16", "2.5.29.17",
    "2.5.29.18", "2.5.29.19", "2.5.29.30", "2.5.29.31", "2.5.29.32", "2.5.29.33",
    "2.5.29.35", "2.5.29.36", "2.5.29.37", "1.3.6.1.5.5.7.1.1"]
  checkDuplicateExtensions cert &&
    cert.allExts.all (·.all fun ext => ext.critical != some true || supportedOids.contains ext.oid) &&
    cert.extSubjectKeyId.all (·.critical != some true)

private def firefoxInternationalValid (env : FirefoxPolicyEnv) (cert leaf : AbstractCertificate) :
    Bool :=
  let permitted (fingerprints domains : List String) (name : String) :=
    !fingerprints.contains cert.fingerprint || domains.any (fun pattern => matchName pattern name)
  leaf.extSubjectAltName.all fun san => san.names.all fun
    | .dnsName name =>
      permitted env.tubitakFingerprints env.tubitakDomains name &&
      permitted env.anssiFingerprints env.anssiDomains name
    | _ => true

private def firefoxVerifyNonLeaf (env : FirefoxPolicyEnv) (task : PolicyTask)
    (cert leaf : AbstractCertificate) (depth : Nat) : Bool :=
  match cert.extBasicConstraints with
  | none => false
  | some bc =>
    firefoxInternationalValid env cert leaf &&
      firefoxValidPki cert && depth ≤ 6 && bc.isCA &&
      bc.pathLen.all (fun limit => (depth : Int) ≤ limit) &&
      cert.sigAlgInner.bytes == cert.sigAlgOuter.bytes &&
      cert.notBefore ≤ task.now && task.now ≤ cert.notAfter &&
      Firefox.checkKeyUsageIntermediate cert &&
      cert.extAuthorityKeyId.all (·.critical != some true) &&
      !cert.subject.rdns.isEmpty && firefoxExtensionsAllowed cert
-- !benchmark @end global_aux

/-! ## § 4  Firefox Per-Certificate Verification (LLM Implements) -/

-- !benchmark @start code_aux def=firefoxCertVerifiedLeaf
private def firefoxValidDnsName (name : String) : Bool :=
  if name.toList.any (· == '*') then
    name.length > 2 && name.startsWith "*." && !name.endsWith "." &&
      (name.toList.drop 2).contains '.'
  else
    !name.isEmpty && !name.startsWith "." && !name.endsWith "."

private def firefoxHostnameMatches (cert : AbstractCertificate) (hostname : String) : Bool :=
  let domain := Verdict.UnicodeLower.stringLower hostname
  match cert.extSubjectAltName with
  | none =>
    cert.subject.rdns.any (·.any fun attr =>
      attr.oid == "2.5.4.3" && firefoxValidDnsName attr.value && matchName attr.value domain)
  | some san =>
    san.names.all (fun
      | .dnsName name => firefoxValidDnsName name
      | _ => true) &&
    san.names.any fun
      | .dnsName name => matchName (Verdict.UnicodeLower.stringLower name) domain
      | _ => false

private def firefoxLeafEkuAllowed (cert : AbstractCertificate) : Bool :=
  Firefox.checkEkuLeaf cert && cert.extExtendedKeyUsage.all (·.usages.all fun
    | .ocspSigning => false
    | _ => true)
-- !benchmark @end code_aux def=firefoxCertVerifiedLeaf

def Verdict.firefoxCertVerifiedLeaf : Verdict.FirefoxCertVerifiedLeafSig :=
-- !benchmark @start code def=firefoxCertVerifiedLeaf
  fun env task cert ev =>
    firefoxValidPki cert && task.hostname.all (firefoxHostnameMatches cert) &&
      cert.extBasicConstraints.all (!·.isCA) &&
      (!ev || (cert.notBefore ≤ cert.notAfter && cert.notAfter - cert.notBefore < 71712000)) &&
      firefoxNotInCrl env cert && cert.sigAlgInner.bytes == cert.sigAlgOuter.bytes &&
      cert.notBefore ≤ task.now && task.now ≤ cert.notAfter &&
      firefoxSignatureAllowed cert && Firefox.checkKeyUsageLeaf cert &&
      firefoxLeafEkuAllowed cert && firefoxExtensionsAllowed cert
-- !benchmark @end code def=firefoxCertVerifiedLeaf

-- !benchmark @start code_aux def=firefoxCertVerifiedIntermediate
-- !benchmark @end code_aux def=firefoxCertVerifiedIntermediate

def Verdict.firefoxCertVerifiedIntermediate : Verdict.FirefoxCertVerifiedIntermediateSig :=
-- !benchmark @start code def=firefoxCertVerifiedIntermediate
  fun env task cert leaf depth =>
    firefoxVerifyNonLeaf env task cert leaf depth &&
      firefoxNotInCrl env cert && firefoxSignatureAllowed cert && Firefox.checkEkuLeaf cert
-- !benchmark @end code def=firefoxCertVerifiedIntermediate

-- !benchmark @start code_aux def=firefoxCertVerifiedRoot
-- !benchmark @end code_aux def=firefoxCertVerifiedRoot

def Verdict.firefoxCertVerifiedRoot : Verdict.FirefoxCertVerifiedRootSig :=
-- !benchmark @start code def=firefoxCertVerifiedRoot
  fun env task cert interm leaf depth =>
    firefoxVerifyNonLeaf env task cert leaf depth &&
      !(env.symantecRoots.contains cert.fingerprint &&
        !env.symantecExceptions.contains interm.fingerprint && cert.notBefore < 1464739200)
-- !benchmark @end code def=firefoxCertVerifiedRoot

-- !benchmark @start code_aux def=firefoxCheckAllNameConstraints
private def firefoxValidConstraintName : GeneralName → Bool
  | .dnsName name => !name.isEmpty && !name.endsWith "." && !name.toList.any (· == '*')
  | _ => true

private def firefoxCheckMatchingConstraints (constraints : NameConstraints)
    (check : GeneralName → Option Bool) : Bool :=
  let permitted := constraints.permitted.filterMap check
  (permitted.isEmpty || permitted.any id) &&
    constraints.excluded.all (fun constraint => !(check constraint).getD false)

private def firefoxCheckDnsConstraints (constraints : NameConstraints) (name : String) : Bool :=
  firefoxCheckMatchingConstraints constraints fun
    | .dnsName limit => some (permitName limit name)
    | _ => none

private def firefoxCheckDirectoryConstraints (constraints : NameConstraints)
    (name : DistinguishedName) : Bool :=
  firefoxCheckMatchingConstraints constraints fun
    | .directoryName limit => some (isSubtreeOf limit name false)
    | _ => none

private def firefoxCheckIpConstraints (constraints : NameConstraints) (addr : ByteArray) : Bool :=
  firefoxCheckMatchingConstraints constraints fun
    | .ipAddr range => some (ipAddrInRange range addr)
    | _ => none

private def firefoxCheckSanConstraints (constraints : NameConstraints) : GeneralName → Bool
  | .dnsName name => firefoxCheckDnsConstraints constraints name
  | .directoryName name => firefoxCheckDirectoryConstraints constraints name
  | .ipAddr addr => firefoxCheckIpConstraints constraints addr
  | .otherName => false
  | .unsupported => true

private def firefoxCheckNameConstraints (issuer target : AbstractCertificate) (isLeaf : Bool) :
    Bool :=
  issuer.extNameConstraints.all fun constraints =>
    constraints.permitted.all firefoxValidConstraintName &&
      constraints.excluded.all firefoxValidConstraintName &&
      (!constraints.permitted.isEmpty || !constraints.excluded.isEmpty) &&
      firefoxCheckDirectoryConstraints constraints target.subject &&
      match target.extSubjectAltName with
      | some san => san.names.all (firefoxCheckSanConstraints constraints)
      | none =>
        !isLeaf || target.subject.rdns.all (·.all fun attr =>
          attr.oid != "2.5.4.3" || firefoxCheckDnsConstraints constraints attr.value)

private def firefoxCheckRemainingNameConstraints (leaf : AbstractCertificate) :
    List AbstractCertificate → List AbstractCertificate → Bool
  | _, [] => true
  | previous, issuer :: rest =>
    firefoxCheckNameConstraints issuer leaf true &&
      previous.all (fun target => firefoxCheckNameConstraints issuer target false) &&
      firefoxCheckRemainingNameConstraints leaf (issuer :: previous) rest
-- !benchmark @end code_aux def=firefoxCheckAllNameConstraints

def Verdict.firefoxCheckAllNameConstraints : Verdict.FirefoxCheckAllNameConstraintsSig :=
-- !benchmark @start code def=firefoxCheckAllNameConstraints
  fun chain => match chain with
    | [] => false
    | leaf :: rest => firefoxCheckRemainingNameConstraints leaf [] rest
-- !benchmark @end code def=firefoxCheckAllNameConstraints

/-! ## § 5  Firefox Policy Composition (LLM Implements) -/

-- !benchmark @start code_aux def=firefoxLikelyIssued
-- !benchmark @end code_aux def=firefoxLikelyIssued

def Verdict.firefoxLikelyIssued : Verdict.FirefoxLikelyIssuedSig :=
-- !benchmark @start code def=firefoxLikelyIssued
  fun issuer subject =>
    Verdict.Policy.sameDN issuer.subject subject.issuer false &&
      Verdict.Policy.checkAuthKeyId issuer subject
-- !benchmark @end code def=firefoxLikelyIssued

-- !benchmark @start code_aux def=firefoxValidChain
private def firefoxVerifyIssuers (env : FirefoxPolicyEnv) (task : PolicyTask)
    (leaf : AbstractCertificate) : AbstractCertificate → Nat → List AbstractCertificate → Bool
  | _, _, [] => false
  | previous, depth, issuer :: rest =>
    if rest.isEmpty then
      Verdict.firefoxCertVerifiedRoot env task issuer previous leaf depth
    else
      Verdict.firefoxCertVerifiedIntermediate env task issuer leaf depth &&
        firefoxVerifyIssuers env task leaf issuer (depth + 1) rest
-- !benchmark @end code_aux def=firefoxValidChain

def Verdict.firefoxValidChain : Verdict.FirefoxValidChainSig :=
-- !benchmark @start code def=firefoxValidChain
  fun env chain task => match chain with
    | leaf :: issuer :: rest =>
      Verdict.firefoxCertVerifiedLeaf env task leaf false &&
        firefoxVerifyIssuers env task leaf leaf 0 (issuer :: rest) &&
        Verdict.firefoxCheckAllNameConstraints chain
    | _ => false
-- !benchmark @end code def=firefoxValidChain
