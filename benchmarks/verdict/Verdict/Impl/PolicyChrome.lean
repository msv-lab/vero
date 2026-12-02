import Verdict.Impl.PolicyCommon
import Verdict.Impl.UnicodeLower

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# Verdict.Impl.PolicyChrome

Lean 4 port of `verdict/src/policy/chrome.rs` — the Chrome
certificate-transparency and validation policy. Ports
`verdict_old/Verdict/Policy/Chrome.lean` into the new-format layout.

Shape:

* Curator-given: `ChromePolicyEnv` struct and the eight helper
  predicates (`isValidPki`, `isKnownRoot`, `leafDurationValid`,
  `notInCrl`, `strongSignature`, `keyUsageValid`,
  `extendedKeyUsageValid`, `sigAlgMatch`) live in
  `namespace Verdict.Policy.Chrome`. Each takes
  `Verdict.Policy.AbstractCertificate` (not the parser-layer
  `Verdict.Certificate`).
* Benchmark tasks: six `!benchmark code` stubs
  (`chromeCertVerifiedLeaf`, `chromeCertVerifiedIntermediate`,
  `chromeCertVerifiedRoot`, `chromeCheckAllNameConstraints`,
  `chromeLikelyIssued`, `chromeValidChain`) flat-namespaced under
  `Verdict` with matching `*Sig` type abbreviations. Signatures
  use `Verdict.Policy.PolicyTask` in place of Verus's
  `InternalTask`.

Upstream: `verdict/src/policy/chrome.rs`.
-/

namespace Verdict.Policy

/-! ## § 1  Chrome Policy Environment -/

/-- Chrome policy environment carrying root fingerprints and CRL data.
    Verus: `struct Policy` in `chrome.rs` internal module. -/
structure ChromePolicyEnv where
  /-- Public suffix list entries -/
  publicSuffix : List String
  /-- Certificate revocation list fingerprints -/
  crl : List String
  /-- Known root certificate fingerprints -/
  knownRoots : List String
  /-- Symantec root fingerprints (distrusted) -/
  symantecRoots : List String
  /-- Symantec exception fingerprints -/
  symantecExceptions : List String
  /-- India CCA trusted root fingerprints -/
  indiaTrusted : List String
  /-- India CCA restricted domains -/
  indiaDomains : List String
  /-- ANSSI trusted root fingerprints -/
  anssiTrusted : List String
  /-- ANSSI restricted domains -/
  anssiDomains : List String
  deriving Inhabited

end Verdict.Policy

/-! ## § 2  Chrome Helper Predicates (Curator-Given) -/

namespace Verdict.Policy.Chrome

open Verdict.Policy

/-- Valid PKI key type. Verus: `is_valid_pki` (chrome.rs:163). -/
def isValidPki (cert : AbstractCertificate) : Bool :=
  match cert.subjectKey with
  | .rsa modLength => modLength ≥ 1024
  | .dsa _ _ _ => false
  | .other => true

/-- Certificate fingerprint is in known roots list.
    Verus: `is_known_root` (chrome.rs:172). -/
def isKnownRoot (env : ChromePolicyEnv) (root : AbstractCertificate) : Bool :=
  env.knownRoots.any (· == root.fingerprint)

/-- Leaf certificate duration validity (tiered by issuance date).
    Verus: `leaf_duration_valid` (chrome.rs:178). -/
def leafDurationValid (cert : AbstractCertificate) : Bool :=
  cert.notBefore ≤ cert.notAfter && (
    let duration := cert.notAfter - cert.notBefore
    let july2012 : UInt64 := 1341100800
    let april2015 : UInt64 := 1427846400
    let march2018 : UInt64 := 1519862400
    let july2019 : UInt64 := 1561939200
    let sep2020 : UInt64 := 1598918400
    let tenYears : UInt64 := 315532800
    let sixtyMonths : UInt64 := 157852800
    let thirtyNineMonths : UInt64 := 102643200
    let eightTwentyFiveDays : UInt64 := 71280000
    let threeNinetyEightDays : UInt64 := 34387200
    (cert.notBefore < july2012 && cert.notAfter < july2019 && duration ≤ tenYears) ||
    (cert.notBefore ≥ july2012 && cert.notBefore < april2015 && duration ≤ sixtyMonths) ||
    (cert.notBefore ≥ april2015 && cert.notBefore < march2018 && duration ≤ thirtyNineMonths) ||
    (cert.notBefore ≥ march2018 && cert.notBefore < sep2020 && duration ≤ eightTwentyFiveDays) ||
    (cert.notBefore ≥ sep2020 && duration ≤ threeNinetyEightDays))

/-- Certificate not in CRL. Verus: `not_in_crl` (chrome.rs:202). -/
def notInCrl (env : ChromePolicyEnv) (cert : AbstractCertificate) : Bool :=
  env.crl.all (· != cert.fingerprint)

/-- Signature uses a strong algorithm (SHA-256+).
    Verus: `strong_signature` (chrome.rs:206). -/
def strongSignature (alg : String) : Bool :=
  alg == "1.2.840.10045.4.3.2" ||  -- ECDSA+SHA256
  alg == "1.2.840.10045.4.3.3" ||  -- ECDSA+SHA384
  alg == "1.2.840.10045.4.3.4" ||  -- ECDSA+SHA512
  alg == "1.2.840.113549.1.1.11" || -- RSA+SHA256
  alg == "1.2.840.113549.1.1.12" || -- RSA+SHA384
  alg == "1.2.840.113549.1.1.13" || -- RSA+SHA512
  alg == "1.2.840.113549.1.1.10"    -- RSA-PSS+SHA256

/-- Key usage valid per Chrome rules. Verus: `key_usage_valid` (chrome.rs:223). -/
def keyUsageValid (cert : AbstractCertificate) : Bool :=
  match cert.extKeyUsage with
  | none => true
  | some ku =>
    match cert.extBasicConstraints with
    | some bc => if bc.isCA then ku.keyCertSign
                 else !ku.keyCertSign && (ku.digitalSignature || ku.keyEncipherment || ku.keyAgreement)
    | none => !ku.keyCertSign && (ku.digitalSignature || ku.keyEncipherment || ku.keyAgreement)

/-- Extended key usage includes serverAuth or any.
    Verus: `extended_key_usage_valid` (chrome.rs:237). -/
def extendedKeyUsageValid (cert : AbstractCertificate) : Bool :=
  match cert.extExtendedKeyUsage with
  | none => true
  | some eku => eku.usages.any fun u => match u with
    | .serverAuth => true
    | .any => true
    | _ => false

/-- Inner/outer signature algorithm OIDs match.
    Verus: checked in `cert_verified_*`. -/
def sigAlgMatch (cert : AbstractCertificate) : Bool :=
  cert.sigAlgOuter.id == cert.sigAlgInner.id

end Verdict.Policy.Chrome

/-! ## § 3  API Signatures (DO NOT MODIFY) -/

namespace Verdict

/-- Verify a leaf certificate under Chrome policy.
    Verus: `cert_verified_leaf`. -/
abbrev ChromeCertVerifiedLeafSig :=
  Verdict.Policy.ChromePolicyEnv → Verdict.Policy.PolicyTask →
    Verdict.Policy.AbstractCertificate → Verdict.Policy.AbstractCertificate → Bool

/-- Verify an intermediate certificate under Chrome policy.
    Verus: `cert_verified_intermediate`. -/
abbrev ChromeCertVerifiedIntermediateSig :=
  Verdict.Policy.ChromePolicyEnv → Verdict.Policy.PolicyTask →
    Verdict.Policy.AbstractCertificate → Nat → Bool

/-- Verify a root certificate under Chrome policy.
    Verus: `cert_verified_root`. -/
abbrev ChromeCertVerifiedRootSig :=
  Verdict.Policy.ChromePolicyEnv → Verdict.Policy.PolicyTask →
    Verdict.Policy.AbstractCertificate → Verdict.Policy.AbstractCertificate → Nat → Bool

/-- Check name constraints across the chain.
    Verus: `check_all_name_constraints`. -/
abbrev ChromeCheckAllNameConstraintsSig :=
  List Verdict.Policy.AbstractCertificate → Bool

/-- Chrome `likely_issued`: compare the normalized issuer and subject DNs.
    Verus: `likely_issued`. -/
abbrev ChromeLikelyIssuedSig :=
  Verdict.Policy.AbstractCertificate → Verdict.Policy.AbstractCertificate → Bool

/-- Chrome `valid_chain`: validate a chain whose issuing relationships and
    trust anchor are established by the caller. -/
abbrev ChromeValidChainSig :=
  Verdict.Policy.ChromePolicyEnv → List Verdict.Policy.AbstractCertificate →
    Verdict.Policy.PolicyTask → Bool

end Verdict

-- !benchmark @start global_aux

namespace Verdict.Policy.Chrome

private def cleanName (name : String) : String :=
  let lower := Verdict.UnicodeLower.stringLower name
  if lower.endsWith "." then
    String.ofList (lower.toList.take (lower.length - 1))
  else
    lower

private def validName (name : String) : Bool :=
  if name.toList.any (· == '*') then
    name.length > 2 && name.startsWith "*." && !name.endsWith "." &&
      (name.toList.drop 2).contains '.'
  else
    !name.isEmpty && !name.endsWith "."

private def matchSanDomain (env : ChromePolicyEnv) (cert : AbstractCertificate)
    (hostname : String) : Bool :=
  cert.extSubjectAltName.any fun san =>
    let domain := Verdict.UnicodeLower.stringLower hostname
    let hasPublicSuffix := env.publicSuffix.any (fun pattern => matchName pattern domain)
    let valid := !san.names.isEmpty && san.names.all fun
      | .dnsName name => validName (cleanName name)
      | _ => true
    valid && san.names.any fun
      | .dnsName name =>
        let cleaned := cleanName name
        if hasPublicSuffix then cleaned == domain else matchName cleaned domain
      | _ => false

private def checkExtCritical (cert : AbstractCertificate) : Bool :=
  cert.allExts.all (·.all (fun ext => ext.critical.getD true))

private def checkUnhandledExtensions (cert : AbstractCertificate) : Bool :=
  let supported := ["2.5.29.19", "2.5.29.15", "2.5.29.37", "2.5.29.30", "2.5.29.17",
    "2.5.29.32", "2.5.29.33", "2.5.29.36", "2.5.29.54"]
  cert.allExts.all (·.all (fun ext => !ext.critical.getD false || supported.contains ext.oid))

private def checkAuthorityInfoAccess (cert : AbstractCertificate) : Bool :=
  cert.extAuthorityInfoAccess.all (fun aia => !aia.critical.getD false)

private def checkPathLength (cert : AbstractCertificate) (depth : Nat) : Bool :=
  cert.extBasicConstraints.all (·.pathLen.all (fun limit => (depth : Int) ≤ limit))

-- The version-2 check also discharges the unique-identifier version rule.
private def certVerifiedNonLeaf (cert : AbstractCertificate) (depth : Nat) : Bool :=
  cert.version == 2 &&
    isValidPki cert &&
    checkExtCritical cert &&
    checkDuplicateExtensions cert &&
    cert.sigAlgInner.bytes == cert.sigAlgOuter.bytes &&
    checkPathLength cert depth &&
    !cert.subject.rdns.isEmpty

private def validDnsNameConstraint (entry : GeneralName) : Bool :=
  match entry with
  | .dnsName name =>
    let cleaned := cleanName name
    !cleaned.isEmpty && !cleaned.endsWith "." && !cleaned.toList.any (· == '*')
  | _ => true

private def checkNameType {α : Type} (constraints : NameConstraints)
    (asName : GeneralName → Option α) (containsName : α → Bool) : Bool :=
  let permitted := constraints.permitted.filterMap asName
  let excluded := constraints.excluded.filterMap asName
  (permitted.isEmpty || permitted.any containsName) && !excluded.any containsName

private def checkDnsNameConstraints (constraints : NameConstraints) (name : String) : Bool :=
  let cleaned := cleanName name
  checkNameType constraints (fun
    | .dnsName value => some value
    | _ => none) (fun value => permitName value cleaned)

private def checkDirectoryNameConstraints (constraints : NameConstraints)
    (name : DistinguishedName) : Bool :=
  checkNameType constraints (fun
    | .directoryName value => some value
    | _ => none) (fun value => isSubtreeOf value name true)

private def checkIpAddrNameConstraints (constraints : NameConstraints)
    (addr : ByteArray) : Bool :=
  checkNameType constraints (fun
    | .ipAddr value => some value
    | _ => none) (fun value => ipAddrInRange value addr)

private def checkNameConstraints (issuer target : AbstractCertificate) : Bool :=
  issuer.extNameConstraints.all fun constraints =>
    constraints.permitted.all validDnsNameConstraint &&
    constraints.excluded.all validDnsNameConstraint &&
    (!constraints.permitted.isEmpty || !constraints.excluded.isEmpty) &&
    target.extSubjectAltName.all (fun san => san.names.all fun
      | .dnsName name => checkDnsNameConstraints constraints (cleanName name)
      | .directoryName name => checkDirectoryNameConstraints constraints name
      | .ipAddr addr => checkIpAddrNameConstraints constraints addr
      | .otherName => false
      | .unsupported => true) &&
    checkDirectoryNameConstraints constraints target.subject

private def validRootFingerprint (env : ChromePolicyEnv) (task : PolicyTask)
    (cert : AbstractCertificate) : Bool :=
  task.hostname.all fun hostname =>
    let domain := Verdict.UnicodeLower.stringLower hostname
    (!env.indiaTrusted.contains cert.fingerprint ||
      env.indiaDomains.any (fun pattern => matchName pattern domain)) &&
    (!env.anssiTrusted.contains cert.fingerprint ||
      env.anssiDomains.any (fun pattern => matchName pattern domain))

private def isBadSymantecRoot (env : ChromePolicyEnv) (root rootChild : AbstractCertificate) :
    Bool :=
  env.symantecRoots.contains root.fingerprint &&
    !env.symantecExceptions.contains rootChild.fingerprint

end Verdict.Policy.Chrome

open Verdict.Policy Verdict.Policy.Chrome

-- !benchmark @end global_aux

/-! ## § 4  Chrome Per-Certificate Verification (LLM Implements) -/

-- !benchmark @start code_aux def=chromeCertVerifiedLeaf
-- !benchmark @end code_aux def=chromeCertVerifiedLeaf

def Verdict.chromeCertVerifiedLeaf : Verdict.ChromeCertVerifiedLeafSig :=
-- !benchmark @start code def=chromeCertVerifiedLeaf
  fun env task cert root =>
    cert.version == 2 &&
    isValidPki cert &&
    cert.sigAlgInner.bytes == cert.sigAlgOuter.bytes &&
    cert.notBefore ≤ task.now && task.now ≤ cert.notAfter &&
    task.hostname.all (matchSanDomain env cert) &&
    checkDuplicateExtensions cert &&
    checkAuthorityInfoAccess cert &&
    (!isKnownRoot env root || leafDurationValid cert) &&
    (!cert.subject.rdns.isEmpty || cert.extSubjectAltName.any (·.critical == some true)) &&
    notInCrl env cert &&
    strongSignature cert.sigAlgInner.id &&
    keyUsageValid cert &&
    extendedKeyUsageValid cert &&
    checkExtCritical cert &&
    checkUnhandledExtensions cert &&
    checkPathLength cert 0
-- !benchmark @end code def=chromeCertVerifiedLeaf

-- !benchmark @start code_aux def=chromeCertVerifiedIntermediate
-- !benchmark @end code_aux def=chromeCertVerifiedIntermediate

def Verdict.chromeCertVerifiedIntermediate : Verdict.ChromeCertVerifiedIntermediateSig :=
-- !benchmark @start code def=chromeCertVerifiedIntermediate
  fun env task cert depth =>
    certVerifiedNonLeaf cert depth &&
    cert.extBasicConstraints.any (·.isCA) &&
    cert.notBefore ≤ task.now && task.now ≤ cert.notAfter &&
    checkAuthorityInfoAccess cert &&
    notInCrl env cert &&
    strongSignature cert.sigAlgInner.id &&
    keyUsageValid cert &&
    extendedKeyUsageValid cert &&
    checkUnhandledExtensions cert
-- !benchmark @end code def=chromeCertVerifiedIntermediate

-- !benchmark @start code_aux def=chromeCertVerifiedRoot
-- !benchmark @end code_aux def=chromeCertVerifiedRoot

def Verdict.chromeCertVerifiedRoot : Verdict.ChromeCertVerifiedRootSig :=
-- !benchmark @start code def=chromeCertVerifiedRoot
  fun env task cert rootChild depth =>
    certVerifiedNonLeaf cert depth &&
    cert.extKeyUsage.all (·.keyCertSign) &&
    cert.extAuthorityKeyId.all (fun aki => aki.issuer.isSome == aki.serial.isSome) &&
    validRootFingerprint env task cert &&
    !isBadSymantecRoot env cert rootChild
-- !benchmark @end code def=chromeCertVerifiedRoot

-- !benchmark @start code_aux def=chromeCheckAllNameConstraints
-- !benchmark @end code_aux def=chromeCheckAllNameConstraints

def Verdict.chromeCheckAllNameConstraints : Verdict.ChromeCheckAllNameConstraintsSig :=
-- !benchmark @start code def=chromeCheckAllNameConstraints
  fun chain =>
    !chain.isEmpty && (List.range (chain.length - 2)).all fun depth =>
      let index := depth + 1
      let issuer := chain[index]!
      (chain.take index).all (checkNameConstraints issuer)
-- !benchmark @end code def=chromeCheckAllNameConstraints

/-! ## § 5  Chrome Policy Composition (LLM Implements) -/

-- !benchmark @start code_aux def=chromeLikelyIssued
-- !benchmark @end code_aux def=chromeLikelyIssued

def Verdict.chromeLikelyIssued : Verdict.ChromeLikelyIssuedSig :=
-- !benchmark @start code def=chromeLikelyIssued
  fun issuer subject => sameDN issuer.subject subject.issuer true
-- !benchmark @end code def=chromeLikelyIssued

-- !benchmark @start code_aux def=chromeValidChain
-- !benchmark @end code_aux def=chromeValidChain

def Verdict.chromeValidChain : Verdict.ChromeValidChainSig :=
-- !benchmark @start code def=chromeValidChain
  fun env chain task =>
    chain.length ≥ 2 &&
      let root := chain[chain.length - 1]!
      let rootDepth := chain.length - 2
      Verdict.chromeCertVerifiedLeaf env task chain[0]! root &&
      (List.range rootDepth).all (fun depth =>
        Verdict.chromeCertVerifiedIntermediate env task chain[depth + 1]! depth) &&
      Verdict.chromeCertVerifiedRoot env task root chain[rootDepth]! rootDepth &&
      Verdict.chromeCheckAllNameConstraints chain
-- !benchmark @end code def=chromeValidChain
