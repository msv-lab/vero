import Verdict.Harness

/-!
# Verdict.Spec.PolicyOpenSSL

Specifications for OpenSSL-specific policy APIs (`opensslValidLeaf`,
`opensslValidIntermediate`, `opensslValidRoot`,
`opensslCheckNameConstraints`, `opensslCheckHostname`,
`opensslLikelyIssued`, `opensslValidChain`) and the curator-given
OpenSSL helper predicates (`Verdict.Policy.OpenSSL.checkCertKeyLevel`,
`checkCertTime`, `checkSan`, ...).

Each `spec_openssl_*` takes `impl : RepoImpl` and references the
OpenSSL APIs as `impl.verdict.openssl*`. Helper-predicate specs are
properties of fixed curator-given content and don't depend on
`impl`, but are parameterised on it for uniformity.

Note: OpenSSL has no policy environment — it is a unit policy with
fixed rules (unlike Chrome's `ChromePolicyEnv` or Firefox's
`FirefoxPolicyEnv`).

DO NOT MODIFY — this file is frozen curator-given content.

Upstream: `verdict/src/policy/openssl.rs` (ported from
`verdict_old/Verdict/Spec/Policy/OpenSSL.lean`).
-/

open Verdict.Policy

/-! ## § 1  OpenSSL validChain Decomposition -/

/-- OpenSSL `validChain` requires at least 2 certificates.
    Verus: `chain.len() >= 2` in `valid_chain` (openssl.rs:529). -/
def spec_openssl_valid_chain_min_length (impl : RepoImpl) : Prop :=
  ∀ (chain : List Verdict.Policy.AbstractCertificate)
    (task : Verdict.Policy.PolicyTask),
    impl.verdict.opensslValidChain chain task = true →
    chain.length ≥ 2

/-- OpenSSL `validChain` checks hostname when specified.
    Verus: `task.hostname matches Some(h) ==> check_hostname(chain[0], h)`
    in `valid_chain` (openssl.rs:529). -/
def spec_openssl_valid_chain_hostname (impl : RepoImpl) : Prop :=
  ∀ (chain : List Verdict.Policy.AbstractCertificate)
    (task : Verdict.Policy.PolicyTask) (hostname : String),
    impl.verdict.opensslValidChain chain task = true →
    task.hostname = some hostname →
    impl.verdict.opensslCheckHostname chain[0]! hostname = true

/-! ## § 2  OpenSSL likelyIssued Decomposition -/

/-- OpenSSL `likelyIssued` decomposes into normalized DN matching + AKI check.
    Verus: `sameDN(issuer.subject, subject.issuer, true) &&
            checkAuthKeyId(issuer, subject)` (openssl.rs:540). -/
def spec_openssl_likely_issued_decompose (impl : RepoImpl) : Prop :=
  ∀ (issuer subject : Verdict.Policy.AbstractCertificate),
    impl.verdict.opensslLikelyIssued issuer subject = true →
    Verdict.Policy.sameDN issuer.subject subject.issuer true = true ∧
    Verdict.Policy.checkAuthKeyId issuer subject = true

/-! ## § 3  OpenSSL Helper Predicate Properties (Curator-Given) -/

/-- `checkCertKeyLevel` accepts RSA keys ≥ 1024 bits. -/
def spec_openssl_check_cert_key_level_rsa (_impl : RepoImpl) : Prop :=
  ∀ (cert : Verdict.Policy.AbstractCertificate) (n : Nat),
    cert.subjectKey = .rsa n → n ≥ 1024 →
    Verdict.Policy.OpenSSL.checkCertKeyLevel cert = true

/-- `checkCertTime` validates time bounds correctly:
    accepts when `notBefore ≤ now < notAfter`. -/
def spec_openssl_check_cert_time_valid (_impl : RepoImpl) : Prop :=
  ∀ (cert : Verdict.Policy.AbstractCertificate) (now : UInt64),
    cert.notBefore ≤ now → cert.notAfter > now →
    Verdict.Policy.OpenSSL.checkCertTime cert now = true

/-- `checkSan` accepts certificates without a SAN extension. -/
def spec_openssl_check_san_none (_impl : RepoImpl) : Prop :=
  ∀ (cert : Verdict.Policy.AbstractCertificate),
    cert.extSubjectAltName = none →
    Verdict.Policy.OpenSSL.checkSan cert = true

/-! ## § 3  Acceptance Examples from the Pinned Policy -/

namespace Verdict.OpenSSLAcceptance

def dn (label : String) : DistinguishedName :=
  ⟨[[⟨"2.5.4.3", label⟩]]⟩

def task : PolicyTask := ⟨some "api.example.org", .serverAuth, 150⟩

def extensions (cert : AbstractCertificate) : AbstractCertificate :=
  let entries := ([
    cert.extAuthorityKeyId.map fun ext => Extension.mk "2.5.29.35" ext.critical,
    cert.extSubjectKeyId.map fun ext => Extension.mk "2.5.29.14" ext.critical,
    cert.extExtendedKeyUsage.map fun ext => Extension.mk "2.5.29.37" ext.critical,
    cert.extBasicConstraints.map fun ext => Extension.mk "2.5.29.19" ext.critical,
    cert.extKeyUsage.map fun ext => Extension.mk "2.5.29.15" ext.critical,
    cert.extSubjectAltName.map fun ext => Extension.mk "2.5.29.17" ext.critical,
    cert.extNameConstraints.map fun ext => Extension.mk "2.5.29.30" ext.critical
  ] : List (Option Extension)).filterMap id
  { cert with allExts := if entries.isEmpty then none else some entries }

def legacyLeaf : AbstractCertificate :=
  let sigAlg := SignatureAlgorithm.mk "1.2.840.113549.1.1.11" "300D06092A864886F70D01010B0500"
  { (default : AbstractCertificate) with
    version := 0
    serial := "03"
    subject := dn "api.example.org"
    issuer := dn "Example Issuer"
    sigAlgInner := sigAlg
    sigAlgOuter := sigAlg
    notBefore := 100
    notAfter := 200
    subjectKey := .rsa 2048 }

def dnsLeaf : AbstractCertificate :=
  extensions { legacyLeaf with
    version := 2
    extAuthorityKeyId := some ⟨none, some "issuer-key", none, none⟩
    extSubjectAltName := some ⟨none, [.dnsName "api.example.org"]⟩ }

def sanOnlyLeaf : AbstractCertificate :=
  extensions { dnsLeaf with
    subject := ⟨[]⟩
    extSubjectAltName := some ⟨some true, [.dnsName "api.example.org"]⟩ }

def intermediate (pathLimit : Option Int) : AbstractCertificate :=
  extensions { legacyLeaf with
    version := 2
    serial := "02"
    subject := dn "Example Issuer"
    issuer := dn "Example Root"
    subjectKey := .rsa 3072
    extAuthorityKeyId := some ⟨none, some "root-key", none, none⟩
    extSubjectKeyId := some ⟨none, "issuer-key"⟩
    extBasicConstraints := some ⟨some true, true, pathLimit⟩
    extKeyUsage := some { (default : KeyUsage) with critical := some true, keyCertSign := true } }

def root (pathLimit : Option Int) (withAki : Bool) : AbstractCertificate :=
  extensions { intermediate pathLimit with
    serial := "01"
    subject := dn "Example Root"
    subjectKey := .rsa 4096
    extAuthorityKeyId := if withAki then some ⟨none, some "root-key", none, none⟩ else none
    extSubjectKeyId := some ⟨none, "root-key"⟩ }

def constrainedIssuer (name : GeneralName) : AbstractCertificate :=
  extensions { intermediate (some 0) with extNameConstraints := some ⟨some true, [name], []⟩ }

def dnsConstraints : List AbstractCertificate :=
  [dnsLeaf, constrainedIssuer (.dnsName "example.org")]

def directoryConstraints : List AbstractCertificate :=
  let organization : Attribute := ⟨"2.5.4.10", "Example Organization"⟩
  let leaf := { dnsLeaf with
    subject := ⟨[[organization], [⟨"2.5.4.3", "api.example.org"⟩]]⟩ }
  [leaf, constrainedIssuer (.directoryName ⟨[[organization]]⟩)]

def ipConstraints : List AbstractCertificate :=
  let addr := ByteArray.mk #[192, 0, 2, 42]
  let subnet := ByteArray.mk #[192, 0, 2, 0, 255, 255, 255, 0]
  let leaf := extensions { dnsLeaf with
    extSubjectAltName := some ⟨none, [.dnsName "api.example.org", .ipAddr addr]⟩ }
  [leaf, constrainedIssuer (.ipAddr subnet)]

def wildcardLeaf : AbstractCertificate :=
  extensions { dnsLeaf with extSubjectAltName := some ⟨none, [.dnsName "*.example.org"]⟩ }

def normalizedIssuer : AbstractCertificate :=
  { intermediate none with subject := dn "  Example   Issuer " }

def leafWithIssuerSerial : AbstractCertificate :=
  extensions { dnsLeaf with extAuthorityKeyId := some ⟨none, some "issuer-key", none, some "02"⟩ }

def directChain : List AbstractCertificate :=
  let leaf := extensions { dnsLeaf with
    issuer := dn "Example Root"
    extAuthorityKeyId := some ⟨none, some "root-key", none, none⟩ }
  [leaf, root (some 1) false]

def delegatedChain : List AbstractCertificate :=
  [dnsLeaf, intermediate (some 0), root (some 1) true]

def taskWithoutHostname : PolicyTask := { task with hostname := none }

def chainWithoutHostname : List AbstractCertificate :=
  [dnsLeaf, intermediate none, root (some 1) true]

end Verdict.OpenSSLAcceptance

open Verdict.OpenSSLAcceptance in
def spec_openssl_leaf_accepts_legacy (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidLeaf task legacyLeaf = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_leaf_accepts_noncritical_san (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidLeaf task dnsLeaf = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_leaf_accepts_san_only (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidLeaf task sanOnlyLeaf = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_intermediate_accepts_unbounded_path (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidIntermediate task (intermediate none) 0 = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_intermediate_accepts_zero_path_limit (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidIntermediate task (intermediate (some 0)) 0 = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_intermediate_accepts_delegated_issuer (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidIntermediate task (intermediate (some 1)) 1 = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_root_accepts_absent_aki (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidRoot task (root (some 1) false) 0 = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_root_accepts_unbounded_path (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidRoot task (root none true) 0 = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_root_accepts_delegated_issuer (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidRoot task (root (some 1) true) 1 = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_name_constraints_accepts_dns (impl : RepoImpl) : Prop :=
  impl.verdict.opensslCheckNameConstraints dnsConstraints = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_name_constraints_accepts_directory (impl : RepoImpl) : Prop :=
  impl.verdict.opensslCheckNameConstraints directoryConstraints = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_name_constraints_accepts_ipv4 (impl : RepoImpl) : Prop :=
  impl.verdict.opensslCheckNameConstraints ipConstraints = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_hostname_accepts_case_difference (impl : RepoImpl) : Prop :=
  impl.verdict.opensslCheckHostname dnsLeaf "API.EXAMPLE.ORG" = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_hostname_accepts_cn (impl : RepoImpl) : Prop :=
  impl.verdict.opensslCheckHostname legacyLeaf "api.example.org" = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_hostname_accepts_wildcard (impl : RepoImpl) : Prop :=
  impl.verdict.opensslCheckHostname wildcardLeaf "api.example.org" = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_likely_issued_accepts_normalized_dn (impl : RepoImpl) : Prop :=
  impl.verdict.opensslLikelyIssued normalizedIssuer leafWithIssuerSerial = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_likely_issued_accepts_absent_aki (impl : RepoImpl) : Prop :=
  impl.verdict.opensslLikelyIssued (intermediate none) legacyLeaf = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_likely_issued_accepts_absent_aki_serial (impl : RepoImpl) : Prop :=
  impl.verdict.opensslLikelyIssued (intermediate none) dnsLeaf = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_chain_accepts_direct_root (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidChain directChain task = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_chain_accepts_delegated_issuer (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidChain delegatedChain task = true

open Verdict.OpenSSLAcceptance in
def spec_openssl_chain_accepts_optional_hostname (impl : RepoImpl) : Prop :=
  impl.verdict.opensslValidChain chainWithoutHostname taskWithoutHostname = true
