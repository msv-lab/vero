import Verdict.Harness

/-!
# Firefox policy acceptance

Synthetic policy-layer certificate chains using the reserved `example.test` domain.
Each statement records a successful case of the pinned Firefox policy.
-/

open Verdict.Policy

namespace Verdict.FirefoxAcceptance

private def sha256WithRsa : SignatureAlgorithm :=
  ⟨"1.2.840.113549.1.1.11", "300D06092A864886F70D01010B0500"⟩

private def organizationDn : DistinguishedName :=
  ⟨[[⟨"2.5.4.6", "US"⟩], [⟨"2.5.4.10", "Example Test Lab"⟩]]⟩

private def named (commonName : String) : DistinguishedName :=
  ⟨organizationDn.rdns ++ [[⟨"2.5.4.3", commonName⟩]]⟩

private def certificate (fingerprint serial : String) (subject issuer : DistinguishedName) :
    AbstractCertificate :=
  { (default : AbstractCertificate) with
    fingerprint, serial, subject, issuer
    version := 2
    sigAlgInner := sha256WithRsa
    sigAlgOuter := sha256WithRsa
    notBefore := 1700000000
    notAfter := 1731622400
    subjectKey := .rsa 3072 }

private def withSan (cert : AbstractCertificate) (name : String) : AbstractCertificate :=
  { cert with
    extSubjectAltName := some ⟨none, [.dnsName name]⟩
    allExts := some (⟨"2.5.29.17", none⟩ :: cert.allExts.getD []) }

private def ca (cert : AbstractCertificate) (limit : Option Int) : AbstractCertificate :=
  { cert with
    extBasicConstraints := some ⟨some true, true, limit⟩
    allExts := some (⟨"2.5.29.19", some true⟩ :: cert.allExts.getD []) }

private def withCaKeyUsage (cert : AbstractCertificate) : AbstractCertificate :=
  { cert with
    extKeyUsage := some { (default : KeyUsage) with critical := some true, keyCertSign := true }
    allExts := some (⟨"2.5.29.15", some true⟩ :: cert.allExts.getD []) }

private def withSubjectKeyId (cert : AbstractCertificate) (keyId : String) : AbstractCertificate :=
  { cert with
    extSubjectKeyId := some ⟨none, keyId⟩
    allExts := some (⟨"2.5.29.14", none⟩ :: cert.allExts.getD []) }

private def withAuthorityKeyId (cert : AbstractCertificate) (identifier : AuthorityKeyIdentifier) :
    AbstractCertificate :=
  { cert with
    extAuthorityKeyId := some identifier
    allExts := some (⟨"2.5.29.35", identifier.critical⟩ :: cert.allExts.getD []) }

private def withNameConstraints (cert : AbstractCertificate) (permitted : List GeneralName) :
    AbstractCertificate :=
  { cert with
    extNameConstraints := some ⟨some true, permitted, []⟩
    allExts := some (⟨"2.5.29.30", some true⟩ :: cert.allExts.getD []) }

private def env : FirefoxPolicyEnv := ⟨[], [], [], [], [], [], []⟩
private def task : PolicyTask := ⟨some "www.example.test", .serverAuth, 1700000001⟩
private def rootName : DistinguishedName := named "Example Test Root"
private def issuingCaName : DistinguishedName := named "Example Test Issuing CA"
private def leafName : DistinguishedName := named "www.example.test"

private def cnLeaf : AbstractCertificate :=
  certificate "cn-leaf" "01" leafName issuingCaName

private def sanLeaf : AbstractCertificate :=
  withSan (certificate "san-leaf" "02" leafName issuingCaName) "www.example.test"

private def issuingCa : AbstractCertificate :=
  withCaKeyUsage (ca (certificate "issuing-ca" "03" issuingCaName rootName) (some 0))

private def root : AbstractCertificate :=
  withCaKeyUsage (ca (certificate "root" "04" rootName rootName) (some 6))

private def directLeaf : AbstractCertificate := { sanLeaf with issuer := rootName }

end Verdict.FirefoxAcceptance

open Verdict.FirefoxAcceptance

def spec_firefox_accepts_leaf_mixed_case_san (impl : RepoImpl) : Prop :=
  let leaf := withSan cnLeaf "WWW.Example.Test"
  impl.verdict.firefoxCertVerifiedLeaf env task leaf false = true

def spec_firefox_accepts_leaf_common_name (impl : RepoImpl) : Prop :=
  impl.verdict.firefoxCertVerifiedLeaf env task cnLeaf false = true

def spec_firefox_accepts_leaf_ev_18_months (impl : RepoImpl) : Prop :=
  let leaf := { sanLeaf with notAfter := sanLeaf.notBefore + 47347200 }
  impl.verdict.firefoxCertVerifiedLeaf env task leaf true = true

def spec_firefox_accepts_intermediate_path_limit_zero (impl : RepoImpl) : Prop :=
  impl.verdict.firefoxCertVerifiedIntermediate env task issuingCa sanLeaf 0 = true

def spec_firefox_accepts_intermediate_without_key_usage (impl : RepoImpl) : Prop :=
  let issuer := ca (certificate "legacy-issuing-ca" "05" issuingCaName rootName) (some 1)
  impl.verdict.firefoxCertVerifiedIntermediate env task issuer sanLeaf 0 = true

def spec_firefox_accepts_intermediate_rsa_2048 (impl : RepoImpl) : Prop :=
  let issuer := withCaKeyUsage (ca (certificate "rsa-issuing-ca" "07" issuingCaName rootName) (some 1))
  let issuer := { issuer with subjectKey := .rsa 2048 }
  impl.verdict.firefoxCertVerifiedIntermediate env task issuer sanLeaf 0 = true

def spec_firefox_accepts_root_depth_six (impl : RepoImpl) : Prop :=
  impl.verdict.firefoxCertVerifiedRoot env task root issuingCa sanLeaf 6 = true

def spec_firefox_accepts_root_without_path_limit (impl : RepoImpl) : Prop :=
  let anchor := withCaKeyUsage (ca (certificate "root-unlimited" "06" rootName rootName) none)
  impl.verdict.firefoxCertVerifiedRoot env task anchor issuingCa sanLeaf 1 = true

def spec_firefox_accepts_root_restricted_to_leaf_domain (impl : RepoImpl) : Prop :=
  let restricted := { env with
    anssiFingerprints := [root.fingerprint]
    anssiDomains := ["*.example.test"] }
  impl.verdict.firefoxCertVerifiedRoot restricted task root issuingCa sanLeaf 1 = true

def spec_firefox_accepts_name_constraints_singleton (impl : RepoImpl) : Prop :=
  impl.verdict.firefoxCheckAllNameConstraints [sanLeaf] = true

def spec_firefox_accepts_name_constraints_dns_subdomain (impl : RepoImpl) : Prop :=
  let constrained := withNameConstraints issuingCa [.dnsName ".example.test"]
  impl.verdict.firefoxCheckAllNameConstraints [sanLeaf, constrained] = true

def spec_firefox_accepts_name_constraints_directory_prefix (impl : RepoImpl) : Prop :=
  let constrained := withNameConstraints root [.directoryName organizationDn]
  impl.verdict.firefoxCheckAllNameConstraints [sanLeaf, issuingCa, constrained] = true

def spec_firefox_accepts_issuer_without_aki (impl : RepoImpl) : Prop :=
  let issuer := withSubjectKeyId issuingCa "9A02"
  impl.verdict.firefoxLikelyIssued issuer sanLeaf = true

def spec_firefox_accepts_issuer_key_id_without_serial (impl : RepoImpl) : Prop :=
  let issuer := withSubjectKeyId issuingCa "9A02"
  let leaf := withAuthorityKeyId sanLeaf ⟨none, some "9A02", none, none⟩
  impl.verdict.firefoxLikelyIssued issuer leaf = true

def spec_firefox_accepts_issuer_serial_without_ski (impl : RepoImpl) : Prop :=
  let leaf := withAuthorityKeyId sanLeaf
    ⟨none, none, some "Example Test Issuing CA", some issuingCa.serial⟩
  impl.verdict.firefoxLikelyIssued issuingCa leaf = true

def spec_firefox_accepts_chain_direct_to_root (impl : RepoImpl) : Prop :=
  impl.verdict.firefoxValidChain env [directLeaf, root] task = true

def spec_firefox_accepts_chain_one_intermediate (impl : RepoImpl) : Prop :=
  impl.verdict.firefoxValidChain env [sanLeaf, issuingCa, root] task = true

def spec_firefox_accepts_chain_without_hostname_task (impl : RepoImpl) : Prop :=
  let pathTask := { task with hostname := none }
  let issuer := { issuingCa with extBasicConstraints := some ⟨some true, true, some 1⟩ }
  impl.verdict.firefoxValidChain env [sanLeaf, issuer, root] pathTask = true
