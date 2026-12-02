import Verdict.Harness

/-!
Acceptance checks for the Chrome policy in secure-foundations/verdict
at 9bc18bc5a287c1608dcb74a6eee7b9ca94a62b67. These inputs start at the
abstract policy layer with issuing relationships and trust anchors established.
-/

namespace Verdict.ChromeAcceptance

open Verdict.Policy

private def organization : Attribute :=
  { oid := "2.5.4.10", value := "Example Research" }

private def name (commonName : String) : DistinguishedName :=
  { rdns := [[organization], [{ oid := "2.5.4.3", value := commonName }]] }

private def signature : SignatureAlgorithm :=
  { id := "1.2.840.113549.1.1.11", bytes := "300D06092A864886F70D01010B0500" }

private def keyUsage (ca : Bool) : KeyUsage :=
  { critical := some true, digitalSignature := !ca, nonRepudiation := false
    keyEncipherment := !ca, dataEncipherment := false, keyAgreement := false
    keyCertSign := ca, crlSign := ca, encipherOnly := false, decipherOnly := false }

private def basicExtension : Extension := { oid := "2.5.29.19", critical := some true }
private def usageExtension : Extension := { oid := "2.5.29.15", critical := some true }
private def altNameExtension : Extension := { oid := "2.5.29.17", critical := none }
private def extUsageExtension : Extension := { oid := "2.5.29.37", critical := none }
private def constraintsExtension : Extension := { oid := "2.5.29.30", critical := some true }
private def authorityExtension : Extension := { oid := "2.5.29.35", critical := none }
private def subjectKeyExtension : Extension := { oid := "2.5.29.14", critical := none }
private def aiaExtension : Extension := { oid := "1.3.6.1.5.5.7.1.1", critical := none }

private def cert (fingerprint commonName issuerName : String) : AbstractCertificate :=
  { (default : AbstractCertificate) with
    fingerprint := fingerprint
    version := 2
    serial := fingerprint
    sigAlgOuter := signature
    sigAlgInner := signature
    notBefore := 1609459200
    notAfter := 1640995200
    issuer := name issuerName
    subject := name commonName
    subjectKey := .rsa 2048 }

private def issuingCA : AbstractCertificate :=
  { cert "02" "Issuing CA" "Root CA" with
    extBasicConstraints := some { critical := some true, isCA := true, pathLen := some 2 }
    extKeyUsage := some (keyUsage true)
    extSubjectKeyId := some { critical := none, keyId := "A1" }
    allExts := some [basicExtension, usageExtension, subjectKeyExtension] }

private def root : AbstractCertificate :=
  { cert "01" "Root CA" "Root CA" with
    extBasicConstraints := some { critical := some true, isCA := true, pathLen := some 2 }
    extKeyUsage := some (keyUsage true)
    extSubjectKeyId := some { critical := none, keyId := "A0" }
    allExts := some [basicExtension, usageExtension, subjectKeyExtension] }

private def serverUsage : ExtendedKeyUsage :=
  { critical := none, usages := [.serverAuth] }

private def serverCert (issuerName issuerKeyId : String) (dnsNames : List GeneralName) :
    AbstractCertificate :=
  { cert "03" "server.example.test" issuerName with
    extKeyUsage := some (keyUsage false)
    extExtendedKeyUsage := some serverUsage
    extSubjectAltName := some { critical := none, names := dnsNames }
    extAuthorityKeyId := some {
      critical := none, keyId := some issuerKeyId, issuer := none, serial := none }
    extAuthorityInfoAccess := some { critical := none }
    allExts := some [
      usageExtension, extUsageExtension, altNameExtension, authorityExtension, aiaExtension] }

private def leaf : AbstractCertificate :=
  serverCert "Issuing CA" "A1" [.dnsName "server.example.test"]

private def directLeaf : AbstractCertificate :=
  serverCert "Root CA" "A0" [.dnsName "server.example.test"]

private def env : ChromePolicyEnv :=
  { (default : ChromePolicyEnv) with knownRoots := ["01"] }

private def task : PolicyTask :=
  { hostname := some "server.example.test", purpose := .serverAuth, now := 1622505600 }

def leafWildcard (verify : ChromeCertVerifiedLeafSig) : Bool :=
  verify env task (serverCert "Issuing CA" "A1" [.dnsName "*.example.test"]) root

def leafWithoutAia (verify : ChromeCertVerifiedLeafSig) : Bool :=
  verify env task
    { leaf with
      extAuthorityInfoAccess := none
      allExts := some [usageExtension, extUsageExtension, altNameExtension, authorityExtension] }
    root

def leafWithoutEku (verify : ChromeCertVerifiedLeafSig) : Bool :=
  verify env task
    { leaf with
      extExtendedKeyUsage := none
      allExts := some [usageExtension, altNameExtension, authorityExtension, aiaExtension] }
    root

def intermediateWithoutKeyUsage (verify : ChromeCertVerifiedIntermediateSig) : Bool :=
  verify env task
    { issuingCA with
      extKeyUsage := none
      allExts := some [basicExtension, subjectKeyExtension] } 0

def intermediateNotBefore (verify : ChromeCertVerifiedIntermediateSig) : Bool :=
  verify env { task with now := issuingCA.notBefore } issuingCA 0

def intermediatePathLimit (verify : ChromeCertVerifiedIntermediateSig) : Bool :=
  verify env task
    { issuingCA with
      extBasicConstraints := some { critical := some true, isCA := true, pathLen := some 0 } } 0

def rootWithoutKeyUsage (verify : ChromeCertVerifiedRootSig) : Bool :=
  verify env task
    { root with
      extKeyUsage := none
      allExts := some [basicExtension, subjectKeyExtension] } directLeaf 0

def rootWithAuthorityKeyId (verify : ChromeCertVerifiedRootSig) : Bool :=
  verify env task
    { root with
      extAuthorityKeyId := some {
        critical := none, keyId := some "A0", issuer := none, serial := none }
      allExts := some [basicExtension, usageExtension, subjectKeyExtension, authorityExtension] }
    directLeaf 0

def rootWithinScopedDomains (verify : ChromeCertVerifiedRootSig) : Bool :=
  verify { env with anssiTrusted := ["01"], anssiDomains := ["*.example.test"] }
    task root directLeaf 0

private def constrainedCA (permitted excluded : List GeneralName) : AbstractCertificate :=
  { issuingCA with
    extNameConstraints := some { critical := some true, permitted := permitted, excluded := excluded }
    allExts := some [basicExtension, usageExtension, subjectKeyExtension, constraintsExtension] }

def constraintsDns (verify : ChromeCheckAllNameConstraintsSig) : Bool :=
  verify [leaf, constrainedCA [.dnsName "example.test"] [], root]

def constraintsDirectory (verify : ChromeCheckAllNameConstraintsSig) : Bool :=
  let permitted := GeneralName.directoryName { rdns := [[organization]] }
  verify [leaf, constrainedCA [permitted] [.dnsName "private.example.test"], root]

def constraintsIPv6 (verify : ChromeCheckAllNameConstraintsSig) : Bool :=
  let network : ByteArray := ⟨#[0x20, 0x01, 0x0D, 0xB8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  let mask : ByteArray := ⟨#[255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  let host : ByteArray := ⟨#[0x20, 0x01, 0x0D, 0xB8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩
  let ipLeaf := serverCert "Issuing CA" "A1" [.dnsName "server.example.test", .ipAddr host]
  verify [ipLeaf, constrainedCA [.ipAddr (network ++ mask)] [.dnsName "private.example.test"], root]

def issuerNormalizedCase (verify : ChromeLikelyIssuedSig) : Bool :=
  verify issuingCA { leaf with issuer := name "ISSUING CA" }

def issuerWithoutAki (verify : ChromeLikelyIssuedSig) : Bool :=
  verify issuingCA
    { leaf with
      extAuthorityKeyId := none
      allExts := some [usageExtension, extUsageExtension, altNameExtension, aiaExtension] }

def issuerUnicodeDn (verify : ChromeLikelyIssuedSig) : Bool :=
  verify { issuingCA with subject := name "Études CA" }
    { leaf with issuer := name "études CA" }

def chainDirect (verify : ChromeValidChainSig) : Bool :=
  verify env [directLeaf, root] task

def chainViaIntermediate (verify : ChromeValidChainSig) : Bool :=
  verify env [leaf, issuingCA, root] task

def chainWithoutHostname (verify : ChromeValidChainSig) : Bool :=
  verify env [directLeaf, root] { task with hostname := none }

end Verdict.ChromeAcceptance

open Verdict.ChromeAcceptance

def spec_chrome_accept_leaf_wildcard (impl : RepoImpl) : Prop :=
  leafWildcard impl.verdict.chromeCertVerifiedLeaf = true

def spec_chrome_accept_leaf_without_aia (impl : RepoImpl) : Prop :=
  leafWithoutAia impl.verdict.chromeCertVerifiedLeaf = true

def spec_chrome_accept_leaf_without_eku (impl : RepoImpl) : Prop :=
  leafWithoutEku impl.verdict.chromeCertVerifiedLeaf = true

def spec_chrome_accept_intermediate_without_key_usage (impl : RepoImpl) : Prop :=
  intermediateWithoutKeyUsage impl.verdict.chromeCertVerifiedIntermediate = true

def spec_chrome_accept_intermediate_not_before (impl : RepoImpl) : Prop :=
  intermediateNotBefore impl.verdict.chromeCertVerifiedIntermediate = true

def spec_chrome_accept_intermediate_path_limit (impl : RepoImpl) : Prop :=
  intermediatePathLimit impl.verdict.chromeCertVerifiedIntermediate = true

def spec_chrome_accept_root_without_key_usage (impl : RepoImpl) : Prop :=
  rootWithoutKeyUsage impl.verdict.chromeCertVerifiedRoot = true

def spec_chrome_accept_root_with_authority_key_id (impl : RepoImpl) : Prop :=
  rootWithAuthorityKeyId impl.verdict.chromeCertVerifiedRoot = true

def spec_chrome_accept_root_within_scoped_domains (impl : RepoImpl) : Prop :=
  rootWithinScopedDomains impl.verdict.chromeCertVerifiedRoot = true

def spec_chrome_accept_dns_constraints (impl : RepoImpl) : Prop :=
  constraintsDns impl.verdict.chromeCheckAllNameConstraints = true

def spec_chrome_accept_directory_constraints (impl : RepoImpl) : Prop :=
  constraintsDirectory impl.verdict.chromeCheckAllNameConstraints = true

def spec_chrome_accept_ipv6_constraints (impl : RepoImpl) : Prop :=
  constraintsIPv6 impl.verdict.chromeCheckAllNameConstraints = true

def spec_chrome_accept_issuer_normalized_case (impl : RepoImpl) : Prop :=
  issuerNormalizedCase impl.verdict.chromeLikelyIssued = true

def spec_chrome_accept_issuer_without_aki (impl : RepoImpl) : Prop :=
  issuerWithoutAki impl.verdict.chromeLikelyIssued = true

def spec_chrome_accept_issuer_unicode_dn (impl : RepoImpl) : Prop :=
  issuerUnicodeDn impl.verdict.chromeLikelyIssued = true

def spec_chrome_accept_direct_chain (impl : RepoImpl) : Prop :=
  chainDirect impl.verdict.chromeValidChain = true

def spec_chrome_accept_chain_via_intermediate (impl : RepoImpl) : Prop :=
  chainViaIntermediate impl.verdict.chromeValidChain = true

def spec_chrome_accept_chain_without_hostname (impl : RepoImpl) : Prop :=
  chainWithoutHostname impl.verdict.chromeValidChain = true
