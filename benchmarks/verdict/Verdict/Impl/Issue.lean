import Verdict.Impl.Base64

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# Verdict.Impl.Issue

String normalization and certificate signature dispatch. The dispatch
task accepts a backend for RSA and ECDSA. The public verifier uses the
opaque cryptographic primitives supplied by the benchmark.

Upstream: `verdict/src/issue.rs`.
-/

namespace Verdict

-- ── API signatures (DO NOT MODIFY) ───────────────────────────

/-- Normalize a string per a subset of RFC 4518: lowercase, trim
    leading/trailing ASCII spaces, collapse internal runs of ASCII
    space into a single space. Non-ASCII is case-folded via
    `charLower`. -/
abbrev NormalizeStringSig := String → String

/-- Verify that `subject`'s outer signature is valid under `issuer`'s
    public key, according to RFC 5280. Dispatches by algorithm OID
    on `issuer.cert.subjectKey.alg` and `subject.sigAlg`. -/
abbrev VerifySignatureSig := Certificate → Certificate → Bool

/-- RSA key loading and the three verifiers for the supported issuer key types.
    The verifier arguments are the outer algorithm, key, signature, and TBS bytes. -/
structure SignatureBackend (RsaKey : Type) where
  loadRsaKey : Bytes → Option RsaKey
  verifyRsa : AlgorithmId → RsaKey → Bytes → Bytes → Bool
  verifyP256 : AlgorithmId → Bytes → Bytes → Bytes → Bool
  verifyP384 : AlgorithmId → Bytes → Bytes → Bytes → Bool

abbrev VerifySignatureWithSig := {RsaKey : Type} → SignatureBackend RsaKey → VerifySignatureSig

/-- Backend used by the public wrapper. -/
def signatureBackend : SignatureBackend RsaPublicKey where
  loadRsaKey := pkcs1V15LoadPubKey
  verifyRsa := pkcs1V15Verify
  verifyP256 := p256Verify
  verifyP384 := p384Verify

namespace SignatureOid

/-- DER encodings of the issuer key identifiers in the supported parser cases. -/
def rsaEncryption : AlgorithmId :=
  ⟨[0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x01], [0x05, 0x00]⟩

def ecP256 : AlgorithmId :=
  ⟨[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01],
    [0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]⟩

def ecP384 : AlgorithmId :=
  ⟨[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01],
    [0x06, 0x05, 0x2B, 0x81, 0x04, 0x00, 0x22]⟩

private def rsaSignature (id : UInt8) : Bytes := [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, id]
private def ecSignature (id : UInt8) : Bytes := [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x04, 0x03, id]

def rsaSha224 : Bytes := rsaSignature 0x0E
def rsaSha256 : Bytes := rsaSignature 0x0B
def rsaSha384 : Bytes := rsaSignature 0x0C
def rsaSha512 : Bytes := rsaSignature 0x0D
def ecSha256 : Bytes := ecSignature 0x02
def ecSha384 : Bytes := ecSignature 0x03
def ecSha512 : Bytes := ecSignature 0x04

end SignatureOid

/-- Combine issuer-name equality with signature verification. -/
abbrev IssuedByRawSig := Certificate → Certificate → Bool

end Verdict

-- !benchmark @start global_aux
-- !benchmark @end global_aux

-- ── Implementations ──────────────────────────────────────────

-- !benchmark @start code_aux def=normalizeString
-- !benchmark @end code_aux def=normalizeString

/-- Three-pass implementation: (1) split into characters,
    (2) lowercase each via `charLower`, (3) walk the result trimming
    leading / trailing spaces and collapsing internal runs. -/
def Verdict.normalizeString : Verdict.NormalizeStringSig :=
-- !benchmark @start code def=normalizeString
  fun s =>
    let chars := (s.toList.flatMap Verdict.charLower)
    let rec go : Bool → Bool → List Char → List Char
      | _,       _,       []     => []
      | seenNw,  seenWs,  c :: cs =>
        if c = ' ' then
          go seenNw true cs
        else if seenNw ∧ seenWs then
          ' ' :: c :: go true false cs
        else
          c :: go true false cs
    String.ofList (go false false chars)
-- !benchmark @end code def=normalizeString

-- !benchmark @start code_aux def=verifySignatureWith
-- !benchmark @end code_aux def=verifySignatureWith

/-- Dispatch to the supported verifier for the issuer key and outer signature OID. -/
def Verdict.verifySignatureWith : Verdict.VerifySignatureWithSig :=
-- !benchmark @start code def=verifySignatureWith
  fun {_} backend issuer subject =>
    let key := issuer.cert.subjectKey
    let sigAlg := subject.sigAlg
    let tbs := subject.cert.serialized
    let sig := subject.sig.bytes
    open Verdict.SignatureOid in
    if (key.alg = rsaEncryption ∨ key.alg = { rsaEncryption with params := [] }) ∧
        sigAlg.oid ∈ [rsaSha224, rsaSha256, rsaSha384, rsaSha512] then
      match backend.loadRsaKey key.pubKey.bytes with
      | some publicKey => backend.verifyRsa sigAlg publicKey sig tbs
      | none => false
    else if key.alg = ecP256 ∧ sigAlg.oid ∈ [ecSha256, ecSha384, ecSha512] then
      backend.verifyP256 sigAlg key.pubKey.bytes sig tbs
    else if key.alg = ecP384 ∧ sigAlg.oid ∈ [ecSha256, ecSha384] then
      backend.verifyP384 sigAlg key.pubKey.bytes sig tbs
    else
      false
-- !benchmark @end code def=verifySignatureWith

def Verdict.verifySignature : Verdict.VerifySignatureSig :=
  Verdict.verifySignatureWith Verdict.signatureBackend

-- !benchmark @start code_aux def=issuedByRaw
-- !benchmark @end code_aux def=issuedByRaw

/-- Combine the policy's "likely issuer" check (here simplified to
    "same issuer / subject bytes") with actual signature verification. -/
def Verdict.issuedByRaw : Verdict.IssuedByRawSig :=
-- !benchmark @start code def=issuedByRaw
  fun issuer subject =>
    decide (issuer.cert.subject = subject.cert.issuer) &&
    Verdict.verifySignature issuer subject
-- !benchmark @end code def=issuedByRaw
