# Verdict signature dispatch

- Keep the public `verifySignature` signature and the existing cryptographic boundary. Score the dispatch function with an explicit backend as the single replacement for the old scoring slot.
- Match the supported algorithm combinations and public-key, signature, and signed-content arguments in the pinned Verus source. Use the existing abstract certificate representation.
- Use DER OID value octets and full parameter encodings in `AlgorithmId`. The upstream parser accepts omitted or DER NULL parameters for the RSA issuer key and named-curve parameters for EC issuer keys.
- Specify dispatch independently. Check three physical mutants that each drop support for a valid algorithm combination. Prove reference acceptance, mutant rejection, and the distinguishing observations in Lean 4.29.1.
- Pin the three delivery packages to the verified Vero revision and update the existing Draft PRs in dependency order.
