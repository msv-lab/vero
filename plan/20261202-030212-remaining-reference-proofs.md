# Remaining reference proofs and mutants

Continue the current Draft PR stack from Vero 20f3bd3 and Vero-Intent db77796. The inventory contains six Huffman slots and 63 Verdict slots.

- Compare all reference behavior against pinned upstream source. Preserve the existing Huffman result predicates and the Verdict validation guarantees.
- Restore the Chrome, Firefox, and OpenSSL policy references from the pinned Verdict source and audit the complete `canonical`. Check legitimate synthetic certificate-policy inputs against the restored references. Each policy mutant adds an extra condition, so its effect is to reject some of those inputs.
- Confirm physical variants with individual rejection witnesses and pairwise distinctions. Reconcile the delivery manifests and update both existing draft branches in order.

## Review notes

- Verdict signature verification derives its result from opaque primitives. Neither the Lean translation nor the pinned Verus contract supplies a concrete positive result that this Lean kernel can establish. The translation also needs the upstream algorithm dispatch and public-key input corrected before a verified backend can support these slots.
- The existing policy-standard specifications include broader claims than the pinned policy bodies. In particular, Chrome exempts trust anchors from some checks, Firefox and OpenSSL support common-name fallback, `valid_chain` assumes the caller has established the issuing relation, and encoded signature equality requires an invariant to give equality of the independent abstract OID fields. The version contract uses the ASN.1 encoding `2` for v3. Review the policy-specific assumptions separately from the added acceptance contracts.
