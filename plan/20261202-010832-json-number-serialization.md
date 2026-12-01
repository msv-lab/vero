# Json number serialization

Target Vero main at 32882c9. Proposed branch codex/json-number-serialization. The intent delivery currently records three unconfirmed slots for serializer_number at d8eb61d.

1. Read the pinned Dafny JSON.Serializer.Number definition and keep the translation's byte format and error ordering. Define expected decimal digits and signed exponents in the trusted specification, independent of editable serialization functions.
2. Register an additional specification for serializer_number. Retain the existing delegation specification and validate both grading modes' rendered proof target.
3. Build Json with Lean 4.29.1. Check canonical reference acceptance and rejection of three independent source mutations, including their axiom sets.
4. Submit a draft Vero PR. Prepare a linked Intent delivery using the same Vero revision and record the validation baseline of the existing packages.
