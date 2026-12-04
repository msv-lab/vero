# Vero spec coverage follow-up

Bases: msv-lab/vero main 45bc09d and msv-lab/vero-hci spec-bench c0c6280. Use feature branches codex/complete-scored-contracts. Deliver two linked PRs and leave both open. The user authorized PRs and follow-on additions for clear omissions.

1. Add or strengthen registered specs for the eight cases reported to the user. Cover the contract independent of editable helpers, with call-site domain guards as needed.
2. Audit all 40 current study tasks for additional clear gaps. Prioritize public in-scope behavior that an incorrect implementation can satisfy; separate conflicting drafts, full-library extras, and spec completeness conjectures. Include high-confidence changes as they are verified.
3. Check reference Lean proofs, exact task builds, proof/codeproof materialization, and rejection of the witnessed errors. Reuse pinned local runtime and recorded baseline proofs, with no research sampling.
4. Update both public requirement drafts and their provenance/index as required. Retain valid historical mutant packages with original pins and explicitly certify new coverage controls for changed obligations if feasible within the repository workflow.
5. Check both diffs, commit locally, push feature branches, open linked PRs, and verify their target branches and URLs without merging.

## Second pass

Compared the public drafts, frozen reference semantics, and scored obligations for the 40 selected study tasks. The [requirements at the pinned Vero-Intent revision](https://github.com/msv-lab/vero-hci/tree/c0c6280eebcb16e357097e859bde9e34ccf4d2c0/benchmark/requirements/benchmark) document the behavior. The companion PR records the updated revision and Lean controls.

- Arithmetic and croniter specify the checked unsigned API outcomes and the first or last firing within a bounded search, including fallback behavior.
- Primefac, pythonconstraint, and toposort specify factorization at zero, product order and the first solution, and complete Kahn layers.
- Unicode, VerifiedBitmasks, Huffman, jsonpatch, intervaltree, and netaddr specify exact string conversions, saturated masks, first-match greedy decoding, unescaping, nonempty chopped fragments, and fixed CIDR alignment and membership.

DepositSc sibling navigation applies to valid trees with `count < capacity`. Munkres assignment uses rectangular input, and padding also handles ragged rows. The inherited endpoint disagreement for `primepy.between` and the two draft domains for `nOrder` need a separate curation decision.
