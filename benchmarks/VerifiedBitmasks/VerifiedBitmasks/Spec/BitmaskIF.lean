import VerifiedBitmasks.Harness

/-!
# VerifiedBitmasks.Spec.BitmaskIF

Specifications for the bitmask interface (`BitmaskIF`). Each `spec_*` is a
mathematical property over an arbitrary `impl : RepoImpl` that must hold for
any correct implementation of the fourteen bitmask API functions.

Translated from the `lemma_bitmask_split_concat` ensures clause in
`src/BitMask/Spec/BitmaskIF.s.dfy`.

DO NOT MODIFY — this file is frozen curator-given content.
-/

/-- Splitting the concatenation of `A` and `B` at the length of `A` recovers `A` and `B`. -/
def spec_bIF_split_concat (impl : RepoImpl) : Prop :=
  ∀ (A B : T),
    impl.verifiedBitmasks.bIF_split (impl.verifiedBitmasks.bIF_concat A B)
      (impl.verifiedBitmasks.bIF_nbits A) = (A, B)

-- Independent semantic contracts for previously unobserved operations.

/-- Construct a bit sequence of the requested length filled with false. -/
def spec_bIF_newZeros_semantics (impl : RepoImpl) : Prop :=
  ∀ (n : Nat), impl.verifiedBitmasks.bIF_newZeros n = bitmask_new_zeros n

/-- Construct a bit sequence of the requested length filled with true. -/
def spec_bIF_newOnes_semantics (impl : RepoImpl) : Prop :=
  ∀ (n : Nat), impl.verifiedBitmasks.bIF_newOnes n = bitmask_new_ones n

/-- Count the true bits. -/
def spec_bIF_popcnt_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : T), impl.verifiedBitmasks.bIF_popcnt A = bitmask_popcnt A

/-- Read the bit at a valid index. -/
def spec_bIF_getBit_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : T) (i : Nat), BitmaskSpec.ValidBit A i → impl.verifiedBitmasks.bIF_getBit A i = bitmask_get_bit A i

/-- Set the selected bit while preserving the others. -/
def spec_bIF_setBit_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : T) (i : Nat), BitmaskSpec.ValidBit A i → impl.verifiedBitmasks.bIF_setBit A i = bitmask_set_bit A i

/-- Clear the selected bit while preserving the others. -/
def spec_bIF_clearBit_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : T) (i : Nat), BitmaskSpec.ValidBit A i → impl.verifiedBitmasks.bIF_clearBit A i = bitmask_clear_bit A i

/-- Invert the selected bit while preserving the others. -/
def spec_bIF_toggleBit_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : T) (i : Nat), BitmaskSpec.ValidBit A i → impl.verifiedBitmasks.bIF_toggleBit A i = bitmask_toggle_bit A i

/-- Apply pointwise AND to equal-length bit sequences. -/
def spec_bIF_and_semantics (impl : RepoImpl) : Prop :=
  ∀ (A B : T), A.length = B.length → impl.verifiedBitmasks.bIF_and A B = bitmask_and A B

/-- Apply pointwise OR to equal-length bit sequences. -/
def spec_bIF_or_semantics (impl : RepoImpl) : Prop :=
  ∀ (A B : T), A.length = B.length → impl.verifiedBitmasks.bIF_or A B = bitmask_or A B

/-- Apply pointwise XOR to equal-length bit sequences. -/
def spec_bIF_xor_semantics (impl : RepoImpl) : Prop :=
  ∀ (A B : T), A.length = B.length → impl.verifiedBitmasks.bIF_xor A B = bitmask_xor A B

/-- Invert every bit in order. -/
def spec_bIF_not_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : T), impl.verifiedBitmasks.bIF_not A = bitmask_not A
