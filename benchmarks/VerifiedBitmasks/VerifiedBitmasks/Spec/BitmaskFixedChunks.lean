import VerifiedBitmasks.Harness
import VerifiedBitmasks.Impl.BitmaskFixedChunks

/-!
# VerifiedBitmasks.Spec.BitmaskFixedChunks

Specifications for the `BitmaskFixedChunks` module. Each `spec_*` is a
property over an arbitrary `impl : RepoImpl` or directly over the chunk
representation types.

DO NOT MODIFY — this file is frozen curator-given content.
-/

/-- Two valid chunk bitmasks are equal iff their flat boolean interpretations are equal. -/
def spec_bFC_IEqual (_impl : RepoImpl) : Prop :=
  ∀ (A B : BFC_T), BFC_Inv A → BFC_Inv B → (A = B ↔ BFC_I A = BFC_I B)

-- Independent semantic contracts for previously unobserved operations.

/-- For a valid size, construct a valid chunk representation of that many false bits. -/
def spec_bFC_newZeros_semantics (impl : RepoImpl) : Prop :=
  ∀ (n : Nat), BFC_ValidSize n →
    let result := impl.verifiedBitmasks.bFC_newZeros n
    BFC_Inv result ∧ BFC_I result = bitmask_new_zeros n

/-- For a valid size, construct a valid chunk representation of that many true bits. -/
def spec_bFC_newOnes_semantics (impl : RepoImpl) : Prop :=
  ∀ (n : Nat), BFC_ValidSize n →
    let result := impl.verifiedBitmasks.bFC_newOnes n
    BFC_Inv result ∧ BFC_I result = bitmask_new_ones n

/-- Count the bits in a valid chunk representation. -/
def spec_bFC_nbits_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : BFC_T), BFC_Inv A → impl.verifiedBitmasks.bFC_nbits A = bitmask_nbits (BFC_I A)

/-- Count the true bits across every chunk. -/
def spec_bFC_popcnt_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : BFC_T), BFC_Inv A → impl.verifiedBitmasks.bFC_popcnt A = bitmask_popcnt (BFC_I A)

/-- Read the corresponding bit from the flat sequence. -/
def spec_bFC_getBit_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : BFC_T) (i : Nat), BFC_Inv A → i < (BFC_I A).length → impl.verifiedBitmasks.bFC_getBit A i = bitmask_get_bit (BFC_I A) i

/-- Set the selected bit while preserving the other bits and chunk validity. -/
def spec_bFC_setBit_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : BFC_T) (i : Nat), BFC_Inv A → i < (BFC_I A).length →
    let result := impl.verifiedBitmasks.bFC_setBit A i
    BFC_Inv result ∧ BFC_I result = bitmask_set_bit (BFC_I A) i

/-- Clear the selected bit while preserving the other bits and chunk validity. -/
def spec_bFC_clearBit_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : BFC_T) (i : Nat), BFC_Inv A → i < (BFC_I A).length →
    let result := impl.verifiedBitmasks.bFC_clearBit A i
    BFC_Inv result ∧ BFC_I result = bitmask_clear_bit (BFC_I A) i

/-- Invert the selected bit while preserving the other bits and chunk validity. -/
def spec_bFC_toggleBit_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : BFC_T) (i : Nat), BFC_Inv A → i < (BFC_I A).length →
    let result := impl.verifiedBitmasks.bFC_toggleBit A i
    BFC_Inv result ∧ BFC_I result = bitmask_toggle_bit (BFC_I A) i

/-- Apply pointwise AND to valid bitmasks of equal size, yielding valid chunks. -/
def spec_bFC_and_semantics (impl : RepoImpl) : Prop :=
  ∀ (A B : BFC_T), BFC_Inv A → BFC_Inv B → A.length = B.length →
    let result := impl.verifiedBitmasks.bFC_and A B
    BFC_Inv result ∧ BFC_I result = bitmask_and (BFC_I A) (BFC_I B)

/-- Apply pointwise OR to valid bitmasks of equal size, yielding valid chunks. -/
def spec_bFC_or_semantics (impl : RepoImpl) : Prop :=
  ∀ (A B : BFC_T), BFC_Inv A → BFC_Inv B → A.length = B.length →
    let result := impl.verifiedBitmasks.bFC_or A B
    BFC_Inv result ∧ BFC_I result = bitmask_or (BFC_I A) (BFC_I B)

/-- Apply pointwise XOR to valid bitmasks of equal size, yielding valid chunks. -/
def spec_bFC_xor_semantics (impl : RepoImpl) : Prop :=
  ∀ (A B : BFC_T), BFC_Inv A → BFC_Inv B → A.length = B.length →
    let result := impl.verifiedBitmasks.bFC_xor A B
    BFC_Inv result ∧ BFC_I result = bitmask_xor (BFC_I A) (BFC_I B)

/-- Invert every bit of a valid bitmask while preserving chunk validity. -/
def spec_bFC_not_semantics (impl : RepoImpl) : Prop :=
  ∀ (A : BFC_T), BFC_Inv A →
    let result := impl.verifiedBitmasks.bFC_not A
    BFC_Inv result ∧ BFC_I result = bitmask_not (BFC_I A)
