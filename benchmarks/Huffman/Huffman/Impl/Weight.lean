import Huffman.Impl.UniqueKey
import Huffman.Impl.Code
import Huffman.Impl.Frequency

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# Huffman.Impl.Weight

Weight-related code operations translated from Coq's `Weight.v`. The
reference implementations restrict a code to the symbols present in a message
and compute the bit length of an encoding.

DO NOT MODIFY types or signatures — these are the fixed vocabulary.
Implement only the function bodies.
-/

namespace Huffman

abbrev WeightRestrictCodeSig := (A : Type) → [DecidableEq A] → List A → Code A → Code A
abbrev WeightSig := (A : Type) → [DecidableEq A] → List A → Code A → Nat

end Huffman

namespace HuffmanCodeMeasure

/-- Use the first matching key, with an empty path for an absent key. -/
inductive FirstPath {A : Type} (a : A) : Code A → List Bool → Prop where
  | nil : FirstPath a [] []
  | hit (bits : List Bool) (rest : Code A) : FirstPath a ((a, bits) :: rest) bits
  | miss {b : A} {bits path : List Bool} {rest : Code A} :
      a ≠ b → FirstPath a rest path → FirstPath a ((b, bits) :: rest) path

theorem FirstPath.exists_path {A : Type} (a : A) (c : Code A) : ∃ bits, FirstPath a c bits := by
  classical
  induction c with
  | nil => exact ⟨[], .nil⟩
  | cons entry rest ih =>
    obtain ⟨b, bits⟩ := entry
    by_cases h : a = b
    · subst b
      exact ⟨bits, .hit _ _⟩
    · obtain ⟨path, hp⟩ := ih
      exact ⟨path, .miss h hp⟩

/-- Encoded weight equals the sum of the lengths of the selected paths. -/
structure IsCost {A : Type} (cost : List A → Code A → Nat) : Prop where
  nil : ∀ c, cost [] c = 0
  cons : ∀ {a c bits}, FirstPath a c bits → ∀ m,
      cost (a :: m) c = bits.length + cost m c

theorem cost_ext {A : Type} {cost other : List A → Code A → Nat}
    (hc : IsCost cost) (ho : IsCost other) : cost = other := by
  funext m c
  induction m with
  | nil => rw [hc.nil, ho.nil]
  | cons a m ih =>
    obtain ⟨_, hp⟩ := FirstPath.exists_path a c
    rw [hc.cons hp, ho.cons hp, ih]

def NoMoreThan {A : Type} (m : List A) (c d : Code A) : Prop :=
  ∀ cost : List A → Code A → Nat, IsCost cost → cost m c ≤ cost m d

theorem noMoreThan_iff {A : Type} {cost : List A → Code A → Nat} (hc : IsCost cost)
    {m : List A} {c d : Code A} : NoMoreThan m c d ↔ cost m c ≤ cost m d := by
  refine ⟨fun h => h cost hc, fun h other ho => ?_⟩
  rwa [cost_ext ho hc]

end HuffmanCodeMeasure

-- !benchmark @start global_aux
-- !benchmark @end global_aux

-- !benchmark @start code_aux def=weight_restrict_code
-- !benchmark @end code_aux def=weight_restrict_code

def Huffman.weight_restrict_code : Huffman.WeightRestrictCodeSig :=
-- !benchmark @start code def=weight_restrict_code
  fun A inst m c =>
    let _ := inst
    List.map
      (fun x : A × Nat => (Prod.fst x, Huffman.find_code A (Prod.fst x) c))
      (Huffman.frequency_list A m)
-- !benchmark @end code def=weight_restrict_code

-- !benchmark @start code_aux def=weight
-- !benchmark @end code_aux def=weight

def Huffman.weight : Huffman.WeightSig :=
-- !benchmark @start code def=weight
  fun A inst m c =>
    let _ := inst
    List.length (Huffman.encode A c m)
-- !benchmark @end code def=weight
