import Huffman.Impl.WeightTree
import Huffman.Impl.BTree
import Huffman.Impl.Cover
import Huffman.Impl.AuxLib

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# Huffman.Impl.CoverMin

Minimum-cover vocabulary translated from Coq's `CoverMin.v`. This module has
no scored API slots; the definition below is frozen vocabulary used by
downstream specifications.
-/

def cover_min (A : Type) (f : A → Nat) (l : List (BTree A)) (t1 : BTree A) : Prop :=
  cover l t1 ∧ ∀ t2, cover l t2 → ∀ (m c : BTree A → Nat),
    HuffmanTreeMeasure.IsMass f m → HuffmanTreeMeasure.IsCost m c → c t1 ≤ c t2

theorem cover_min_iff {A : Type} {f : A → Nat} {m c : BTree A → Nat}
    (hm : HuffmanTreeMeasure.IsMass f m) (hc : HuffmanTreeMeasure.IsCost m c)
    {l : List (BTree A)} {t : BTree A} :
    cover_min A f l t ↔ cover l t ∧ ∀ u, cover l u → c t ≤ c u := by
  constructor
  · intro h
    exact ⟨h.1, fun u hu => h.2 u hu m c hm hc⟩
  · rintro ⟨ht, lower⟩
    refine ⟨ht, fun u hu n d hn hd => ?_⟩
    cases HuffmanTreeMeasure.mass_ext hn hm
    rw [HuffmanTreeMeasure.cost_ext hd hc]
    exact lower u hu

namespace Huffman

end Huffman

-- !benchmark @start global_aux
-- !benchmark @end global_aux
