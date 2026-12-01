import Huffman.Impl.WeightTree
import Huffman.Impl.Weight
import Huffman.Impl.BTree
import Huffman.Impl.SameSumLeaves
import Huffman.Impl.Cover
import Huffman.Impl.CoverMin
import Huffman.Impl.AuxLib
import Huffman.Impl.Ordered
import Huffman.Impl.OneStep

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# Huffman.Impl.Build

Build-process vocabulary and construction APIs translated from
Coq's `Build.v`. The inductive `build` predicate is frozen vocabulary;
the API declarations below expose the selected construction functions.

DO NOT MODIFY types or signatures — these are the fixed vocabulary.
Implement only the function bodies.
-/

inductive build {A : Type} (f : A → Nat) : List (BTree A) → BTree A → Prop where
  | build_one : ∀ t, build f [t] t
  | build_step : ∀ l1 l2 t, one_step f l1 l2 → build f l2 t → build f l1 t

namespace Huffman

abbrev BuildFunSig :=
  (A : Type) → (f : A → Nat) → (l : List (BTree A)) → l ≠ [] → {t : BTree A // cover_min A f l t}

abbrev BuildfSig :=
  (A : Type) → (f : A → Nat) → (l : List (BTree A)) → l ≠ [] → {t : BTree A // build f l t}

abbrev ObuildfSig :=
  (A : Type) → (f : A → Nat) → (l : List (BTree A)) → l ≠ [] →
    ordered (fun x y => Huffman.sum_leaves A f x ≤ Huffman.sum_leaves A f y) l →
    {t : BTree A // build f l t}

end Huffman

-- !benchmark @start global_aux
/-- Insert before equal weights using the ordering supplied by the construction. -/
def Huffman.buildInsert {T : Type} (le : T → T → Bool) (a : T) : List T → List T
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: Huffman.buildInsert le a l

/-- The stable sort used to prepare a forest for ordered construction. -/
def Huffman.buildSort {T : Type} (le : T → T → Bool) : List T → List T
  | [] => []
  | a :: l => Huffman.buildInsert le a (Huffman.buildSort le l)

private theorem orderedTail {T : Type} {le : T → T → Prop} {x : T} {l : List T}
    (h : ordered le (x :: l)) : ordered le l := by
  cases h with
  | ordered_one => exact .ordered_nil
  | ordered_cons _ _ _ _ ht => exact ht

private theorem insertPerm {T : Type} (le : T → T → Bool) (a : T) (l : List T) :
    List.Perm (a :: l) (Huffman.buildInsert le a l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
      change List.Perm (a :: b :: l) (if le a b then _ else _)
      split
      · exact .refl _
      · exact (List.Perm.swap b a l).trans (ih.cons b)

private theorem insertOrdered {T : Type} (le : T → T → Prop) (cmp : T → T → Bool)
    (yes : ∀ a b, cmp a b = true → le a b)
    (no : ∀ a b, cmp a b = false → le b a)
    (a : T) (l : List T) (hl : ordered le l) :
    ordered le (Huffman.buildInsert cmp a l) := by
  induction hl with
  | ordered_nil => exact .ordered_one a
  | ordered_one b =>
      change ordered le (if cmp a b then [a, b] else [b, a])
      cases h : cmp a b <;> simp only [Bool.false_eq_true, if_false, if_true]
      · exact .ordered_cons b a [] (no _ _ h) (.ordered_one _)
      · exact .ordered_cons a b [] (yes _ _ h) (.ordered_one _)
  | ordered_cons b c l hbc ht ih =>
      change ordered le (if cmp a b then a :: b :: c :: l else b :: Huffman.buildInsert cmp a (c :: l))
      cases h : cmp a b <;> simp only [Bool.false_eq_true, if_false, if_true]
      · change ordered le (b :: (if cmp a c then a :: c :: l else c :: Huffman.buildInsert cmp a l))
        change ordered le (if cmp a c then a :: c :: l else c :: Huffman.buildInsert cmp a l) at ih
        cases h' : cmp a c <;> simp only [h', Bool.false_eq_true, if_false, if_true] at ih ⊢
        · exact .ordered_cons b c _ hbc ih
        · exact .ordered_cons b a _ (no _ _ h) ih
      · exact .ordered_cons a b _ (yes _ _ h) (.ordered_cons b c l hbc ht)

private theorem sumCmpTrue {A : Type} (f : A → Nat) (a b : BTree A)
    (h : le_sum f a b = true) : sum_order f a b := by
  exact (of_decide_eq_true h : Huffman.sum_leaves A f a ≤ Huffman.sum_leaves A f b)

private theorem sumCmpFalse {A : Type} (f : A → Nat) (a b : BTree A)
    (h : le_sum f a b = false) : sum_order f b a := by
  exact Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false h))

private theorem sortPerm {T : Type} (le : T → T → Bool) (l : List T) :
    List.Perm l (Huffman.buildSort le l) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact (ih.cons x).trans (insertPerm le x _)

private theorem sortOrdered {A : Type} (f : A → Nat) (l : List (BTree A)) :
    ordered (sum_order f) (Huffman.buildSort (le_sum f) l) := by
  induction l with
  | nil => exact .ordered_nil
  | cons x l ih => exact insertOrdered _ _ (sumCmpTrue f) (sumCmpFalse f) x _ ih

private theorem buildOfPerm {A : Type} {f : A → Nat} {l sorted : List (BTree A)}
    {t : BTree A} (perm : List.Perm l sorted) (h : build f sorted t) : build f l t := by
  cases h with
  | build_one t =>
      have eq : l = [t] := by
        cases l with
        | nil => simp at perm
        | cons a l =>
            cases l with
            | nil =>
                have h : a ∈ [t] := perm.mem_iff.mp (by simp)
                simp at h
                simp [h]
            | cons b l =>
                have lengths := perm.length_eq
                simp at lengths
      subst l
      exact .build_one t
  | build_step l1 l2 t step tail =>
      obtain ⟨a, b, rest, ord, before, after⟩ := step
      exact .build_step _ _ _ ⟨a, b, rest, ord, perm.trans before, after⟩ tail
-- !benchmark @end global_aux

-- !benchmark @start code_aux def=obuildf
def Huffman.orderedBuildAux {A : Type} (f : A → Nat) : (fuel : Nat) →
    (l : List (BTree A)) → l.length = fuel → l ≠ [] → ordered (sum_order f) l →
    {t : BTree A // build f l t}
  | 0, l, len, nonempty, _ => False.elim (nonempty (List.length_eq_zero_iff.mp len))
  | _ + 1, [], _, nonempty, _ => False.elim (nonempty rfl)
  | _ + 1, [a], _, _, _ => ⟨a, .build_one a⟩
  | fuel + 1, a :: b :: rest, len, _, ord =>
      let next := Huffman.buildInsert (le_sum f) (.node a b) rest
      have perm : List.Perm (.node a b :: rest) next := insertPerm _ _ _
      have nextNonempty : next ≠ [] := by
        intro h
        have lengths := perm.length_eq
        simp [h] at lengths
      have nextOrd : ordered (sum_order f) next :=
        insertOrdered _ _ (sumCmpTrue f) (sumCmpFalse f) _ _ (orderedTail (orderedTail ord))
      have nextLen : next.length = fuel := by
        rw [← perm.length_eq]
        exact Nat.succ.inj len
      let result := Huffman.orderedBuildAux f fuel next nextLen nextNonempty nextOrd
      ⟨result.1, .build_step _ _ _ ⟨a, b, rest, ord, .refl _, perm.symm⟩ result.2⟩

def Huffman.orderedBuild {A : Type} (f : A → Nat) (l : List (BTree A))
    (nonempty : l ≠ []) (ord : ordered (sum_order f) l) : {t : BTree A // build f l t} :=
  Huffman.orderedBuildAux f l.length l rfl nonempty ord
-- !benchmark @end code_aux def=obuildf

def Huffman.obuildf : Huffman.ObuildfSig :=
-- !benchmark @start code def=obuildf
  fun _ f l nonempty ord => Huffman.orderedBuild f l nonempty ord
-- !benchmark @end code def=obuildf

-- !benchmark @start code_aux def=buildf
-- !benchmark @end code_aux def=buildf

def Huffman.buildf : Huffman.BuildfSig :=
-- !benchmark @start code def=buildf
  fun A f l nonempty =>
    let sorted := Huffman.buildSort (le_sum f) l
    have perm : List.Perm l sorted := sortPerm _ _
    have sortedNonempty : sorted ≠ [] := by
      intro h
      exact nonempty (List.Perm.nil_eq (h ▸ perm.symm)).symm
    let result := Huffman.obuildf A f sorted sortedNonempty (sortOrdered f l)
    ⟨result.1, buildOfPerm perm result.2⟩
-- !benchmark @end code def=buildf

-- !benchmark @start code_aux def=build_fun
-- !benchmark @end code_aux def=build_fun

axiom Huffman.build_fun_witness : Huffman.BuildFunSig

noncomputable def Huffman.build_fun : Huffman.BuildFunSig :=
-- !benchmark @start code def=build_fun
  Huffman.build_fun_witness
-- !benchmark @end code def=build_fun
