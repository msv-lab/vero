import Huffman.Impl.WeightTree
import Huffman.Impl.Weight
import Huffman.Impl.BTree
import Huffman.Impl.SameSumLeaves
import Huffman.Impl.Cover
import Huffman.Impl.CoverMin
import Huffman.Impl.AuxLib
import Huffman.Impl.Ordered
import Huffman.Impl.OneStep
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.AddSub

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
    ordered (sum_order f) l →
    {t : BTree A // build f l t}

end Huffman

-- !benchmark @start global_aux
/-- Leaf weights for the reference construction. -/
def Huffman.buildMass {A : Type} (f : A → Nat) : BTree A → Nat
  | .leaf a => f a
  | .node l r => Huffman.buildMass f l + Huffman.buildMass f r

theorem Huffman.buildMass_isMass {A : Type} (f : A → Nat) :
    HuffmanTreeMeasure.IsMass f (Huffman.buildMass f) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

def Huffman.buildLe {A : Type} (f : A → Nat) (x y : BTree A) : Bool :=
  decide (Huffman.buildMass f x ≤ Huffman.buildMass f y)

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
    (h : Huffman.buildLe f a b = true) : sum_order f a b :=
  (sum_order_iff (Huffman.buildMass_isMass f)).mpr (of_decide_eq_true h)

private theorem sumCmpFalse {A : Type} (f : A → Nat) (a b : BTree A)
    (h : Huffman.buildLe f a b = false) : sum_order f b a :=
  (sum_order_iff (Huffman.buildMass_isMass f)).mpr
    (Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false h)))

private theorem sortPerm {T : Type} (le : T → T → Bool) (l : List T) :
    List.Perm l (Huffman.buildSort le l) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact (ih.cons x).trans (insertPerm le x _)

private theorem sortOrdered {A : Type} (f : A → Nat) (l : List (BTree A)) :
    ordered (sum_order f) (Huffman.buildSort (Huffman.buildLe f) l) := by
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
      let next := Huffman.buildInsert (Huffman.buildLe f) (.node a b) rest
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
    let sorted := Huffman.buildSort (Huffman.buildLe f) l
    have perm : List.Perm l sorted := sortPerm _ _
    have sortedNonempty : sorted ≠ [] := by
      intro h
      exact nonempty (List.Perm.nil_eq (h ▸ perm.symm)).symm
    let result := Huffman.obuildf A f sorted sortedNonempty (sortOrdered f l)
    ⟨result.1, buildOfPerm perm result.2⟩
-- !benchmark @end code def=buildf

/- The minimum-cover theorem applies to any build witness and serves both construction APIs. -/
namespace Huffman.Greedy
open Multiset

/-- Depth profiles of full binary trees, grown by splitting one external leaf. -/
private inductive Profile : Multiset Nat → Prop where
  | root : Profile {0}
  | split {d : Nat} {s : Multiset Nat} :
      Profile (d ::ₘ s) → Profile ((d+1) ::ₘ (d+1) ::ₘ s)

private theorem splitAt {s : Multiset Nat} (hs : Profile s) {d : Nat} {r : Multiset Nat}
    (eq : s = d ::ₘ r) : Profile ((d+1) ::ₘ (d+1) ::ₘ r) :=
  .split (eq ▸ hs)

/-- Two deepest slots are siblings in some tree with this depth profile. -/
private theorem deepest {s : Multiset Nat} (hs : Profile s) :
    s = {0} ∨ ∃ d r, s = (d+1) ::ₘ (d+1) ::ₘ r ∧ Profile (d ::ₘ r) ∧
      ∀ x ∈ s, x ≤ d+1 := by
  induction hs with
  | root => exact Or.inl rfl
  | @split k l prev ih =>
    right
    rcases ih with base | ⟨d,r,e,h,bd⟩
    · have hk : k ∈ ({0} : Multiset Nat) := base ▸ mem_cons_self _ _
      have : k = 0 := by simpa using hk
      subst k
      refine ⟨0,l,rfl,prev,?_⟩
      have empty : l = 0 := (cons_inj_right 0).mp base
      simp [empty]
    · by_cases top : k = d + 1
      · refine ⟨k,l,rfl,prev,?_⟩
        intro x hx
        simp only [mem_cons] at hx
        rcases hx with hx | hx | hx
        · omega
        · omega
        · have := bd x (mem_cons_of_mem hx)
          omega
      · have kin : k ∈ (d+1) ::ₘ (d+1) ::ₘ r := e ▸ mem_cons_self _ _
        have kr : k ∈ r := by simpa [top] using kin
        obtain ⟨r', rfl⟩ := exists_cons_of_mem kr
        have leq : l = (d+1) ::ₘ (d+1) ::ₘ r' := by
          apply (cons_inj_right k).mp
          simpa only [cons_swap (d+1) k] using e
        subst l
        have hp : Profile ((k+1) ::ₘ (k+1) ::ₘ d ::ₘ r') :=
          .split (by simpa only [cons_swap k d] using h)
        refine ⟨d,(k+1) ::ₘ (k+1) ::ₘ r', ?_, ?_, ?_⟩
        · simp only [cons_swap (k+1) (d+1)]
        · simpa only [cons_swap (k+1) d] using hp
        · intro x hx
          have kbd := bd k (mem_cons_self _ _)
          simp only [mem_cons] at hx
          rcases hx with he | he | he | he | hr
          · omega
          · omega
          · omega
          · omega
          · exact bd x (by simp [hr])

end Huffman.Greedy

namespace Huffman.Greedy
open Multiset

variable {T : Type} (mass price : T → Nat)

private def charge (p : T × Nat) := price p.1 + mass p.1 * p.2
private def total (s : Multiset (T × Nat)) := (s.map (charge mass price)).sum

@[simp] private theorem total_cons (p : T × Nat) (s : Multiset (T × Nat)) :
    total mass price (p ::ₘ s) = charge mass price p + total mass price s := by
  simp [total]

private theorem swapCost {u v i j : Nat} (huv : u ≤ v) (hij : i ≤ j) :
    u*j + v*i ≤ u*i + v*j := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le huv
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- Place the lightest item into a deepest slot; remove it from the remaining assignment. -/
private theorem promote {s : Multiset (T × Nat)} {a : T} {r : Multiset T}
    {j : Nat} {levels : Multiset Nat}
    (items : s.map Prod.fst = a ::ₘ r) (depths : s.map Prod.snd = j ::ₘ levels)
    (light : ∀ x ∈ r, mass a ≤ mass x) (deep : ∀ i ∈ s.map Prod.snd, i ≤ j) :
    ∃ q : Multiset (T × Nat), q.map Prod.fst = r ∧ q.map Prod.snd = levels ∧
      charge mass price (a,j) + total mass price q ≤ total mass price s := by
  have ha : a ∈ s.map Prod.fst := items ▸ mem_cons_self _ _
  obtain ⟨⟨x,i⟩, hi, hxa⟩ := mem_map.mp ha
  change x = a at hxa
  subst x
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hi
  simp only [map_cons, cons_inj_right] at items
  simp only [map_cons] at depths deep
  by_cases he : i = j
  · subst i
    exact ⟨t, items, (cons_inj_right j).mp depths, by simp⟩
  · have hj : j ∈ (i ::ₘ t.map Prod.snd) := depths ▸ mem_cons_self _ _
    have hj' : j ∈ t.map Prod.snd := (mem_cons.mp hj).resolve_left (Ne.symm he)
    obtain ⟨⟨b,k⟩, hb, hkj⟩ := mem_map.mp hj'
    change k = j at hkj
    subst k
    obtain ⟨v,rfl⟩ := exists_cons_of_mem hb
    refine ⟨(b,i) ::ₘ v, by simpa only [map_cons] using items, ?_, ?_⟩
    · apply (cons_inj_right _).mp
      simpa only [map_cons, cons_swap i j] using depths
    · have hlight := light b (by rw [← items, map_cons]; exact mem_cons_self _ _)
      have hdeep := deep i (mem_cons_self _ _)
      have hcost := swapCost hlight hdeep
      simp only [total_cons, charge] at *
      omega

end Huffman.Greedy

namespace Huffman.Greedy
open Multiset
variable {A : Type} {f : A → Nat}

private theorem ordered_first {x : BTree A} {r : List (BTree A)} (h : ordered (sum_order f) (x :: r)) :
    ∀ y ∈ r, sum_order f x y := by
  intro y hy
  induction r generalizing x with
  | nil => simp at hy
  | cons b l ih =>
    cases h with
    | ordered_cons _ _ _ hx ht =>
      rcases List.mem_cons.mp hy with rfl | hm
      · exact hx
      · intro m law
        exact Nat.le_trans (hx m law) (ih ht hm m law)

private theorem coverPerm {l k : List (BTree A)} {t : BTree A} (p : l.Perm k)
    (h : cover k t) : cover l t := by
  cases h with
  | cover_one t =>
    have e : l = [t] := List.perm_singleton.mp p
    subst l
    exact .cover_one _
  | cover_node _ _ _ _ _ p' h => exact .cover_node _ _ _ _ _ (p.trans p') h

theorem buildCover {l : List (BTree A)} {t : BTree A} (h : build f l t) : cover l t := by
  induction h with
  | build_one t => exact .cover_one t
  | build_step l k t step _ ih =>
    obtain ⟨a,b,r,_,p,q⟩ := step
    exact .cover_node _ _ _ _ _ p (coverPerm q.symm ih)

variable (m c : BTree A → Nat)
variable (hm : ∀ a b, m (.node a b) = m a + m b)
variable (hc : ∀ a b, c (.node a b) = m a + c a + (m b + c b))

include hm hc

private theorem splitCharge (a b : BTree A) (d : Nat) :
    charge m c (.node a b,d) = charge m c (a,d+1) + charge m c (b,d+1) := by
  simp only [charge, hm, hc, Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

private theorem coverAssignment {l : List (BTree A)} {t : BTree A} (h : cover l t) :
    ∃ s : Multiset (BTree A × Nat), s.map Prod.fst = ↑l ∧ Profile (s.map Prod.snd) ∧
      total m c s = c t := by
  induction h with
  | cover_one t =>
    exact ⟨{(t,0)}, by simp, by simpa using Profile.root, by simp [total,charge]⟩
  | cover_node l r a b t p _ ih =>
    obtain ⟨s,hs,prof,cost⟩ := ih
    have mem : BTree.node a b ∈ s.map Prod.fst := by rw [hs]; exact List.mem_cons_self
    obtain ⟨⟨x,d⟩,hx,he⟩ := mem_map.mp mem
    change x = .node a b at he
    subst x
    obtain ⟨q,rfl⟩ := exists_cons_of_mem hx
    have tail : q.map Prod.fst = ↑r := (cons_inj_right (.node a b)).mp (by
      simpa only [map_cons] using hs)
    refine ⟨(a,d+1) ::ₘ (b,d+1) ::ₘ q, ?_, ?_, ?_⟩
    · rw [coe_eq_coe.mpr p, map_cons, map_cons, tail]
      rfl
    · simp only [map_cons] at prof ⊢
      exact .split prof
    · simp only [total_cons] at cost ⊢
      rw [splitCharge m c hm hc] at cost
      omega

/-- Every greedy build costs at most every assignment to a full tree's leaf slots. -/
private theorem buildLower (ord : ∀ x y, sum_order f x y → m x ≤ m y)
    {l : List (BTree A)} {t : BTree A} (h : build f l t) :
    ∀ s : Multiset (BTree A × Nat), s.map Prod.fst = ↑l → Profile (s.map Prod.snd) →
      c t ≤ total m c s := by
  induction h with
  | build_one t =>
    intro s items _
    have ht : t ∈ s.map Prod.fst := by rw [items]; exact List.mem_cons_self
    obtain ⟨⟨x,d⟩, hx, he⟩ := mem_map.mp ht
    change x = t at he
    subst x
    obtain ⟨q,rfl⟩ := exists_cons_of_mem hx
    simp only [total_cons,charge]
    omega
  | build_step l k t step _ ih =>
    intro s items profile
    obtain ⟨a,b,r,sorted,p,q⟩ := step
    have parts : s.map Prod.fst = a ::ₘ b ::ₘ ↑r := items.trans (coe_eq_coe.mpr p)
    have big := deepest profile
    obtain base | ⟨d,levels,lev,prof,bd⟩ := big
    · have one := congrArg Multiset.card base
      have many := congrArg Multiset.card parts
      simp at one many
      omega
    · have tailOrd : ordered (sum_order f) (b :: r) := by
        cases sorted with | ordered_cons _ _ _ _ ht => exact ht
      have alight : ∀ x ∈ b ::ₘ ↑r, m a ≤ m x := by
        intro x hx
        exact ord _ _ (ordered_first sorted x hx)
      have blight : ∀ x ∈ (↑r : Multiset _), m b ≤ m x := by
        intro x hx
        exact ord _ _ (ordered_first tailOrd x hx)
      obtain ⟨s₁,i₁,d₁,c₁⟩ := promote m c parts lev alight bd
      have bd₁ : ∀ i ∈ s₁.map Prod.snd, i ≤ d+1 := by
        intro i hi
        apply bd i
        rw [lev, ← d₁]
        exact mem_cons_of_mem hi
      obtain ⟨s₂,i₂,d₂,c₂⟩ := promote m c i₁ d₁ blight bd₁
      let next := (BTree.node a b,d) ::ₘ s₂
      have ni : next.map Prod.fst = ↑k := by
        rw [coe_eq_coe.mpr q]
        change ((BTree.node a b,d) ::ₘ s₂).map Prod.fst = BTree.node a b ::ₘ ↑r
        simp only [map_cons,i₂]
      have nd : Profile (next.map Prod.snd) := by simpa only [next,map_cons,d₂] using prof
      have bound := ih next ni nd
      simp only [next,total_cons,splitCharge m c hm hc] at bound
      omega

omit hm hc in
theorem minimum {f : A → Nat} {l : List (BTree A)} {t : BTree A} (h : build f l t) :
    cover_min A f l t := by
  refine ⟨buildCover h, ?_⟩
  intro u hu mass cost hm hc
  obtain ⟨s,hs,hp,totalCost⟩ := coverAssignment mass cost hm.node hc.node hu
  change cost t ≤ cost u
  rw [← totalCost]
  exact buildLower mass cost hm.node hc.node (fun _ _ ord => ord mass hm) h s hs hp

end Huffman.Greedy

-- !benchmark @start code_aux def=build_fun
/-- Keep the greedy construction's exact tree and certify its optimal cover. -/
def Huffman.Greedy.certify {A : Type} {f : A → Nat} {l : List (BTree A)}
    (w : {t : BTree A // build f l t}) : {t : BTree A // cover_min A f l t} :=
  ⟨w.val, Huffman.Greedy.minimum w.property⟩
-- !benchmark @end code_aux def=build_fun

def Huffman.build_fun : Huffman.BuildFunSig :=
-- !benchmark @start code def=build_fun
  fun A f l nonempty => Huffman.Greedy.certify (Huffman.buildf A f l nonempty)
-- !benchmark @end code def=build_fun
