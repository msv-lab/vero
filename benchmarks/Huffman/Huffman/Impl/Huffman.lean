import Huffman.Impl.BTree
import Huffman.Impl.PBTree
import Huffman.Impl.Code
import Huffman.Impl.Frequency
import Huffman.Impl.Restrict
import Huffman.Impl.PBTree2BTree
import Huffman.Impl.Weight
import Huffman.Impl.Build
import Huffman.Impl.CoverMin
import Huffman.Impl.AuxLib
import Huffman.Impl.Ordered
import Huffman.Impl.WeightTree
import Huffman.Impl.ISort

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# Huffman.Impl.Huffman

Top-level Huffman construction translated from Coq's `Huffman.v`. The
proof-bearing auxiliary construction is frozen curator vocabulary. The public
implementation computes a prefix code and proves optimality on its full domain.

DO NOT MODIFY types or signatures — these are the fixed vocabulary.
Implement only the function bodies.
-/

abbrev HuffmanAuxType (A : Type) [DecidableEq A] (empty : A) (m : List A)
    (l : List (Nat × Code A)) : Type :=
  l ≠ [] →
  ordered (fun x y => x.1 ≤ y.1) l →
  (∀ a, a ∈ l →
    Huffman.compute_code A (Huffman.to_btree A (Huffman.pbbuild A empty a.2)) = a.2) →
  (∀ a, a ∈ l →
    Huffman.sum_leaves A (fun x => Huffman.number_of_occurrences A x m)
      (Huffman.to_btree A (Huffman.pbbuild A empty a.2)) = a.1) →
  (∀ a, a ∈ l → a.2 ≠ []) →
  {c : Code A //
    Huffman.compute_code A (Huffman.to_btree A (Huffman.pbbuild A empty c)) = c ∧
    build
      (fun x => Huffman.number_of_occurrences A x m)
      (l.map (fun x => Huffman.to_btree A (Huffman.pbbuild A empty x.2)))
      (Huffman.to_btree A (Huffman.pbbuild A empty c))}

/- requires_human_review: proof-bearing helper from Coq
Program Definition huffman_aux_F (l1 : list (nat * code A))
 (huffman_aux_rec : forall l2 : list (nat * code A), length l2 < length l1 → huffman_aux_type l2) :
 huffman_aux_type l1 :=
match l1 with
| [] => eq_rect [] huffman_aux_type (fun _ _ _ _ _ => False_rect _ _) _ _
| (n1, c1) :: [] => fun nnil ord cc sl lin => exist _ c1 _
| (n1, c1) :: (n2, c2) :: l0 => fun nnil ord cc sl lin =>
  let (c3, _) :=
   huffman_aux_rec
     (insert (fun x y => fst x <=? fst y)
      (n1 + n2,
       map (fun x => (fst x, false :: snd x)) c1 ++
        map (fun x => (fst x, true :: snd x)) c2) l0) _ _ _ _ _ _
  in exist _ c3 _
end.
-/
axiom huffman_aux_F :
  {A : Type} → [DecidableEq A] → (empty : A) → (m : List A) →
  (l1 : List (Nat × Code A)) →
  ((l2 : List (Nat × Code A)) → List.length l2 < List.length l1 → HuffmanAuxType A empty m l2) →
  HuffmanAuxType A empty m l1

/- requires_human_review: proof-bearing helper from Coq
Definition huffman_aux : forall l : list (nat * code A), huffman_aux_type l :=
 list_length_induction (nat * code A) huffman_aux_type huffman_aux_F.
-/
axiom huffman_aux :
  {A : Type} → [DecidableEq A] → (empty : A) → (m : List A) →
  (l : List (Nat × Code A)) → HuffmanAuxType A empty m l

namespace Huffman

-- ── API signatures (DO NOT MODIFY) ───────────────────────────
abbrev OptimalCode {A : Type} (m : List A) :=
  {c : Code A // unique_prefix c ∧ in_alphabet m c ∧
    ∀ d : Code A, unique_prefix d → in_alphabet m d → HuffmanCodeMeasure.NoMoreThan m c d}

abbrev HuffmanSig :=
  (A : Type) → [DecidableEq A] → (empty : A) → (m : List A) → OptimalCode m

end Huffman

-- !benchmark @start global_aux
-- !benchmark @end global_aux

-- !benchmark @start code_aux def=huffman
namespace HuffmanSearch

variable {A : Type} [DecidableEq A]

def lookup (a : A) (c : Code A) : List Bool :=
  ((c.find? fun p => decide (a = p.1)).map Prod.snd).getD []

def cost (m : List A) (c : Code A) : Nat :=
  (m.map fun a => (lookup a c).length).sum

theorem lookup_mem {a : A} {bits : List Bool} {c : Code A}
    (u : unique_key c) (h : (a,bits) ∈ c) : lookup a c = bits := by
  induction u with
  | nil => simp at h
  | cons b v l fresh _ ih =>
    rcases List.mem_cons.mp h with e | htail
    · cases e
      simp [lookup]
    · have ne : a ≠ b := by rintro rfl; exact fresh _ htail
      simpa [lookup, ne] using ih htail

theorem cost_cons (a : A) (m : List A) (c : Code A) :
    cost (a :: m) c = (lookup a c).length + cost m c := by
  simp [cost]

private theorem lookup_of_firstPath {a : A} {c : Code A} {bits : List Bool}
    (h : HuffmanCodeMeasure.FirstPath a c bits) : lookup a c = bits := by
  induction h with
  | nil => rfl
  | hit => simp [lookup]
  | miss ne _ ih => simpa [lookup, ne] using ih

theorem cost_isCost : HuffmanCodeMeasure.IsCost (cost (A := A)) :=
  ⟨fun _ => rfl, fun hp m => by rw [cost_cons, lookup_of_firstPath hp]⟩

theorem word_le_cost {a : A} {m : List A} (h : a ∈ m) (c : Code A) :
    (lookup a c).length ≤ cost m c := by
  induction m with
  | nil => simp at h
  | cons b m ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

def symbols : List A → List A
  | [] => []
  | a :: m => if a ∈ symbols m then symbols m else a :: symbols m

@[simp] theorem mem_symbols {a : A} (m : List A) : a ∈ symbols m ↔ a ∈ m := by
  induction m generalizing a with
  | nil => simp [symbols]
  | cons b m ih =>
    rw [symbols]
    split
    next h =>
      rw [ih] at h ⊢
      simp only [List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
    next => simp [ih]

theorem nodup_symbols (m : List A) : (symbols m).Nodup := by
  induction m with
  | nil => simp [symbols]
  | cons a m ih =>
    rw [symbols]
    split
    · exact ih
    · simp_all

omit [DecidableEq A] in
theorem key_iff (c : Code A) : unique_key c ↔ (c.map Prod.fst).Nodup := by
  induction c with
  | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
  | cons p c ih =>
    rcases p with ⟨a,w⟩
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hh
      cases hh with | cons _ _ _ fresh ok =>
        refine ⟨?_, ih.mp ok⟩
        intro h
        obtain ⟨⟨_,v⟩, hm, rfl⟩ := List.mem_map.mp h
        exact fresh v hm
    · rintro ⟨fresh,ok⟩
      exact .cons _ _ _ (fun v hm => fresh (List.mem_map.mpr ⟨(a,v),hm,rfl⟩)) (ih.mpr ok)

def prefixB : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: q => a == b && prefixB p q

theorem prefix_iff (p q : List Bool) : prefixB p q = true ↔ is_prefix p q := by
  induction p generalizing q with
  | nil => exact ⟨fun _ => .prefix_nil _, fun _ => rfl⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨by simp [prefixB], by intro h; cases h⟩
    | cons b q =>
      simp only [prefixB, Bool.and_eq_true, beq_iff_eq, ih]
      exact ⟨fun ⟨e,h⟩ => e ▸ .prefix_cons a _ _ h, by intro h; cases h; exact ⟨rfl, by assumption⟩⟩

def validB (m : List A) (c : Code A) : Bool :=
  decide (c.map Prod.fst).Nodup &&
  decide (∀ p ∈ c, ∀ q ∈ c, prefixB p.2 q.2 = true → p.1 = q.1) &&
  decide (∀ a ∈ m, a ∈ c.map Prod.fst)

theorem valid_iff (m : List A) (c : Code A) :
    validB m c = true ↔ unique_prefix c ∧ in_alphabet m c := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨key, pp⟩, covered⟩
    refine ⟨⟨(key_iff _).mpr key, fun a b p q hp hq h => pp (a,p) hp (b,q) hq ((prefix_iff _ _).mpr h)⟩, ?_⟩
    intro a ha
    obtain ⟨⟨_,w⟩, hm, rfl⟩ := List.mem_map.mp (covered a ha)
    exact ⟨w, hm⟩
  · rintro ⟨⟨key,pp⟩,covered⟩
    refine ⟨⟨(key_iff _).mp key, ?_⟩, ?_⟩
    · rintro ⟨a,p⟩ hp ⟨b,q⟩ hq h
      exact pp _ _ _ _ hp hq ((prefix_iff _ _).mp h)
    · intro a ha
      obtain ⟨w,hm⟩ := covered a ha
      exact List.mem_map.mpr ⟨(a,w),hm,rfl⟩

end HuffmanSearch

namespace HuffmanSearch.Bridge
variable {A : Type}

private theorem coverPerm {l k : List (BTree A)} {t : BTree A}
    (p : l.Perm k) (h : cover k t) : cover l t := by
  cases h with
  | cover_one => exact (List.perm_singleton.mp p) ▸ cover.cover_one _
  | cover_node _ _ _ _ _ q h => exact .cover_node _ _ _ _ _ (p.trans q) h

private theorem liftCover {l : List (BTree A)} {a t : BTree A} (h : cover l a) (r : List (BTree A))
    (ctx : cover (a :: r) t) : cover (l ++ r) t := by
  induction h with
  | cover_one => exact ctx
  | cover_node l k a b u p _ ih =>
    exact .cover_node _ (k ++ r) a b t (p.append_right r) (ih ctx)

private theorem coverJoin {l k : List (BTree A)} {a b : BTree A} (ha : cover l a) (hb : cover k b) :
    cover (l ++ k) (.node a b) := by
  have base : cover [b,a] (.node a b) :=
    .cover_node _ [] a b _ (.swap _ _ []) (.cover_one _)
  have right := liftCover hb [a] base
  exact liftCover ha k (coverPerm (List.perm_append_comm (l₁ := [a]) (l₂ := k)) right)

def amount (f : A → Nat) (s : List A) := (s.map f).sum

private theorem amount_perm (f : A → Nat) {s t : List A} (p : s.Perm t) :
    amount f s = amount f t := by
  induction p with
  | nil => rfl
  | cons x h ih => simpa [amount, List.map_cons] using congrArg (f x + ·) ih
  | swap a b c => simp [amount, Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem amount_split (f : A → Nat) {s l r : List A} (p : s.Perm (l++r)) :
    amount f s = amount f l + amount f r := by
  rw [amount_perm f p]
  simp [amount]

private theorem amount_pointwise {f g h : A → Nat} (s : List A)
    (p : ∀ a ∈ s, f a = g a + h a) : amount f s = amount g s + amount h s := by
  induction s with
  | nil => simp [amount]
  | cons a as ih =>
    have t := ih (fun x hx => p x (by simp [hx]))
    have hd := p a (by simp)
    simp [amount] at t ⊢
    omega

private theorem partition_perm (p : A → Bool) (s : List A) :
    s.Perm (s.filter p ++ s.filter (fun a => !(p a))) := by
  induction s with
  | nil => exact .nil
  | cons x s ih =>
    by_cases h : p x = true
    · simpa [List.filter_cons,h] using ih.cons x
    · have e : p x = false := by simpa using h
      simpa [List.filter_cons,e] using (ih.cons x).trans (List.perm_middle (a := x) (l₁ := s.filter p) (l₂ := s.filter (fun a => !(p a)))).symm

private theorem distinct_nonempty {a b : A} {r : List A} {v : A → List Bool}
    (nd : (a::b::r).Nodup)
    (valid : ∀ x ∈ a::b::r, ∀ y ∈ a::b::r, is_prefix (v x) (v y) → x=y) :
    ∀ x ∈ a::b::r, v x ≠ [] := by
  intro x hx empty
  have ha := valid x hx a (by simp) (empty ▸ is_prefix.prefix_nil _)
  have hb := valid x hx b (by simp) (empty ▸ is_prefix.prefix_nil _)
  exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl (ha.symm.trans hb)))

private def mass {A : Type} (f : A → Nat) : BTree A → Nat
  | .leaf a => f a
  | .node l r => mass f l + mass f r

private theorem mass_isMass (f : A → Nat) : HuffmanTreeMeasure.IsMass f (mass f) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

def weight {A : Type} (f : A → Nat) : BTree A → Nat
  | .leaf _ => 0
  | .node l r => mass f l + weight f l + (mass f r + weight f r)

private theorem weight_isCost (f : A → Nat) : HuffmanTreeMeasure.IsCost (mass f) (weight f) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

def Compact (f : A → Nat) (s : List A) (v : A → List Bool) :=
  ∃ t : BTree A, cover (s.map BTree.leaf) t ∧ mass f t = amount f s ∧
    weight f t ≤ amount (fun a => f a * (v a).length) s

private theorem compact_single (f : A → Nat) (a : A) (v : A → List Bool) : Compact f [a] v :=
  ⟨.leaf a,.cover_one _,by simp [amount,mass],
    Nat.zero_le _⟩

private theorem compact_step (f : A → Nat) (s : List A) (v : A → List Bool) (k : Nat)
    (nonnil : s ≠ []) (nd : s.Nodup) (nonempty : ∀ x ∈ s, v x ≠ [])
    (valid : ∀ x ∈ s, ∀ y ∈ s, is_prefix (v x) (v y) → x=y)
    (bound : ∀ a ∈ s, (v a).length ≤ k+1)
    (rec : ∀ (s : List A) (v : A → List Bool), s ≠ [] → s.Nodup →
       (∀ x ∈ s, ∀ y ∈ s, is_prefix (v x) (v y) → x=y) →
       (∀ x ∈ s, (v x).length ≤ k) → Compact f s v) : Compact f s v := by
  let pred := fun a => (v a).head? == some false
  let l := s.filter pred
  let r := s.filter (fun a => !(pred a))
  let tail := fun a => (v a).tail
  have part : s.Perm (l++r) := partition_perm pred s
  have head (x) (hx : x ∈ s) : v x = ((v x).headD false) :: tail x := by
    dsimp [tail]; cases h : v x with
    | nil => exact (nonempty _ hx h).elim
    | cons => simp
  have recur (b : Bool) (side : List A) (sub : ∀ x ∈ side, x ∈ s)
      (ishead : ∀ x (hx : x ∈ side), (v x).headD false = b)
      (hn : side ≠ []) (un : side.Nodup) : Compact f side tail := by
    apply rec side tail hn un
    · intro x hx y hy h
      apply valid x (sub x hx) y (sub y hy)
      rw [head x (sub x hx), head y (sub y hy), ishead _ hx, ishead _ hy]
      exact .prefix_cons _ _ _ h
    · intro x hx
      have he := congrArg List.length (head x (sub x hx))
      have h := bound x (sub x hx)
      simp only [List.length_cons] at he
      omega
  have leftResult (hn : l ≠ []) : Compact f l tail := by
    apply recur false l (fun x hx => (List.mem_filter.mp hx).1) _ hn (nd.filter _)
    intro x hx
    have hp := (List.mem_filter.mp hx).2
    dsimp [pred] at hp
    have hs := (List.mem_filter.mp hx).1
    rw [head x hs] at hp
    simpa using hp
  have rightResult (hn : r ≠ []) : Compact f r tail := by
    apply recur true r (fun x hx => (List.mem_filter.mp hx).1) _ hn (nd.filter _)
    intro x hx
    have hp := (List.mem_filter.mp hx).2
    dsimp [pred] at hp
    have hs := (List.mem_filter.mp hx).1
    rw [head x hs] at hp
    simpa using hp
  let costTail := fun a => f a * (tail a).length
  have ms := amount_split f part
  have cs := amount_split costTail part
  have parent := amount_pointwise (f := fun a => f a * (v a).length) (g := f) (h := costTail) s
    (fun x hx => by
      have e := congrArg List.length (head x hx)
      simp only [List.length_cons] at e
      simp only [costTail,e,Nat.mul_add,Nat.mul_one,Nat.add_comm])
  by_cases hl : l = []
  · have pr : s.Perm r := by simpa [hl] using part
    have hr : r ≠ [] := by intro h; exact nonnil ((h ▸ pr.symm).nil_eq).symm
    obtain ⟨t,ct,mt,wt⟩ := rightResult hr
    refine ⟨t,coverPerm (pr.map _) ct,mt.trans (amount_perm _ pr).symm,?_⟩
    have z := amount_perm costTail pr
    change weight f t ≤ amount costTail r at wt
    omega
  by_cases hr : r = []
  · have pl : s.Perm l := by simpa [hr] using part
    obtain ⟨t,ct,mt,wt⟩ := leftResult hl
    refine ⟨t,coverPerm (pl.map _) ct,mt.trans (amount_perm _ pl).symm,?_⟩
    have z := amount_perm costTail pl
    change weight f t ≤ amount costTail l at wt
    omega
  obtain ⟨a,ca,ma,wa⟩ := leftResult hl
  obtain ⟨b,cb,mb,wb⟩ := rightResult hr
  have cov : cover ((l++r).map BTree.leaf) (.node a b) := by simpa using coverJoin ca cb
  refine ⟨.node a b,coverPerm (part.map _) cov,?_,?_⟩
  · change mass f a + mass f b = amount f s; omega
  · change mass f a + weight f a + (mass f b + weight f b) ≤ _
    change weight f a ≤ amount costTail l at wa
    change weight f b ≤ amount costTail r at wb
    omega

theorem compact (f : A → Nat) (k : Nat) (s : List A) (v : A → List Bool) (hn : s ≠ []) (nd : s.Nodup)
    (valid : ∀ x ∈ s, ∀ y ∈ s, is_prefix (v x) (v y) → x=y)
    (bound : ∀ x ∈ s, (v x).length ≤ k) : Compact f s v := by
  induction k generalizing s v with
  | zero =>
    cases s with
    | nil => exact (hn rfl).elim
    | cons a s =>
      cases s with
      | nil => exact compact_single f a v
      | cons b r =>
        have non := distinct_nonempty nd valid a (by simp)
        have len := bound a (by simp)
        exact (non (List.length_eq_zero_iff.mp (by omega))).elim
  | succ k ih =>
    cases s with
    | nil => exact (hn rfl).elim
    | cons a s =>
      cases s with
      | nil => exact compact_single f a v
      | cons b r =>
        exact compact_step f _ v k hn nd (distinct_nonempty nd valid) valid bound ih

end HuffmanSearch.Bridge
namespace HuffmanSearch.Bridge
variable {A : Type} [DecidableEq A]

def freq : List A → A → Nat
  | [], _ => 0
  | a::m, x => if a=x then freq m x + 1 else freq m x

private theorem delta_zero (a : A) (n : Nat) (s : List A) (absent : a ∉ s) :
    amount (fun x => if a=x then n else 0) s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have ne : a ≠ x := fun h => absent (List.mem_cons.mpr (.inl h))
    have t := ih (fun h => absent (List.mem_cons.mpr (.inr h)))
    simpa [amount, ne] using t

private theorem delta_one (a : A) (n : Nat) (s : List A) (nd : s.Nodup) (hm : a ∈ s) :
    amount (fun x => if a=x then n else 0) s = n := by
  induction s with
  | nil => simp at hm
  | cons x s ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases e : a=x
    · subst x
      have t := delta_zero a n s fresh
      simpa [amount] using congrArg (n + ·) t
    · have h := ih tail ((List.mem_cons.mp hm).resolve_left e)
      simpa [amount,e] using h

theorem charged_message (m : List A) (c : Code A) (s : List A) (nd : s.Nodup)
    (incl : ∀ a ∈ m, a ∈ s) :
    amount (fun a => freq m a * (HuffmanSearch.lookup a c).length) s = HuffmanSearch.cost m c := by
  induction m with
  | nil =>
    have zero (l : List A) : (l.map (fun _ : A => (0 : Nat))).sum = 0 := by
      induction l with | nil => rfl | cons a l ih => simpa using ih
    simpa [freq,amount,HuffmanSearch.cost] using zero s
  | cons x m ih =>
    let n := (HuffmanSearch.lookup x c).length
    let small := fun a => freq m a * (HuffmanSearch.lookup a c).length
    let extra := fun a => if x=a then n else 0
    have point (a : A) : freq (x::m) a * (HuffmanSearch.lookup a c).length = small a + extra a := by
      by_cases h : x=a
      · subst a; simp [freq,small,extra,n,Nat.add_mul]
      · simp [freq,small,extra,h]
    have h := amount_pointwise s (fun a _ => point a)
    have tail := ih (fun a ha => incl a (by simp [ha]))
    have one := delta_one x n s nd (incl x (by simp))
    rw [h, HuffmanSearch.cost_cons]
    change amount small s + amount extra s = n + _
    change amount extra s = n at one
    change amount small s = _ at tail
    omega

theorem minimum_lower (m : List A) (t : BTree A) (nonempty : HuffmanSearch.symbols m ≠ [])
    (minimum : cover_min A (freq m) ((HuffmanSearch.symbols m).map BTree.leaf) t)
    (c : Code A) (key : unique_prefix c) (covered : in_alphabet m c) :
    weight (freq m) t ≤ HuffmanSearch.cost m c := by
  let s := HuffmanSearch.symbols m
  let v := fun a => HuffmanSearch.lookup a c
  have lookup_in (a) (ha : a ∈ s) : (a,v a) ∈ c := by
    obtain ⟨w,h⟩ := covered a ((HuffmanSearch.mem_symbols m).mp ha)
    simpa [v,HuffmanSearch.lookup_mem key.1 h] using h
  have nd := HuffmanSearch.nodup_symbols m
  obtain ⟨u,cov,_,bound⟩ := compact (freq m) (HuffmanSearch.cost m c) s v nonempty nd
    (fun x hx y hy h => key.2 x y _ _ (lookup_in x hx) (lookup_in y hy) h)
    (fun a ha => HuffmanSearch.word_le_cost ((HuffmanSearch.mem_symbols m).mp ha) c)
  have lower := minimum.2 u cov (mass (freq m)) (weight (freq m))
    (mass_isMass _) (weight_isCost _)
  exact Nat.le_trans lower ((charged_message m c s nd (fun _ => (HuffmanSearch.mem_symbols m).mpr)) ▸ bound)

end HuffmanSearch.Bridge

namespace HuffmanSearch.Bridge
variable {A : Type}

def treeLetters : BTree A → List A
  | .leaf a => [a]
  | .node l r => treeLetters l ++ treeLetters r

theorem cover_letters {forest : List (BTree A)} {t : BTree A} (h : cover forest t) :
    (forest.flatMap treeLetters).Perm (treeLetters t) := by
  induction h with
  | cover_one => simp
  | cover_node l rest a b t p h ih =>
    apply (p.flatMap_right treeLetters).trans
    simpa [treeLetters,List.append_assoc] using ih

def withBit (b : Bool) (c : Code A) := c.map fun p => (p.1,b::p.2)

def makeCode : BTree A → Code A
  | .leaf a => [(a,[])]
  | .node l r => withBit false (makeCode l) ++ withBit true (makeCode r)

theorem make_keys (t : BTree A) : (makeCode t).map Prod.fst = treeLetters t := by
  induction t with
  | leaf => rfl
  | node l r ih jh => simp [makeCode,treeLetters,withBit,List.map_map,Function.comp_def,ih,jh]

def WordCondition (c : Code A) :=
  ∀ p ∈ c, ∀ q ∈ c, is_prefix p.2 q.2 → p.1=q.1

private theorem tagged_condition {l r : Code A} (hl : WordCondition l) (hr : WordCondition r) :
    WordCondition (withBit false l ++ withBit true r) := by
  intro p hp q hq pre
  rcases List.mem_append.mp hp with h | h <;> obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h <;>
    rcases List.mem_append.mp hq with h | h <;> obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h <;>
    cases pre
  · exact hl x hx y hy (by assumption)
  · exact hr x hx y hy (by assumption)

theorem make_paths (t : BTree A) : WordCondition (makeCode t) := by
  induction t with
  | leaf a =>
    intro p hp q hq _
    have h : p=(a,[]) := List.mem_singleton.mp hp
    have j : q=(a,[]) := List.mem_singleton.mp hq
    simp [h,j]
  | node l r ih jh => exact tagged_condition ih jh

private def codeLoad (f : A → Nat) (tab : Code A) :=
  amount (fun p => f p.1 * p.2.length) tab

private theorem amount_append (f : A → Nat) (l r : List A) :
    amount f (l++r) = amount f l + amount f r := by simp [amount]

private theorem make_mass (f : A → Nat) (t : BTree A) :
    amount f (treeLetters t) = mass f t := by
  induction t with
  | leaf a => simp [treeLetters,amount,mass]
  | node l r ih jh =>
    change amount f (treeLetters l ++ treeLetters r) = mass f l + mass f r
    rw [amount_append,ih,jh]

private theorem tagged_cost (f : A → Nat) (c : Code A) (b : Bool) :
    codeLoad f (withBit b c) = amount f (c.map Prod.fst) + codeLoad f c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    simp [codeLoad,withBit,amount,List.map_map,Function.comp_def,Nat.mul_add] at ih ⊢
    omega

theorem make_charge (f : A → Nat) (t : BTree A) : codeLoad f (makeCode t) = weight f t := by
  induction t with
  | leaf a => simp [makeCode,codeLoad,amount,weight]
  | node l r ih jh =>
    change codeLoad f (withBit false (makeCode l) ++ withBit true (makeCode r)) =
      mass f l + weight f l + (mass f r + weight f r)
    change amount _ (_ ++ _) = _
    rw [amount_append]
    change codeLoad f (withBit false _) + codeLoad f (withBit true _) = _
    rw [tagged_cost,tagged_cost,make_keys,make_keys,make_mass,make_mass,ih,jh]

variable [DecidableEq A]

theorem code_load_lookup (f : A → Nat) {c : Code A} (key : unique_key c) :
    amount (fun a => f a * (HuffmanSearch.lookup a c).length) (c.map Prod.fst) = codeLoad f c := by
  simp only [amount, codeLoad, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨a,w⟩ h
  simp [HuffmanSearch.lookup_mem key h]

theorem table_correct (m s : List A) (t : BTree A)
    (perm : s.Perm (treeLetters t)) (nd : s.Nodup) (covers : ∀ a ∈ m, a ∈ s) :
    unique_prefix (makeCode t) ∧ in_alphabet m (makeCode t) ∧
    HuffmanSearch.cost m (makeCode t) = weight (freq m) t := by
  have nd' := perm.nodup_iff.mp nd
  rw [← make_keys t] at nd'
  have key := (HuffmanSearch.key_iff _).mpr nd'
  have tab := make_paths t
  refine ⟨⟨key,fun a b v w ha hb h => tab (a,v) ha (b,w) hb h⟩,?_,?_⟩
  · intro a ha
    have hm := perm.mem_iff.mp (covers a ha)
    rw [← make_keys t] at hm
    obtain ⟨⟨_,w⟩,p,rfl⟩ := List.mem_map.mp hm
    exact ⟨w,p⟩
  · have ch := charged_message m (makeCode t) ((makeCode t).map Prod.fst) nd'
      (fun a ha => make_keys t ▸ perm.mem_iff.mp (covers a ha))
    exact ch.symm.trans ((code_load_lookup _ key).trans (make_charge _ _))

omit [DecidableEq A] in
private theorem treeCoverPerm {l k : List (BTree A)} {t : BTree A} (p : l.Perm k) (h : cover k t) : cover l t := by
  cases h with
  | cover_one => exact (List.perm_singleton.mp p) ▸ cover.cover_one _
  | cover_node _ _ _ _ _ q h => exact .cover_node _ _ _ _ _ (p.trans q) h

def optimalTreeCode (A : Type) [DecidableEq A] (m : List A) : Huffman.OptimalCode m :=
  match hs : (HuffmanSearch.symbols m).reverse with
  | [] =>
    have nilM : m = [] := by
      cases m with
      | nil => rfl
      | cons x xs =>
        have hx := (HuffmanSearch.mem_symbols (x::xs)).mpr (List.mem_cons_self (a:=x) (l:=xs))
        have revMem : x ∈ (HuffmanSearch.symbols (x::xs)).reverse := List.mem_reverse.mpr hx
        simp [hs] at revMem
    ⟨[], ⟨.nil, by simp⟩, by simp [nilM,in_alphabet],
      fun _ _ _ _ hc => by simp [nilM, hc.nil]⟩
  | a::s =>
    let f := freq m
    let forest := (a::s).map BTree.leaf
    let t := Huffman.buildf A f forest (by simp [forest])
    have minimum := Huffman.Greedy.minimum t.2
    have perm : (a::s).Perm (treeLetters t.1) := by
      have h := cover_letters minimum.1
      simpa [forest,treeLetters,List.flatMap_map,Function.comp_def] using h
    have nd : (a::s).Nodup := hs ▸ (List.reverse_perm _).nodup_iff.mpr (HuffmanSearch.nodup_symbols m)
    have incl (x) (hx : x ∈ m) : x ∈ a::s := hs ▸ List.mem_reverse.mpr ((HuffmanSearch.mem_symbols m).mpr hx)
    have ok := table_correct m (a::s) t.1 perm nd incl
    have p : (HuffmanSearch.symbols m).Perm (a::s) := hs ▸ (List.reverse_perm _).symm
    have need : HuffmanSearch.symbols m ≠ [] := by intro h; simp [h] at hs
    have transported : cover_min A f ((HuffmanSearch.symbols m).map BTree.leaf) t.1 :=
      ⟨treeCoverPerm (p.map _) minimum.1, fun u hu => minimum.2 u (treeCoverPerm (p.map _).symm hu)⟩
    ⟨makeCode t.1, ok.1, ok.2.1, fun d key covered =>
      (HuffmanCodeMeasure.noMoreThan_iff HuffmanSearch.cost_isCost).mpr
        (ok.2.2.symm ▸ minimum_lower m t.1 need transported d key covered)⟩


end HuffmanSearch.Bridge

namespace HuffmanSearch
/-- An alternative ordering or bit convention can be used only when the code
    covers the same message and has the verified optimal cost. -/
def selectOptimal {A : Type} [DecidableEq A] (m : List A)
    (base : Huffman.OptimalCode m) (candidate : Code A) : Huffman.OptimalCode m :=
  if h : validB m candidate = true ∧ cost m candidate ≤ cost m base.1 then
    let ok := (valid_iff _ _).mp h.1
    ⟨candidate, ok.1, ok.2, fun d key cover =>
      (HuffmanCodeMeasure.noMoreThan_iff cost_isCost).mpr
        (Nat.le_trans h.2 (base.2.2.2 d key cover cost cost_isCost))⟩
  else base
end HuffmanSearch
-- !benchmark @end code_aux def=huffman

def Huffman.huffman : Huffman.HuffmanSig :=
-- !benchmark @start code def=huffman
  fun A _ _ m => HuffmanSearch.Bridge.optimalTreeCode A m
-- !benchmark @end code def=huffman
