import Huffman.Impl.BTree
import Huffman.Impl.Ordered

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# Huffman.Impl.WeightTree

Weight functions over binary trees translated from Coq's `WeightTree.v`.
The executable reference implementations below compute leaf-weight sums
and total tree/list weights.

DO NOT MODIFY types or signatures — these are the fixed vocabulary.
Implement only the function bodies.
-/

namespace Huffman

abbrev SumLeavesSig := (A : Type) → (A → Nat) → BTree A → Nat
abbrev WeightTreeSig := (A : Type) → (A → Nat) → BTree A → Nat
abbrev WeightTreeListSig := (A : Type) → (A → Nat) → List (BTree A) → Nat

end Huffman

namespace HuffmanTreeMeasure

/-- A leaf contributes its weight, and a node adds its children's weights. -/
structure IsMass {A : Type} (f : A → Nat) (m : BTree A → Nat) : Prop where
  leaf : ∀ a, m (.leaf a) = f a
  node : ∀ l r, m (.node l r) = m l + m r

/-- Moving a subtree one level deeper adds its mass to its cost. -/
structure IsCost {A : Type} (m c : BTree A → Nat) : Prop where
  leaf : ∀ a, c (.leaf a) = 0
  node : ∀ l r, c (.node l r) = m l + c l + (m r + c r)

theorem mass_ext {A : Type} {f : A → Nat} {m n : BTree A → Nat}
    (hm : IsMass f m) (hn : IsMass f n) : m = n := by
  funext t
  induction t with
  | leaf a => rw [hm.leaf, hn.leaf]
  | node l r hl hr => rw [hm.node, hn.node, hl, hr]

theorem cost_ext {A : Type} {m c d : BTree A → Nat}
    (hc : IsCost m c) (hd : IsCost m d) : c = d := by
  funext t
  induction t with
  | leaf a => rw [hc.leaf, hd.leaf]
  | node l r hl hr => rw [hc.node, hd.node, hl, hr]

end HuffmanTreeMeasure

-- !benchmark @start global_aux
-- !benchmark @end global_aux

-- !benchmark @start code_aux def=sum_leaves
-- !benchmark @end code_aux def=sum_leaves

def Huffman.sum_leaves : Huffman.SumLeavesSig :=
-- !benchmark @start code def=sum_leaves
  fun A f t =>
    let rec go : BTree A → Nat
      | BTree.leaf a => f a
      | BTree.node t1 t2 => go t1 + go t2
    go t
-- !benchmark @end code def=sum_leaves

def le_sum {A : Type} (f : A → Nat) (x y : BTree A) : Bool :=
  decide (Huffman.sum_leaves A f x ≤ Huffman.sum_leaves A f y)

def sum_order {A : Type} (f : A → Nat) (x y : BTree A) : Prop :=
  ∀ m : BTree A → Nat, HuffmanTreeMeasure.IsMass f m → m x ≤ m y

theorem sum_order_iff {A : Type} {f : A → Nat} {m : BTree A → Nat}
    (hm : HuffmanTreeMeasure.IsMass f m) {x y : BTree A} :
    sum_order f x y ↔ m x ≤ m y := by
  refine ⟨fun h => h m hm, fun h n hn => ?_⟩
  rwa [HuffmanTreeMeasure.mass_ext hn hm]

theorem ordered_sum_order_iff {A : Type} {f : A → Nat} {m : BTree A → Nat}
    (hm : HuffmanTreeMeasure.IsMass f m) {l : List (BTree A)} :
    ordered (sum_order f) l ↔ ordered (fun x y => m x ≤ m y) l := by
  have eq : sum_order f = (fun x y => m x ≤ m y) :=
    funext fun _ => funext fun _ => propext (sum_order_iff hm)
  rw [eq]

-- !benchmark @start code_aux def=weight_tree
-- !benchmark @end code_aux def=weight_tree

def Huffman.weight_tree : Huffman.WeightTreeSig :=
-- !benchmark @start code def=weight_tree
  fun A f t =>
    let rec go : BTree A → Nat
      | BTree.leaf _ => 0
      | BTree.node t1 t2 =>
          Huffman.sum_leaves A f t1 + go t1 +
            (Huffman.sum_leaves A f t2 + go t2)
    go t
-- !benchmark @end code def=weight_tree

-- !benchmark @start code_aux def=weight_tree_list
-- !benchmark @end code_aux def=weight_tree_list

def Huffman.weight_tree_list : Huffman.WeightTreeListSig :=
-- !benchmark @start code def=weight_tree_list
  fun A f l =>
    l.foldr (fun t acc => Huffman.weight_tree A f t + acc) 0
-- !benchmark @end code def=weight_tree_list
