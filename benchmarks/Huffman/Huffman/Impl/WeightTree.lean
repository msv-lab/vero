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

/-- Sum of leaf weights for the ordering and optimality contracts. The contracts use these
    fixed measures so their certificates are independent of the editable weight slots. -/
def mass {A : Type} (f : A → Nat) : BTree A → Nat
  | .leaf a => f a
  | .node left right => mass f left + mass f right

/-- Sum over leaves of each leaf's weight times its depth. -/
def cost {A : Type} (f : A → Nat) : BTree A → Nat
  | .leaf _ => 0
  | .node left right => mass f left + cost f left + (mass f right + cost f right)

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
  decide (HuffmanTreeMeasure.mass f x ≤ HuffmanTreeMeasure.mass f y)

def sum_order {A : Type} (f : A → Nat) (x y : BTree A) : Prop :=
  HuffmanTreeMeasure.mass f x ≤ HuffmanTreeMeasure.mass f y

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
