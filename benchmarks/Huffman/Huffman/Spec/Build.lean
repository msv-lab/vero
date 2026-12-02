import Huffman.Harness
import Huffman.Impl.Build

/-!
# Huffman.Spec.Build

Frozen specifications translated from Coq's `Build.v`.

DO NOT MODIFY — this file is frozen curator-given content.
-/

/-- Coq theorem `build_comp` translated as a proof obligation. -/
def spec_build_comp (impl : RepoImpl) : Prop :=
  ∀ (A : Type) (f : A → Nat), ∀ (l1 l2 : List (BTree A)) (t1 t2 : BTree A),
    build f l1 t1 →
    build f l2 t2 →
    impl.huffman.weight_tree_list A f l1 = impl.huffman.weight_tree_list A f l2 →
    same_sum_leaves f l1 l2 →
    impl.huffman.weight_tree A f t1 = impl.huffman.weight_tree A f t2

/-- Coq theorem `build_correct` translated as a proof obligation. -/
def spec_build_correct (impl : RepoImpl) : Prop :=
  ∀ (A : Type) (f : A → Nat), ∀ (l : List (BTree A)) (t : BTree A),
    l ≠ [] → build f l t → cover_min _ f l t

/-- Coq theorem `build_cover` translated as a proof obligation. -/
def spec_build_cover (impl : RepoImpl) : Prop :=
  ∀ (A : Type) (f : A → Nat), ∀ l t, build f l t → cover l t

/-- Coq theorem `build_permutation` translated as a proof obligation. -/
def spec_build_permutation (impl : RepoImpl) : Prop :=
  ∀ (A : Type) (f : A → Nat), ∀ (l1 l2 : List (BTree A)) (t : BTree A),
    build f l1 t → List.Perm l1 l2 → build f l2 t

/-- Coq theorem `build_same_weight_tree` translated as a proof obligation. -/
def spec_build_same_weight_tree (impl : RepoImpl) : Prop :=
  ∀ (A : Type) (f : A → Nat), ∀ (l : List (BTree A)) (t1 t2 : BTree A),
    build f l t1 →
    build f l t2 →
    impl.huffman.weight_tree A f t1 = impl.huffman.weight_tree A f t2

namespace HuffmanBuildModel

/-- The sum used to order the forest is determined by its leaves. -/
def leafWeight {A : Type} (f : A → Nat) : BTree A → Nat
  | .leaf a => f a
  | .node left right => leafWeight f left + leafWeight f right

/-- Insert a merged tree before all existing trees of the same weight. -/
def insertBeforeEqual {A : Type} (f : A → Nat) (t : BTree A) : List (BTree A) → List (BTree A)
  | [] => [t]
  | u :: forest =>
      if leafWeight f t ≤ leafWeight f u then t :: u :: forest else u :: insertBeforeEqual f t forest

/-- A stable insertion sort preserves the input order of equal-weight trees. -/
def sort {A : Type} (f : A → Nat) : List (BTree A) → List (BTree A)
  | [] => []
  | t :: forest => insertBeforeEqual f t (sort f forest)

/-- Repeatedly merge the first two trees of the ordered forest, in order. -/
def merge {A : Type} (f : A → Nat) : Nat → List (BTree A) → Option (BTree A)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [t] => some t
  | fuel + 1, left :: right :: forest => merge f fuel (insertBeforeEqual f (.node left right) forest)

end HuffmanBuildModel

/-- `Build.v` defines `obuildf` by merging adjacent minima and reinserting before equal weights. -/
def spec_obuildf_ordered_merge (impl : RepoImpl) : Prop :=
  ∀ (A : Type) (f : A → Nat) (forest : List (BTree A)) (h : forest ≠ [])
    (ord : ordered (sum_order f) forest),
    some (impl.huffman.obuildf A f forest h ord).1 =
      HuffmanBuildModel.merge f forest.length forest

/-- `Build.v` defines `buildf` by stably sorting the forest and then applying `obuildf`. -/
def spec_buildf_stable_merge (impl : RepoImpl) : Prop :=
  ∀ (A : Type) (f : A → Nat) (forest : List (BTree A)) (h : forest ≠ []),
    some (impl.huffman.buildf A f forest h).1 =
      HuffmanBuildModel.merge f forest.length (HuffmanBuildModel.sort f forest)

/-- Coq's `build_fun` keeps the exact tree selected by `buildf` and proves its minimality. -/
def spec_build_fun_stable_merge (impl : RepoImpl) : Prop :=
  ∀ (A : Type) (f : A → Nat) (forest : List (BTree A)) (h : forest ≠ []),
    some (impl.huffman.build_fun A f forest h).1 =
      HuffmanBuildModel.merge f forest.length (HuffmanBuildModel.sort f forest)
