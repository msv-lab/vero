import Huffman.Harness
import Huffman.Impl.Huffman
import Huffman.Spec.Build

/-!
# Huffman.Spec.Huffman

Frozen specifications translated from Coq's `Huffman.v`.

DO NOT MODIFY — this file is frozen curator-given content.
-/

/-- Coq theorem `huffman_build_minimum` translated as a proof obligation. -/
def spec_huffman_build_minimum (impl : RepoImpl) : Prop :=
  ∀ (A : Type) [DecidableEq A] (empty : A) (m : List A),
    ∀ (c : Code A) (t : BTree A),
      unique_prefix c →
      in_alphabet m c →
      build
        (fun x => impl.huffman.number_of_occurrences A x m)
        (List.map (fun x => BTree.leaf (Prod.fst x)) (impl.huffman.frequency_list A m))
        t →
      impl.huffman.weight A m (impl.huffman.compute_code A t) ≤
        impl.huffman.weight A m c

/-- Coq theorem `not_null_m` translated as a proof obligation. -/
def spec_not_null_m (impl : RepoImpl) : Prop :=
  ∀ (A : Type) [DecidableEq A] (empty : A) (m : List A), m ≠ []

namespace HuffmanSourceModel

def increment {A : Type} [DecidableEq A] (a : A) : List (A × Nat) → List (A × Nat)
  | [] => [(a,1)]
  | (b,n)::l => if a=b then (a,n+1)::l else (b,n)::increment a l

def frequencies {A : Type} [DecidableEq A] : List A → List (A × Nat)
  | [] => []
  | a::m => increment a (frequencies m)

def occurrences {A : Type} [DecidableEq A] (a : A) : List A → Nat
  | [] => 0
  | b::m => if a=b then occurrences a m + 1 else occurrences a m


def paths {A : Type} : BTree A → Code A
  | .leaf a => [(a,[])]
  | .node l r =>
    (paths l).map (fun p => (p.1,false :: p.2)) ++
    (paths r).map (fun p => (p.1,true :: p.2))

def code (A : Type) [DecidableEq A] (m : List A) : Code A :=
  let f := fun a => occurrences a m
  let forest := (frequencies m).map (fun p => BTree.leaf p.1)
  ((HuffmanBuildModel.merge f forest.length (HuffmanBuildModel.sort f forest)).map paths).getD []

end HuffmanSourceModel

/-- The exact stable source merge applies to messages with at least two distinct symbols.
    The Lean contract also assigns the empty table to an empty message and the single empty path
    `[(a, [])]` to a message whose only distinct symbol is `a`. -/
def spec_huffman_stable_code (impl : RepoImpl) : Prop :=
  ∀ (A : Type) [DecidableEq A] (empty : A) (m : List A),
    (impl.huffman.huffman A empty m).1 = HuffmanSourceModel.code A m
