import ToposortSort.Harness

/-!
# ToposortSort.Spec.Aux

Auxiliary predicates and projections shared by the topological-sort specs.
-/

universe u

/-- An item belongs to the input graph if it is either an explicit key or
    appears in an explicit dependency set. -/
def isGraphItem
    {α : Type u} [BEq α] [Hashable α]
    (data : Std.HashMap α (Std.HashSet α)) (x : α) : Prop :=
  data.contains x = true ∨
    ∃ (k : α) (deps : Std.HashSet α), data[k]? = some deps ∧ x ∈ deps

/-- No layer may contain a non-self dependency edge between two of its items. -/
def layerHasNoInternalDependencies
    {α : Type u} [BEq α] [Hashable α]
    (data : Std.HashMap α (Std.HashSet α)) (layer : Std.HashSet α) : Prop :=
  ∀ x, x ∈ layer →
    match data[x]? with
    | some deps => ∀ y, y ∈ layer → y ∈ deps → y = x
    | none => True

/-- The exact list produced by flattening layers with `sort = true`. -/
def flattenLayersSorted (layers : List (Std.HashSet Nat)) : List Nat :=
  Toposort.flattenLayers true layers

/-- The exact list produced by flattening layers with `sort = false`. -/
def flattenLayersUnsorted (layers : List (Std.HashSet Nat)) : List Nat :=
  Toposort.flattenLayers false layers

/-- Every non-self dependency edge appears before its dependent in a flat output. -/
def dependenciesPrecedeDependents
    (data : Std.HashMap Nat (Std.HashSet Nat)) (flat : List Nat) : Prop :=
  ∀ x deps y,
    data[x]? = some deps →
    y ∈ deps →
    y ≠ x →
    match flat.idxOf? y, flat.idxOf? x with
    | some depIx, some itemIx => depIx < itemIx
    | _, _ => False

/-- Whether `x` has appeared in one of the first `n` output layers. This
    predicate inspects only the candidate layer list and does not use any
    implementation helper. -/
def isInEarlierToposortLayer
    (layers : List (Std.HashSet Nat)) (n x : Nat) : Prop :=
  ∃ i layer, i < n ∧ layers[i]? = some layer ∧ x ∈ layer

/-- An item's non-self dependencies have all been emitted in the prefix of
    `layers` before position `n`. Missing keys are dependency-only vertices
    and therefore have no dependencies of their own. -/
def dependenciesWereEmittedEarlier
    (data : Std.HashMap Nat (Std.HashSet Nat))
    (layers : List (Std.HashSet Nat)) (n x : Nat) : Prop :=
  match data[x]? with
  | none => True
  | some deps =>
      ∀ y, y ∈ deps → y = x ∨ isInEarlierToposortLayer layers n y

/-- Independent Kahn-layer contract over the public `Nat` order domain.
    Every emitted layer is nonempty and contains exactly the graph items not
    emitted earlier whose non-self dependencies have all appeared earlier;
    every graph item is eventually emitted. This fixes complete ready layers,
    rather than merely requiring a valid topological order split into layers. -/
def completeKahnLayers
    (data : Std.HashMap Nat (Std.HashSet Nat))
    (layers : List (Std.HashSet Nat)) : Prop :=
  (∀ (i : Nat) (layer : Std.HashSet Nat), layers[i]? = some layer →
    layer.isEmpty = false) ∧
  (∀ (i : Nat) (layer : Std.HashSet Nat), layers[i]? = some layer →
    ∀ x, x ∈ layer ↔
      isGraphItem data x ∧
      ¬ isInEarlierToposortLayer layers i x ∧
      dependenciesWereEmittedEarlier data layers i x) ∧
  (∀ x, isGraphItem data x →
    isInEarlierToposortLayer layers layers.length x)

/-- Kernel projection of the ready-layer completeness direction: a graph item
    that has not appeared earlier and whose dependencies are already emitted
    must belong to the current layer. In particular, independent ready items
    cannot be split across later layers. -/
theorem completeKahnLayers_include_every_ready_item
    {data : Std.HashMap Nat (Std.HashSet Nat)}
    {layers : List (Std.HashSet Nat)}
    {i : Nat} {layer : Std.HashSet Nat} {x : Nat}
    (hcomplete : completeKahnLayers data layers)
    (hlayer : layers[i]? = some layer)
    (hitem : isGraphItem data x)
    (hnotEarlier : ¬ isInEarlierToposortLayer layers i x)
    (hdependencies : dependenciesWereEmittedEarlier data layers i x) :
    x ∈ layer := by
  exact ((hcomplete.2.1 i layer hlayer) x).mpr
    ⟨hitem, hnotEarlier, hdependencies⟩
