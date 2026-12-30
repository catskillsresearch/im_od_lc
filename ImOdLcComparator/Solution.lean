module

public import ImOdLc.CumulativeHierarchy
public import ImOdLc.LargeCardinals
public import ImOdLc.StronglyCompactLogic
public import ImOdLc.InnerModels
public import ImOdLc.MacIverCondensation
public import ImOdLc.ConstructibleOrder
public import ImOdLc.MacIverGCH
public import ImOdLc.HODModel
public import ImOdLc.Mostowski
public import ImOdLc.ScottTheorem
public import ImOdLc.ExactingTheorem

/-!
# Palomar Solution

Imports the `ImOdLc` modules that prove all 14 compared declarations named in
`ImOdLcComparator/Challenge.lean` and `comparator.json`. Every compared theorem
depends only on `propext`, `Quot.sound`, and `Classical.choice`, with no `sorry`
and no custom axioms.

The Poveda Ultimate-L corollaries (`ImOdLc.UltimateLResults`) and the conditional
Berkeley Theorem 3.11 (`ImOdLc.Berkeley.Theorem311`) are stated over countable
models in the vendored `SetModel` / `Woodin2019` / `UltimateL` libraries and are
outside Comparator; see `PROVENANCE.md` and `formalization.yaml`.
-/
