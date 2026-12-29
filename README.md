[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/im_od_lc/build.yml?label=Lean%204)](https://github.com/catskillsresearch/im_od_lc/actions/workflows/build.yml)

# Inner Models, Ordinal Definability, and Large Cardinals in Lean 4

A Lean 4 formalization of inner model theory, ordinal definability, and large cardinals, built on Mathlib's ordinals, cardinals, and `ZFSet`.

## Build

```sh
lake exe cache get
lake build
```

The development uses only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Large-cardinal assumptions are explicit hypotheses.

## Contents

- [ImOdLc/Ordinals.lean](ImOdLc/Ordinals.lean): ordinals, well-orderings, limit ordinals, transfinite induction and recursion, and initial ordinals.
- [ImOdLc/Cardinals.lean](ImOdLc/Cardinals.lean): equinumerosity, countable cardinalities, iterated power sets, and Cantor's theorem.
- [ImOdLc/CumulativeHierarchy.lean](ImOdLc/CumulativeHierarchy.lean): the cumulative hierarchy and models of Zermelo set theory with choice, including V_(ω + ω).
- [ImOdLc/FirstOrder.lean](ImOdLc/FirstOrder.lean): first-order set theory, satisfaction, elementary embeddings, and definable subsets.
- [ImOdLc/LargeCardinals.lean](ImOdLc/LargeCardinals.lean): strongly inaccessible, Mahlo, measurable, strongly compact, supercompact, extendible, and exacting cardinals. If κ is strongly inaccessible, then V_κ models ZFC.
- [ImOdLc/Mostowski.lean](ImOdLc/Mostowski.lean): the Mostowski collapse lemma.
- [ImOdLc/Ultrapower.lean](ImOdLc/Ultrapower.lean): set-sized ultrapowers, Łoś's theorem, well-foundedness and extensionality, and the elementary embedding into the Mostowski collapse with critical point a measurable cardinal.
- [ImOdLc/Constructible.lean](ImOdLc/Constructible.lean): the definable power set, Gödel's constructible hierarchy, closure properties of L, reflection for continuous hierarchies, and an external canonical well-ordering of L.
- [ImOdLc/Scott1961.lean](ImOdLc/Scott1961.lean): local agreement of V and L, preservation of ordinals by elementary embeddings, and the core transfer argument for Scott's 1961 theorem (`scott_1961_of_transfer`), whose hypothesis is discharged in `ScottTheorem.lean`.
- [ImOdLc/OrdinalDefinable.lean](ImOdLc/OrdinalDefinable.lean): Lévy reflection, ordinal definable sets, hereditarily ordinal definable sets, an external canonical well-ordering of OD, and basic closure lemmas. The full closure properties and the axioms for HOD are proved in `HODModel.lean`.
- [ImOdLc/Definability.lean](ImOdLc/Definability.lean): a compositional library showing that predicates on sets are expressed by a single first-order formula, uniformly across a collection of classes.
- [ImOdLc/MeasurableDefinability.lean](ImOdLc/MeasurableDefinability.lean): first-order definability of measurable cardinals and of the least measurable cardinal.
- [ImOdLc/InternalDefinability.lean](ImOdLc/InternalDefinability.lean): a characterization of the definable power set `Def` through sets of satisfying assignments.
- [ImOdLc/InnerModels.lean](ImOdLc/InnerModels.lean): the axioms of ZF and ZFC for transitive classes (`ModelsZFClass`, `ModelsZFCClass`), certified transfinite recursion inside such classes, Replacement in L, and `L_modelsZF`.
- [ImOdLc/AbsoluteConstructibility.lean](ImOdLc/AbsoluteConstructibility.lean): first-order definitions of `Def` and of `L_α`, which are absolute for class models of ZF, and the minimality of L (`L_minimal`).
- [ImOdLc/ScottTheorem.lean](ImOdLc/ScottTheorem.lean): **Scott's theorem** (`scott_1961`): if a measurable cardinal exists, then V ≠ L. The domain of the ultrapower is a stage V_θ in which L is computed internally.
- [ImOdLc/Condensation.lean](ImOdLc/Condensation.lean): absoluteness of basic set operations and of the computation of L for stages L_α, and the Condensation lemma (`condensation`) for stages that compute their own initial segments, which occur arbitrarily high in L.
- [ImOdLc/FormulaCodes.lean](ImOdLc/FormulaCodes.lean): formulas coded as finite programs that are themselves sets, with an evaluator that runs inside any class model of ZF.
- [ImOdLc/CodeOrder.lean](ImOdLc/CodeOrder.lean): a lexicographic well-ordering of coded descriptions and the induced well-ordering of the sets they describe.
- [ImOdLc/OrdinalNames.lean](ImOdLc/OrdinalNames.lean): first-order definability of ordinal definability, a definable well-ordering of OD by (stage, parameters, formula code), and an enumeration of OD by pairs of ordinals.
- [ImOdLc/HODModel.lean](ImOdLc/HODModel.lean): closure of OD and HOD under pairing and power sets, Separation and Replacement in HOD, and **Myhill–Scott's theorem** (`HOD_modelsZFC`) that HOD satisfies ZFC, with choice functions inside HOD.
- [ImOdLc/ConstructibleOrder.lean](ImOdLc/ConstructibleOrder.lean): a recursively defined well-ordering on each L_α that is itself a set in L, `L_subset_OD`, `L_subset_HOD`, internal choice in L, and `L_modelsZFC`.
- [ImOdLc/ModernRefutations.lean](ImOdLc/ModernRefutations.lean): statements, as propositions (without proofs), of the results of Aguilera–Bagaria–Lücke on exacting cardinals, Poveda on Ultimate-L, and the Berkeley Inner Model Theory Group on the HOD Conjecture. Notions involving forcing or provability are supplied as parameters.

The internal well-orderings used for choice in L and HOD follow the standard scheme of comparing ranks and then the least defining parameters and formula codes. They are distinct from the external orderings `LOrder` and `ODOrder`. GCH in L is not formalized.

## References

Downloaded reference papers are kept in [`sources/`](sources/).

- L. C. Paulson, *The relative consistency of the axiom of choice — mechanized using Isabelle/ZF* (2003). [`sources/paulson2003_ac_isabelle_zf.pdf`](sources/paulson2003_ac_isabelle_zf.pdf), from [arXiv:2104.12674](https://arxiv.org/abs/2104.12674).
- J. P. Aguilera, J. Bagaria, P. Lücke, *Large cardinals, structural reflection, and the HOD Conjecture* (2024). [`sources/aguilera_bagaria_lucke2024_exacting.pdf`](sources/aguilera_bagaria_lucke2024_exacting.pdf), from [arXiv:2411.11568](https://arxiv.org/abs/2411.11568).
- A. Poveda, *The failure of the Ultimate-L conjecture* (2026). [`sources/poveda2026_ultimate_l_false.pdf`](sources/poveda2026_ultimate_l_false.pdf), from [arXiv:2612.36019](https://arxiv.org/abs/2612.36019).
- D. S. Scott, *Measurable cardinals and constructible sets* (1961). [`sources/scott1961_measurable_cardinals.pdf`](sources/scott1961_measurable_cardinals.pdf), from [CMU-HoTT/scott](https://github.com/CMU-HoTT/scott/blob/main/pdfs/1961-measurable-cardinals-and-constructible-sets.pdf).
- W. H. Woodin, *In search of Ultimate-L* (2017). [`sources/woodin2017_in_search_of_ultimate_l.pdf`](sources/woodin2017_in_search_of_ultimate_l.pdf), from [the Bulletin of Symbolic Logic](https://doi.org/10.1017/bsl.2016.34).
- Berkeley Inner Model Theory Group, *A canonical model of set theory* (2026). [`sources/berkeley2026_canonical_model.pdf`](sources/berkeley2026_canonical_model.pdf), from [Gabriel Goldberg's page](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf).
