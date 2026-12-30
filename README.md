[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/im_od_lc/build.yml?label=Lean%204)](https://github.com/catskillsresearch/im_od_lc/actions/workflows/build.yml)

# Inner Models, Ordinal Definability, and Large Cardinals in Lean 4

A Lean 4 formalization of inner model theory, ordinal definability, and large cardinals, built on Mathlib's ordinals, cardinals, and `ZFSet`.

The-Anh Vu-Le's Lean formalization of Alejandro Poveda's *The failure of the Ultimate-L conjecture* and its supporting libraries are vendored unmodified as contained Lake path dependencies under [`vendor/`](vendor/) (800 Lean files, 271,458 lines: the exact transitive import closure of `ImOdLc`). The mathematics is Poveda's. The Lean proofs are Vu-Le's work, not this repository's. This repository exports his Corollary 3.8 (`V = Ultimate-L` implies that there is no supercompact cardinal) and Corollary 3.9 (if ZFC with an extendible cardinal is consistent, the Ultimate-L conjecture fails). Those theorems are stated over countable models of ZFC. They are not translated into this repository's `ZFSet` development. Upstream documents departures from the paper, and upstream states that no person has reviewed the definitions.

## Build

```sh
lake exe cache get
lake build
```

Every theorem of this repository uses only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The exported Ultimate-L corollaries likewise use only those three axioms. The Berkeley derivation of Theorem 3.11 is conditional on the structure `TBD`, whose fields are the unproved steps listed below. Large-cardinal assumptions and unformalized background results are explicit hypotheses. The inventory is in [sources/DEPENDENCIES.md](sources/DEPENDENCIES.md).

CI rejects Lean warnings, rejects `sorry`, and checks that every file uses the module system. The first build of the Ultimate-L import closure compiles several hundred thousand lines of Lean and takes substantially longer than the rest of the library.

## Contents

- [ImOdLc/Ordinals.lean](ImOdLc/Ordinals.lean): ordinals, well-orderings, limit ordinals, transfinite induction and recursion, and initial ordinals.
- [ImOdLc/Cardinals.lean](ImOdLc/Cardinals.lean): equinumerosity, countable cardinalities, iterated power sets, and Cantor's theorem.
- [ImOdLc/CumulativeHierarchy.lean](ImOdLc/CumulativeHierarchy.lean): the cumulative hierarchy and models of Zermelo set theory with choice, including V_(ω + ω).
- [ImOdLc/FirstOrder.lean](ImOdLc/FirstOrder.lean): first-order set theory, satisfaction, elementary embeddings, and definable subsets.
- [ImOdLc/LargeCardinals.lean](ImOdLc/LargeCardinals.lean): strongly inaccessible, Mahlo, measurable, strongly compact, supercompact, extendible, and exacting cardinals. If κ is strongly inaccessible, then V_κ models ZFC.
- [ImOdLc/InfinitaryLogic.lean](ImOdLc/InfinitaryLogic.lean): syntax and semantics of the infinitary logic `L_{κ,κ}`, and Łoś's theorem for ultraproducts by κ-complete ultrafilters.
- [ImOdLc/StronglyCompactLogic.lean](ImOdLc/StronglyCompactLogic.lean): an uncountable cardinal is strongly compact if and only if every κ-satisfiable theory of `L_{κ,κ}` sentences is satisfiable (`isStronglyCompact_iff_lkkCompact`). Strongly compact cardinals are regular.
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
- [ImOdLc/OmegaCondensation.lean](ImOdLc/OmegaCondensation.lean): `L_ω` is the set of hereditarily finite sets, every nonempty elementary substructure of `L_ω` is `L_ω` itself (`elementary_substructure_Lstage_omega_eq`), and its Mostowski collapse is `L_ω` (`collapseOf_elementary_Lstage_omega`).
- [ImOdLc/MacIverCondensation.lean](ImOdLc/MacIverCondensation.lean): identification of this repository's hierarchy with David R. MacIver's `lStage`, the general condensation theorem (`condensation_limit`) that the Mostowski collapse of a nonempty elementary substructure of a limit stage `L_λ` with `ω < λ` is some `L_β` with `β ≤ λ`, and the combined statement (`condensation_of_limit`) for every limit ordinal. The imported development is vendored under [`vendor/topology-by-example/`](vendor/topology-by-example/) from [DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example).
- [ImOdLc/MacIverGCH.lean](ImOdLc/MacIverGCH.lean): **`V = L` implies GCH** (`gch_of_VEqualsL`): if every set is constructible, then `2 ^ κ = κ⁺` for every infinite cardinal `κ`. The argument applies MacIver's theorem `gchIn_of_satisfies_axL` to the universe of all sets, which is a transitive model of `axL` under `V = L`.
- [ImOdLc/Examples/LargeCardinals.lean](ImOdLc/Examples/LargeCardinals.lean): worked examples for inaccessible, Mahlo, measurable, strongly compact, supercompact, exacting, and extendible cardinals, including that `ℵ₀` and `ℵ₁` fail these definitions, that the cardinality of a lower universe is inaccessible, and a concrete `L_{κ,κ}` sentence.
- [ImOdLc/Examples/InnerModels.lean](ImOdLc/Examples/InnerModels.lean): worked examples for the early stages of `L`, a definable subset of `L_1`, membership of `ω` in OD and of `{ω}` in HOD, the ordering `∅ <_L {∅}`, condensation at `ω`, the Mostowski collapse of `{{∅}}`, a principal-ultrafilter ultrapower, and agreement of `V_n` with `L_n`.
- [ImOdLc/FormulaCodes.lean](ImOdLc/FormulaCodes.lean): formulas coded as finite programs that are themselves sets, with an evaluator that runs inside any class model of ZF.
- [ImOdLc/CodeOrder.lean](ImOdLc/CodeOrder.lean): a lexicographic well-ordering of coded descriptions and the induced well-ordering of the sets they describe.
- [ImOdLc/OrdinalNames.lean](ImOdLc/OrdinalNames.lean): first-order definability of ordinal definability, a definable well-ordering of OD by (stage, parameters, formula code), and an enumeration of OD by pairs of ordinals.
- [ImOdLc/HODModel.lean](ImOdLc/HODModel.lean): closure of OD and HOD under pairing and power sets, Separation and Replacement in HOD, and **Myhill–Scott's theorem** (`HOD_modelsZFC`) that HOD satisfies ZFC, with choice functions inside HOD.
- [ImOdLc/ConstructibleOrder.lean](ImOdLc/ConstructibleOrder.lean): a recursively defined well-ordering on each L_α that is itself a set in L, `L_subset_OD`, `L_subset_HOD`, internal choice in L, and `L_modelsZFC`.
- [ImOdLc/ModernRefutations.lean](ImOdLc/ModernRefutations.lean): statements, as propositions over `ZFSet`, of the results of Aguilera–Bagaria–Lücke on exacting cardinals (proved in `ExactingTheorem.lean`) and Poveda on Ultimate-L. The Poveda propositions remain as statements of the paper in this vocabulary and are not proved here.
- [ImOdLc/PartialEmbeddings.lean](ImOdLc/PartialEmbeddings.lean): elementary embeddings `j : X → M` from possibly nontransitive elementary substructures, and reflection of finitely many definable relations to one stage V_ζ.
- [ImOdLc/Kunen.lean](ImOdLc/Kunen.lean): **Kunen's inconsistency** (`kunen_inconsistency`) for embeddings of substructures, via an ω-Jónsson algebra in the Galvin–Prikry form.
- [ImOdLc/Relativization.lean](ImOdLc/Relativization.lean): relativization of formulas to a set and restriction of embeddings to a fixed set.
- [ImOdLc/ParamOD.lean](ImOdLc/ParamOD.lean): first-order definitions of OD_{x} and HOD_{x} and a definable well-ordering of HOD_{x} (`hodWithOrder`).
- [ImOdLc/InternalEmbeddings.lean](ImOdLc/InternalEmbeddings.lean): a first-order characterization of elementary embeddings from elementary substructures.
- [ImOdLc/CriticalSequence.lean](ImOdLc/CriticalSequence.lean): critical sequences of exact embeddings. By Kunen's inconsistency λ is the supremum of the critical sequence (`ExactEmb.critSup_eq`) and has countable cofinality.
- [ImOdLc/ExactingLifting.lean](ImOdLc/ExactingLifting.lean): lifting of the critical point (Aguilera–Bagaria–Lücke, Lemma 2.3 and Corollary 2.5).
- [ImOdLc/ExactingTheorem.lean](ImOdLc/ExactingTheorem.lean): **exacting cardinals and HOD** (Aguilera–Bagaria–Lücke, Theorem 2.10): an exacting cardinal λ is regular in HOD_{V_λ} (`exactingRegularInHODWith`), so an exacting cardinal implies V ≠ HOD (`exactingImpliesNotHOD`).
- [ImOdLc/UltimateLResults.lean](ImOdLc/UltimateLResults.lean): exports The-Anh Vu-Le's proofs of Poveda's **Corollary 3.8** (`corollary_3_8`) and **Corollary 3.9** (`corollary_3_9`) from [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l). The statements are over countable models of ZFC. They are not bridged to this repository's `ZFSet` development.
- [ImOdLc/Berkeley/](ImOdLc/Berkeley/): At the time of writing this proof is a moving target for its original authors, so we sketch out the main structure but leave a number of supporting statements as hypotheses. The development works in The-Anh Vu-Le's `SetModel` and `Woodin2019` libraries, over a countable model `V` of ZFC. The class `N` is carried as a parameter, because the construction of `L(C_η)[F_η]` is not formalized. Notions inside `N` are the corresponding predicates of the structure `(N, ∈)`, and Definition 3.5 is the choiceless weak extender model `IsChoicelessWeakExtender`. **Theorem 3.11** (`theorem_3_11`) says that if `V` has a proper class of extendible cardinals and `TBD` holds of `N`, then some countable model of ZFC has an extendible cardinal and fails the HOD hypothesis. `hodConjecture_fails` is the resulting negation of Vu-Le's `HODConjecture`. The theorem is conditional.
  - Proved here: the cover half of Theorem 3.6, covering at a singular limit from covering at cofinally many smaller cardinals, a proper class of singular limits of extendibles, Proposition 3.13 from the cover property and Woodin's Theorem 227, the ZF fact that a measurable cardinal does not inject into the power set of a smaller ordinal, the successor comparison between `HOD^W` and `N`, and the appeal to the HOD dichotomy inside `W`.
  - Fields of `TBD`: `inner` (Section 2, `N` is an inner model of ZF), `thm_3_7` (Theorem 3.7), `thm_3_10` (Theorem 3.10 for extendibility), `prop_3_12` (Proposition 3.12), `woodin_227` (Woodin, *Suitable extender models I*, Theorem 227), and `woodin_226` (Woodin, Theorem 226, producing the extension `W`). The approximation half of Theorem 3.6 is used in the paper's proof of Theorem 3.10 and is not a separate field.

The internal well-orderings used for choice in L and HOD follow the standard scheme of comparing ranks and then the least defining parameters and formula codes. They are distinct from the external orderings `LOrder` and `ODOrder`. If every set is constructible, then GCH holds (`gch_of_VEqualsL`).

## Acknowledgements

Alejandro Poveda proved the Ultimate-L results formalized here. The-Anh Vu-Le wrote the Lean formalization in [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) and its used supporting libraries [lean4-set-model](https://github.com/vltanh/lean4-set-model), [lean4-steel2009](https://github.com/vltanh/lean4-steel2009), and [lean4-woodin2019](https://github.com/vltanh/lean4-woodin2019), vendored as contained Lake path dependencies under [`vendor/`](vendor/). Those proofs are his work. Upstream documents departures from the paper, and upstream states that no person has reviewed the definitions. Licenses and upstream credit files are kept under [`vendor/`](vendor/). See also [`NOTICE`](NOTICE) and [`PROVENANCE.md`](PROVENANCE.md).

David R. MacIver's condensation and GCH developments are used with thanks. The vendored Lean files keep his copyright and the notes that they were written by Gemini or Claude under his direction.

The only limit ordinal at or below ω is ω itself, and condensation holds there trivially. L_ω is the set of hereditarily finite sets. Each of them can be pinned down by its own formula, so the only elementary substructure of L_ω is all of L_ω, and collapsing it just gives L_ω back. The restriction λ > ω in the general argument is a convenience: above ω the stage contains ω as an element, and with it the finite codes of formulas that first appear a few stages later, which makes it easier to describe the construction of L from inside the stage.

In the exacting-cardinal development, stages in C^(n) are replaced by stages that reflect the specific formulas used, and embeddings have domain and codomain in the same stage. Of Proposition 2.2 only the second claim, about countable sequences in λ, is formalized.

## References

Downloaded reference papers are kept in [`sources/`](sources/).

- L. C. Paulson, *The relative consistency of the axiom of choice — mechanized using Isabelle/ZF* (2003). [`sources/paulson2003_ac_isabelle_zf.pdf`](sources/paulson2003_ac_isabelle_zf.pdf), from [arXiv:2104.12674](https://arxiv.org/abs/2104.12674).
- J. P. Aguilera, J. Bagaria, P. Lücke, *Large cardinals, structural reflection, and the HOD Conjecture* (2024). [`sources/aguilera_bagaria_lucke2024_exacting.pdf`](sources/aguilera_bagaria_lucke2024_exacting.pdf), from [arXiv:2411.11568](https://arxiv.org/abs/2411.11568).
- A. Poveda, *The failure of the Ultimate-L conjecture* (2026). [`sources/poveda2026_ultimate_l_false.pdf`](sources/poveda2026_ultimate_l_false.pdf), from [arXiv:2612.36019](https://arxiv.org/abs/2612.36019).
- D. S. Scott, *Measurable cardinals and constructible sets* (1961). [`sources/scott1961_measurable_cardinals.pdf`](sources/scott1961_measurable_cardinals.pdf), from [CMU-HoTT/scott](https://github.com/CMU-HoTT/scott/blob/main/pdfs/1961-measurable-cardinals-and-constructible-sets.pdf).
- W. H. Woodin, *In search of Ultimate-L* (2017). [`sources/woodin2017_in_search_of_ultimate_l.pdf`](sources/woodin2017_in_search_of_ultimate_l.pdf), from [the Bulletin of Symbolic Logic](https://doi.org/10.1017/bsl.2016.34).
- Berkeley Inner Model Theory Group, *A canonical model of set theory* (2026). [`sources/berkeley2026_canonical_model.pdf`](sources/berkeley2026_canonical_model.pdf), from [Gabriel Goldberg's page](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf).

Dependency notes for the Phase III proofs are in [`sources/DEPENDENCIES.md`](sources/DEPENDENCIES.md). Additional reference papers:

- W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic-2019* (2019). [`sources/woodin2019_ims_notes.pdf`](sources/woodin2019_ims_notes.pdf), from [the IMS archive](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf).
- J. R. Steel, *The Derived Model Theorem*, notes (2008). [`sources/steel2008_derived_model_theorem.pdf`](sources/steel2008_derived_model_theorem.pdf), from [Steel's papers page](https://math.berkeley.edu/~steel/papers/dm.pdf).
- P. B. Larson, *Six lectures on the stationary tower*, lecture notes (2012). [`sources/larson2012_six_lectures_stationary_tower.pdf`](sources/larson2012_six_lectures_stationary_tower.pdf), from [Larson's page](https://paulblarson.github.io/toronto_tower.pdf).
- D. Blue, P. B. Larson, G. Sargsyan, *Nairian models* (2025). [`sources/blue_larson_sargsyan2025_nairian_models.pdf`](sources/blue_larson_sargsyan2025_nairian_models.pdf), from [arXiv:2501.18958](https://arxiv.org/abs/2501.18958).
- S. Müller, G. Sargsyan, *Towards a generic absoluteness theorem for Chang models* (2025). [`sources/muller_sargsyan2025_chang_models.pdf`](sources/muller_sargsyan2025_chang_models.pdf), from [arXiv:2304.07623](https://arxiv.org/abs/2304.07623).
- J. D. Hamkins, *Extensions with the approximation and cover properties have no new large cardinals* (2003). [`sources/hamkins2003_approximation_cover.pdf`](sources/hamkins2003_approximation_cover.pdf), from [arXiv:math/0307229](https://arxiv.org/abs/math/0307229).
- D. Ikegami, N. Trang, *On supercompactness of ω₁* (2021). [`sources/ikegami_trang2021_supercompactness_omega1.pdf`](sources/ikegami_trang2021_supercompactness_omega1.pdf), from [arXiv:1904.01815](https://arxiv.org/abs/1904.01815).
- T. Usuba, *Choiceless Löwenheim–Skolem property and uniform definability of grounds* (2021). [`sources/usuba2021_choiceless_lowenheim_skolem.pdf`](sources/usuba2021_choiceless_lowenheim_skolem.pdf), from [arXiv:1904.00895](https://arxiv.org/abs/1904.00895).
- W. H. Woodin, *The AD⁺ duality program, the HOD conjecture, and the Ultimate-L conjecture* (2026). [`sources/woodin2026_ad_plus_duality.pdf`](sources/woodin2026_ad_plus_duality.pdf), open access from [the Japanese Journal of Mathematics](https://doi.org/10.1007/s11537-026-2541-4) (via the Internet Archive).
- J. Cummings, *Iterated forcing and elementary embeddings*, in *Handbook of Set Theory* (2010). [`sources/cummings2010_iterated_forcing.pdf`](sources/cummings2010_iterated_forcing.pdf), from [the author's page](https://www.math.cmu.edu/users/jcumming/papers/repaper_finished_june_2008.pdf) (via the Internet Archive).
- T. Eisworth, J. Roitman, *CH with no Ostaszewski spaces* (1999). [`sources/eisworth_roitman1999_ostaszewski.pdf`](sources/eisworth_roitman1999_ostaszewski.pdf), from [the AMS](https://www.ams.org/tran/1999-351-07/S0002-9947-99-02407-1/S0002-9947-99-02407-1.pdf) (via the Internet Archive).
- J. Zapletal, *A new proof of Kunen's inconsistency* (1996). [`sources/zapletal1996_kunen_inconsistency.pdf`](sources/zapletal1996_kunen_inconsistency.pdf), from [the AMS](https://www.ams.org/proc/1996-124-07/S0002-9939-96-03281-9/S0002-9939-96-03281-9.pdf) (via the Internet Archive).
- W. H. Woodin, J. Davis, D. Rodríguez, *The HOD Dichotomy* (2016). [`sources/woodin_davis_rodriguez2016_hod_dichotomy.pdf`](sources/woodin_davis_rodriguez2016_hod_dichotomy.pdf), from [arXiv:1605.00613](https://arxiv.org/abs/1605.00613).
