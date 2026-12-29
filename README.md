[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/im_od_lc/build.yml?label=Lean%204)](https://github.com/catskillsresearch/im_od_lc/actions/workflows/build.yml)

# Inner Models, Ordinal Definability, and Large Cardinals in Lean 4

A Lean 4 formalization of inner model theory, ordinal definability, and large cardinals, built on Mathlib's ordinals, cardinals, and `ZFSet`.

The-Anh Vu-Le's Lean formalization of Alejandro Poveda's *The failure of the Ultimate-L conjecture* is included as pinned Lake dependencies. The mathematics is Poveda's. The Lean proofs are Vu-Le's work, not this repository's. This repository exports his Corollary 3.8 (`V = Ultimate-L` implies that there is no supercompact cardinal) and Corollary 3.9 (if ZFC with an extendible cardinal is consistent, the Ultimate-L conjecture fails). Those theorems are stated over countable models of ZFC. They are not translated into this repository's `ZFSet` development. Upstream documents departures from the paper, and upstream states that no person has reviewed the definitions.

## Build

```sh
lake exe cache get
lake build
```

Outside the Berkeley development, every theorem of this repository uses only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The exported Ultimate-L corollaries likewise use only those three axioms. The Berkeley derivation of Theorem 3.11 depends on `sorryAx` through the placeholders in [ImOdLc/Stubs/](ImOdLc/Stubs/). Large-cardinal assumptions and unformalized background results are explicit hypotheses, and the Berkeley derivation additionally takes its unproved steps as explicit open obligations. The inventory is in [sources/DEPENDENCIES.md](sources/DEPENDENCIES.md).

CI rejects Lean warnings other than the `sorry` warnings of `ImOdLc/Stubs/`, rejects `sorry` anywhere else, and checks that every file uses the module system. The first build of the Ultimate-L import closure compiles several hundred thousand lines of Lean and takes substantially longer than the rest of the library.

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
- [ImOdLc/Forcing/](ImOdLc/Forcing/): forcing over V through the internal weak forcing relation: posets and κ-directed closure, names, the maximum principle, □_κ and the forcing theorem. `Extensions.lean` adds further extensions presented by projections, names for sequences, and the Lévy collapse.
- [ImOdLc/Tower/](ImOdLc/Tower/): generalized stationarity, the full and countable stationary towers, Skolem hulls of expanded structures, and supercompactness measures on P_δ(X), and a Boolean-valued Łoś theorem for generic ultrapowers.
- [ImOdLc/UltimateLResults.lean](ImOdLc/UltimateLResults.lean): exports The-Anh Vu-Le's proofs of Poveda's **Corollary 3.8** (`corollary_3_8`) and **Corollary 3.9** (`corollary_3_9`) from [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l). The statements are over countable models of ZFC. They are not bridged to this repository's `ZFSet` development.
- [ImOdLc/Poveda/](ImOdLc/Poveda/): this repository's partial development of Poveda's forcing with end-extending models, kept where the Berkeley development depends on it: Definition 2.4, Lemmas 2.6, 2.7, 2.8 and 2.12, Corollaries 2.9 and 2.13, the density content of Lemmas 2.14–2.15, Claim 2.17.2 for the full tower, and the notions in `SealingDefs.lean` that Berkeley imports. The stub-dependent derivation of Theorem 2.1 and of Section 3 has been removed.
- [ImOdLc/UB/](ImOdLc/UB/): universally Baire sets through complementing trees, inside forcing extensions and generic ultrapowers, and L(ℝ, Γ) inside an extension.
- [ImOdLc/Berkeley/](ImOdLc/Berkeley/): the Berkeley paper on a canonical model. It defines canonical functions and sets, the model N, cover and approximation, weak extender models, and extendibility and the HOD Hypothesis inside a transitive model. **Theorem 3.11** (`theorem_3_11`) concludes from a proper class of extendible cardinals that some transitive set model of ZFC has an extendible cardinal and fails the HOD Hypothesis. The conclusion is the existence of this countermodel, together with its semantic negation of the conjecture; no proof calculus is formalized. The derivation is partial:
  - Derived (13): 2.3(2), 2.7, 2.9, 2.13, 2.14, 2.20, 2.21, 2.22, 3.1, 3.2, 3.9, 3.11, 3.13, several of them only in their combinatorial core. 2.20–2.22 are conditional on Lemma 2.19 and are not wired into the main derivation.
  - Partly derived (3): the core of 2.8, the cover half of 3.6, and 3.10 for extendibility.
  - Stubbed: the Martin–Woodin fact in 3.1 and Woodin's Theorems 226 and 227 from *Suitable extender models I*.
  - Hypotheses (`ExternalHypotheses`): 3.6 (approximation), 3.8, the HOD Dichotomy, and six standard facts. The correspondence between clubs and the countable tower and the nonexistence in ZF of an injection from a measurable μ into P(λ) for λ < μ are proved.
  - Open obligations (`OpenObligations`, 13 fields): 2.3(1), 2.3(3)–(4) with 2.29, 2.4, 2.6, 2.15, 3.3, 3.7, 3.12, the remaining parts of 2.8, 2.13, 3.9 and 3.11, and that N models ZF.
  - Not separately formalized: 2.5, 2.10, 2.11 (off the path to 3.11) and 2.16, 2.18, 2.19, 2.23, 2.24, 2.26–2.28, 2.30–2.32 (absorbed into obligations).
- [ImOdLc/Stubs/](ImOdLc/Stubs/): `sorry` placeholders for cited results used by the Berkeley development.
- [berkeley/](berkeley/): a December 28, 2026 development of the same paper in The-Anh Vu-Le's set-model framework. It defines canonical functions and sets and the model `N`, proves club existence on `P_{ω₁}(X)`, Theorem 3.6 from Woodin 2019 Theorem 6.26, and the covering input to Proposition 3.13 from Theorem 3.7. Theorem 3.11 is recorded only as a conditional implication from named hypotheses. The map from numbered results to Lean names is in [berkeley/STATUS.md](berkeley/STATUS.md). The December 27 skeleton in `ImOdLc/Berkeley/` is unchanged.

The internal well-orderings used for choice in L and HOD follow the standard scheme of comparing ranks and then the least defining parameters and formula codes. They are distinct from the external orderings `LOrder` and `ODOrder`. If every set is constructible, then GCH holds (`gch_of_VEqualsL`).

## Acknowledgements

Alejandro Poveda proved the Ultimate-L results formalized here. The-Anh Vu-Le wrote the Lean formalization in [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) and its supporting libraries [lean4-set-model](https://github.com/vltanh/lean4-set-model), [lean4-steel2009](https://github.com/vltanh/lean4-steel2009), [lean4-woodin2019](https://github.com/vltanh/lean4-woodin2019) and [lean4-larson2012](https://github.com/vltanh/lean4-larson2012). Those proofs are his work. Upstream documents departures from the paper, and upstream states that no person has reviewed the definitions. Licenses and upstream credit files are kept under [`vendor/`](vendor/). See also [`NOTICE`](NOTICE) and [`PROVENANCE.md`](PROVENANCE.md).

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
- Berkeley Inner Model Theory Group, *A canonical model of set theory* (2026). [`sources/berkeley2026_canonical_model.pdf`](sources/berkeley2026_canonical_model.pdf) is the December 27 copy used by the older skeleton. The December 28 copy is [`sources/berkeley2026_canonical_model_dec28.pdf`](sources/berkeley2026_canonical_model_dec28.pdf), from [Gabriel Goldberg's page](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf).

Dependency notes for the Phase III proofs are in [`sources/DEPENDENCIES.md`](sources/DEPENDENCIES.md). Additional reference papers:

- W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic-2019* (2019). [`sources/woodin2019_ims_notes.pdf`](sources/woodin2019_ims_notes.pdf), from [the IMS archive](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf).
- J. R. Steel, *The Derived Model Theorem*, notes (2008). [`sources/steel2008_derived_model_theorem.pdf`](sources/steel2008_derived_model_theorem.pdf), from [Steel's papers page](https://math.berkeley.edu/~steel/papers/dm.pdf).
- P. B. Larson, *Six lectures on the stationary tower*, lecture notes (2012). [`sources/larson2012_six_lectures_stationary_tower.pdf`](sources/larson2012_six_lectures_stationary_tower.pdf), from [Larson's page](https://paulblarson.github.io/toronto_tower.pdf).
- D. Blue, P. B. Larson, G. Sargsyan, *Nairian models* (2025). [`sources/blue_larson_sargsyan2025_nairian_models.pdf`](sources/blue_larson_sargsyan2025_nairian_models.pdf), from [arXiv:2501.18958](https://arxiv.org/abs/2501.18958).
- S. Müller, G. Sargsyan, *Towards a generic absoluteness theorem for Chang models* (2025). [`sources/muller_sargsyan2025_chang_models.pdf`](sources/muller_sargsyan2025_chang_models.pdf), from [arXiv:2304.07623](https://arxiv.org/abs/2304.07623).
- J. D. Hamkins, *Extensions with the approximation and cover properties have no new large cardinals* (2003). [`sources/hamkins2003_approximation_cover.pdf`](sources/hamkins2003_approximation_cover.pdf), from [arXiv:math/0307229](https://arxiv.org/abs/math/0307229).
- D. Ikegami, N. Trang, *On supercompactness of ω₁* (2021). [`sources/ikegami_trang2021_supercompactness_omega1.pdf`](sources/ikegami_trang2021_supercompactness_omega1.pdf), from [arXiv:1904.01815](https://arxiv.org/abs/1904.01815).
- T. Usuba, *Choiceless Löwenheim–Skolem property and uniform definability of grounds* (2021). [`sources/usuba2021_choiceless_lowenheim_skolem.pdf`](sources/usuba2021_choiceless_lowenheim_skolem.pdf), from [arXiv:1904.00895](https://arxiv.org/abs/1904.00895).
- J. Spoerl, *Cardinals Beyond Choice and the HOD-Dichotomy*, master's thesis, University of Barcelona (2020). [`sources/spoerl2020_cardinals_beyond_choice_hod_dichotomy.pdf`](sources/spoerl2020_cardinals_beyond_choice_hod_dichotomy.pdf), from [the University of Barcelona repository](https://diposit.ub.edu/bitstreams/7cf6497e-0aef-4e41-bc1c-a84ef0aa63f0/download).
- G. Goldberg, *Even ordinals and the Kunen inconsistency* (2021). [`sources/goldberg_even_ordinals_2006.01084.pdf`](sources/goldberg_even_ordinals_2006.01084.pdf), from [arXiv:2006.01084](https://arxiv.org/abs/2006.01084).
- W. H. Woodin, *The AD⁺ duality program, the HOD conjecture, and the Ultimate-L conjecture* (2026). [`sources/woodin2026_ad_plus_duality.pdf`](sources/woodin2026_ad_plus_duality.pdf), open access from [the Japanese Journal of Mathematics](https://doi.org/10.1007/s11537-026-2541-4) (via the Internet Archive).
- J. Cummings, *Iterated forcing and elementary embeddings*, in *Handbook of Set Theory* (2010). [`sources/cummings2010_iterated_forcing.pdf`](sources/cummings2010_iterated_forcing.pdf), from [the author's page](https://www.math.cmu.edu/users/jcumming/papers/repaper_finished_june_2008.pdf) (via the Internet Archive).
- T. Eisworth, J. Roitman, *CH with no Ostaszewski spaces* (1999). [`sources/eisworth_roitman1999_ostaszewski.pdf`](sources/eisworth_roitman1999_ostaszewski.pdf), from [the AMS](https://www.ams.org/tran/1999-351-07/S0002-9947-99-02407-1/S0002-9947-99-02407-1.pdf) (via the Internet Archive).
- J. Zapletal, *A new proof of Kunen's inconsistency* (1996). [`sources/zapletal1996_kunen_inconsistency.pdf`](sources/zapletal1996_kunen_inconsistency.pdf), from [the AMS](https://www.ams.org/proc/1996-124-07/S0002-9939-96-03281-9/S0002-9939-96-03281-9.pdf) (via the Internet Archive).
- W. H. Woodin, J. Davis, D. Rodríguez, *The HOD Dichotomy* (2016). [`sources/woodin_davis_rodriguez2016_hod_dichotomy.pdf`](sources/woodin_davis_rodriguez2016_hod_dichotomy.pdf), from [arXiv:1605.00613](https://arxiv.org/abs/1605.00613).
