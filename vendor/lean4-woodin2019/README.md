# Woodin's IMS 2019 notes on inner models for supercompact cardinals, in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-woodin2019/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-woodin2019/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of W. Hugh Woodin, [*Notes for the IMS Summer School in Mathematical Logic-2019*](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf), version of July 19, 2019. These are lecture notes, not a refereed paper.

The notes survey the search for an analogue of Gödel's constructible universe `L` that is compatible with all large cardinals. Their main subject is a transfer principle. If an inner model `N` of the universe `V` is close to `V` at a cardinal `δ`, in the sense of Hamkins's covering and approximation properties, then `N` is close to `V` everywhere above `δ`: it is determined by a small part of itself, it contains the traces of the elementary embeddings and the ultrafilters of `V`, and the extendible, supercompact and strongly compact cardinals of `V` above `δ` keep these properties in `N`. Weak extender models for a supercompact cardinal are such models, and so is the class HOD of the hereditarily ordinal definable sets if Woodin's HOD Hypothesis holds.

**What is proved.** The formalization states the numbered results, the remarks and the claims in the running text of the notes, and proves them except for the ones described under [What is not proved](#what-is-not-proved). It is therefore incomplete, and some of its theorems are conditional. Every theorem on covers, approximation and weak extender models that the notes prove is proved by the argument of the notes, up to the departures that the report lists. Theorems of other authors, and results that the notes state without an argument, are proved too, among them Bukovský's theorem on generic extensions, the HOD Dichotomy Theorem, the Weak Sealing Theorem for the collapse of a supercompact cardinal, Goldberg's inner models in which a supercompact cardinal is the least measurable cardinal, and the theorems on stationary towers at a Woodin cardinal. The Sealing Theorem and the results that depend on it are proved from Tower Sealing at supercompact cardinals, a theorem that is later than the notes and that these theorems have as a hypothesis. A result that the notes quote from unpublished work of Cramer is a hypothesis of the claims that they derive from it. See [Conditional results](#conditional-results).

**What the audit found.** Some statements of the notes are false as printed, and are proved here in a corrected form. Some proofs have gaps, which are repaired. See [What the audit found](#what-the-audit-found).

## Status

| Part of the notes | Formalization |
| --- | --- |
| Section 1: `L` and HOD, large cardinals, extenders, `∞`-Borel sets, determinacy | Proved, except Remark 1.74(2). Theorems 1.63 and 1.65 are proved for countably complete ultrafilters |
| Section 2: universally Baire sets and the axiom `V = Ultimate-L` | Proved, except Theorem 2.6(2) and (3) |
| Section 3: the HOD Hypothesis | Proved. The bound in Remark 3.4 is proved for the `λ` of Definition 3.3 only |
| Section 4: Sealing | Proved: Theorems 4.3(2), 4.9(2), 4.10 and 4.11, Remark 4.7, and Remark 4.4 except one consistency claim. Proved from Tower Sealing at supercompact cardinals: Theorems 4.3(1), (3) and (4), 4.9(1) and (3) and 4.14, and the part of Theorem 4.5 on `AD_ℝ`. Not proved: the regularity of `Θ` in Theorem 4.5, and Lemma 4.13 |
| Section 5: the Ultimate-`L` Conjecture | The conjecture is a definition, and later work refutes it under large cardinal hypotheses. Theorem 5.3 is proved from Tower Sealing at supercompact cardinals |
| Section 6: covers, approximation, weak extender models, Axiom I₀ | Proved, except a result of Cramer that the notes quote before Theorem 6.58. The claims that the notes derive from it are proved with this result as a hypothesis. Remark 6.47, the claim on `Ω`-logic before Theorem 6.67, and Remark 6.68 for the extensions of the Sealing Theorem are proved from Tower Sealing at supercompact cardinals. Theorem 6.49 is not stated, since the notes do not define suitable extender models |

## Main results

`V` is any model of ZFC, well-founded or not, and it is countable where a theorem needs that generic filters exist. The theorems marked ★ are in the Challenge, [`palomar/Woodin2019/Challenge.lean`](palomar/Woodin2019/Challenge.lean), which states them with every definition written out in Mathlib's vocabulary. The theorems marked † are [conditional](#conditional-results).

| Notes | Lean | Statement |
| --- | --- | --- |
| Theorem 6.5 (Bukovský) ★ | [`theorem6_5`](Woodin2019/Section6/Bukovsky.lean#L197) | An inner model `N` has the uniform `δ`-cover property exactly if `V` is a generic extension of `N` by a forcing notion with the `δ`-chain condition |
| Lemma 6.12 ★ | [`lemma6_12`](Woodin2019/Section6/ElementaryChains.lean#L49) | Let `N` have the covering and approximation properties at `δ`, and let `N₀` have them in an inner model `M` that is closed under `δ`-sequences. If the elements of `N₀` in `H(δ⁺)` belong to `N`, then `N₀ ⊆ N` |
| Theorem 6.13 (Hamkins) ★ | [`theorem6_13`](Woodin2019/Section6/Uniqueness.lean#L51) | Uniqueness: an inner model with the `δ`-cover and the `δ`-approximation property is determined by its elements in `H(δ⁺)` |
| Theorem 6.15 ★ | [`theorem6_15`](Woodin2019/Section6/Definability.lean#L468) | Definability: one `Σ₂` formula defines all such models from these elements |
| Theorem 6.18 ★ | [`theorem6_18`](Woodin2019/Section6/Universality.lean#L403) | Universality: an `N`-extender with critical point at least `δ` belongs to `N` exactly if its ultrapower embedding maps the sets in `N` to sets whose traces on the finite sequences of its length are in `N` |
| Theorem 6.19 ★ | [`theorem6_19`](Woodin2019/Section6/ExtenderAbsoluteness.lean#L320) | Universality: if `j : V → M` has critical point above `δ` and `H(γ) ⊆ M`, for a strong limit cardinal `γ` with `cof(γ) ≥ δ`, then the `N`-extender of length `γ` given by `j` belongs to `N` |
| Theorem 6.22 (Hamkins) ★ | [`theorem6_22`](Woodin2019/Section6/HamkinsTheorem.lean#L165) | If `j : V → M` has critical point above `δ` and `M` is closed under `δ`-sequences, then `j(N) ⊆ N`, and `N` contains the restrictions of `j` to its sets |
| Theorems 6.26 and 6.27 ★ | [`theorem6_26`](Woodin2019/Section6/WeakExtenderCover.lean#L104), [`theorem6_27`](Woodin2019/Section6/WeakExtenderCover.lean#L109) | A weak extender model for the supercompactness of `δ` has the two properties at `δ`. It computes the singular cardinals above `δ`, and their successors, correctly |
| Theorem 6.33 ★ | [`theorem6_33`](Woodin2019/Section6/HODWeakExtender.lean#L92) | If `δ` is extendible, the HOD Hypothesis holds exactly if HOD is a weak extender model for the supercompactness of `δ` |
| Theorem 6.34 (the HOD Dichotomy Theorem) ★ | [`theorem6_34`](Woodin2019/Section6/HODWeakExtender.lean#L204) | If `δ` is extendible, then either every regular cardinal `κ ≥ δ` is `ω`-strongly measurable in HOD, or none is |
| Theorem 6.35 ★ | [`theorem6_35`](Woodin2019/Section6/HODWeakExtender.lean#L260) | If `δ` is extendible, every measurable cardinal `κ ≥ δ` is measurable in HOD |
| Theorems 6.36, 6.38, 6.39, 6.43 and 6.44 ★ | [`theorem6_36`](Woodin2019/Section6/DownwardAbsoluteness.lean#L220), [`theorem6_38`](Woodin2019/Section6/SupercompactAbsoluteness.lean#L167), [`theorem6_39`](Woodin2019/Section6/SupercompactAbsoluteness.lean#L269), [`theorem6_43`](Woodin2019/Section6/NormalFine.lean#L224), [`theorem6_44`](Woodin2019/Section6/StronglyCompact.lean#L363) | Extendible, supercompact and strongly compact cardinals of `V` above `δ` keep these properties in `N`, and `N` contains the traces of the normal fine ultrafilters |
| Theorems 6.41 and 6.65 (Goldberg) ★ | [`theorem6_41`](Woodin2019/Section6/Goldberg.lean#L87), [`theorem6_65`](Woodin2019/Section6/Goldberg.lean#L108) | If `δ` is supercompact, some inner model `N` has the two properties at `δ` and contains the traces of all sufficiently closed extenders with critical point `δ` or more, although `δ` is the least measurable cardinal of `N` |
| Theorem 6.66 ★ | [`theorem6_66_1`](Woodin2019/Section6/ExtenderTowers.lean#L135), [`theorem6_66_2`](Woodin2019/Section6/ExtenderTowers.lean#L206), [`theorem6_66_3`](Woodin2019/Section6/ExtenderTowers.lean#L615), [`theorem6_66_4`](Woodin2019/Section6/ExtenderTowers.lean#L561) | The ultrapower embedding by a `δ`-closed extender, restricted to `N`, is the ultrapower embedding by an extender in `N`, and the same is true for the maps between two such ultrapowers |
| Theorem 4.3 | [`theorem4_3_1`](Woodin2019/Section4/Sealing.lean#L63)†, [`theorem4_3_2`](Woodin2019/Section4/Sealing.lean#L75), [`theorem4_3_3`](Woodin2019/Section4/Sealing.lean#L87)†, [`theorem4_3_4`](Woodin2019/Section4/Sealing.lean#L104)† | The Sealing Theorem: after the collapse of a supercompact cardinal, with a proper class of Woodin cardinals, the universally Baire sets are the sets of reals of `L(Γ^∞, ℝ)`. This persists in further extensions, and `L(Γ^∞, ℝ)` of one extension embeds elementarily in that of the next |
| Theorem 4.5, the part on `AD_ℝ` | [`theorem4_5_adR`](Woodin2019/Section4/DeterminacyRealsTheorem.lean#L36)† | In the extensions of Theorem 4.3, `L(Γ^∞, ℝ)` satisfies the axiom of determinacy for games on the reals |
| Theorem 4.9 | [`theorem4_9_1`](Woodin2019/Section4/Sealing.lean#L205)†, [`theorem4_9_2`](Woodin2019/Section4/Sealing.lean#L217), [`theorem4_9_3`](Woodin2019/Section4/Sealing.lean#L229)† | The Weak Sealing Theorem |
| Remark 4.4 | [`remark4_4_ac`](Woodin2019/Section4/Sealing.lean#L126), [`remark4_4_ne`](Woodin2019/Section4/Sealing.lean#L140) | If `V = Ultimate-L`, then `L(Γ^∞, ℝ)` satisfies the axiom of choice, so some set of reals in this model is not universally Baire |
| Remark 1.20 (Magidor) | [`remark1_20_magidor`](Woodin2019/Section6/OnlyMeasurable.lean#L66) | A class forcing extension in which a supercompact cardinal is strongly compact and is the only measurable cardinal |
| Remark 3.7 | [`remark3_7_consistent`](Woodin2019/Section6/CodingForcingConsistency.lean#L64) | The HOD Hypothesis is consistent with an extendible cardinal |
| Theorems 4.10 and 4.11 | [`theorem4_10`](Woodin2019/Section4/Towers.lean#L97), [`theorem4_11`](Woodin2019/Section4/Towers.lean#L148) | The generic embeddings given by the two stationary towers at a Woodin cardinal |
| Theorem 4.14 | [`theorem4_14`](Woodin2019/Section4/StrongSealing.lean#L44)† | The Strong Sealing Theorem |
| Theorem 6.58 | [`theorem6_58`](Woodin2019/Section6/AxiomI0Extension.lean#L198) | If Axiom `I₀^#` holds at `λ`, then it holds at `λ` in a generic extension `V[G]` in which `V` has the covering, approximation and genericity properties at `ω₁^{V[G]}`, and every uncountable limit cardinal of `V[G]` below `λ` has uncountable cofinality in `V` |
| Theorems 6.61, 6.62 and 6.63 | [`theorem6_61`](Woodin2019/Section6/AxiomI0Theorem.lean#L202), [`theorem6_62`](Woodin2019/Section6/AxiomI0Inner.lean#L261), [`theorem6_63`](Woodin2019/Section6/AxiomI0Inner.lean#L295) | Axiom `I₀` passes down from a small generic extension to `V`, and from `V` to an inner model `N` with the covering, approximation and genericity properties, at `λ` or at cofinally many `λ' < λ`, if the sharp of `V_{λ+1}`, respectively of `N ∩ V_{λ+1}`, exists |
| Theorem 6.67 | [`theorem6_67_1`](Woodin2019/Section6/SymmetricOverInner.lean#L241), [`theorem6_67_2`](Woodin2019/Section6/Correctness.lean#L54) | For a weak extender model `N` with the `δ`-genericity property, the reals of the collapse of `δ` over `V` are those of a symmetric extension of `N`, and so are the universally Baire sets if there is a proper class of Woodin cardinals |

The Challenge also states that extenders derived from embeddings have ultrapowers (★ [`Woodin2019Challenge.exists_isUltExt_derExt`](palomar/Woodin2019/Challenge.lean#L725)) and that these are unique (★ [`Woodin2019Challenge.isUltExt_unique`](palomar/Woodin2019/Challenge.lean#L730)), which ties its definition of the ultrapower to the usual one.

The other results are in the directories [`Woodin2019/Section1/`](Woodin2019/Section1) to [`Woodin2019/Section6/`](Woodin2019/Section6). Each theorem has the number of the notes in its name and at the start of its docstring.

## Conditional results

| Hypothesis | Source | Theorems that have it |
| --- | --- | --- |
| [`TowerSealingAtSupercompacts`](Woodin2019/Section4/TowerSealing.lean#L46): if `δ` is supercompact and there is a proper class of Woodin cardinals, then Tower Sealing (Definition 4.12) holds at `δ` | Poveda, *The failure of the Ultimate-L conjecture* ([arXiv:2612.36019](https://arxiv.org/abs/2612.36019), December 2026), Theorem 3.4. It is formalized in [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) | [`theorem4_3_1`](Woodin2019/Section4/Sealing.lean#L63), [`theorem4_3_3`](Woodin2019/Section4/Sealing.lean#L87), [`theorem4_3_4`](Woodin2019/Section4/Sealing.lean#L104), [`theorem4_5_adR`](Woodin2019/Section4/DeterminacyRealsTheorem.lean#L36), [`theorem4_9_1`](Woodin2019/Section4/Sealing.lean#L205), [`theorem4_9_3`](Woodin2019/Section4/Sealing.lean#L229), [`theorem4_14`](Woodin2019/Section4/StrongSealing.lean#L44), [`theorem5_3`](Woodin2019/Section5/UltimateLConjecture.lean#L117), [`remark6_47`](Woodin2019/Section6/UltimateLConjecture.lean#L75), [`not_conjecture6_47`](Woodin2019/Section6/UltimateLConjecture.lean#L87), [`text6_67_omega_logic`](Woodin2019/Section6/OmegaLogic.lean#L442), [`remark6_68_sealed`](Woodin2019/Section6/CorrectnessTruth.lean#L199) |
| [`Text6_58_cramer`](Woodin2019/OpenClaims.lean#L113): if Axiom `I₀^#` holds at `λ`, then Axiom `I₀` holds at `γ` for cofinally many `γ < λ` | Unpublished results of Cramer, quoted on page 66 of the notes | [`text6_58_i0_without_i3`](Woodin2019/Section6/AxiomI0WithoutI3.lean#L122), [`text6_58_i0_without_i3_class`](Woodin2019/Section6/AxiomI0WithoutI3.lean#L155), [`exists_not_definable_Hc`](Woodin2019/Section6/AxiomI0WithoutI3.lean#L221) |

The notes state the theorems of Sections 4 and 5 in the first row without a proof. The proof of the Sealing Theorem to which the literature refers, that of Theorem 3.4.17 in Larson's *The Stationary Tower* (2004), was not available for this formalization. None of the theorems in the Challenge is conditional.

## What is not proved

| Claim of the notes | Why it is not proved |
| --- | --- |
| Remark 1.74(2): the consistency of ZF + DC + `AD_ℝ` from a failure of AD⁺ | The theorem behind it is stated in the literature without a proof |
| Theorem 2.6(2) and (3): `V = Ultimate-L` implies `V = HOD`, and `V` is then not a generic extension of a proper inner model | The known derivations use a theorem that Woodin attributes to unpublished work |
| Remark 4.4, one claim of several: strong cardinals are consistent with a projective wellordering of the reals | The proofs use fine structural inner models, which are not available in Lean |
| Theorem 4.5, the part on `Θ`: `Θ` is regular in `L(Γ^∞_G, ℝ_G)` | No published proof was found |
| Lemma 4.13: Tower Sealing at one Woodin limit of Woodin cardinals gives `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` | Neither a proof nor a counterexample was found |
| Page 66: if Axiom `I₀^#` holds at `λ`, then Axiom `I₀` holds at `γ` for cofinally many `γ < λ` | The notes attribute it to unpublished results of Cramer, and no proof was found in print |

These claims are stated as propositions in [`Woodin2019/OpenClaims.lean`](Woodin2019/OpenClaims.lean). Only the result of Cramer is a hypothesis of other theorems.

Theorem 6.49, which is about suitable extender models, and some claims of the running text are not stated in Lean. The [report](docs/Woodin2019/REPORT.md), Section 9, lists them.

## What the audit found

| Finding | Report |
| --- | --- |
| Lemma 1.31: the condition for a class to be an inner model does not give the axiom of the power set | E3 |
| Lemma 1.33: the condition for a class function to be an elementary embedding is not sufficient | E4 |
| Remark 1.62(1): `HOD_Z` can fail to satisfy the axiom schema of separation | E6 |
| Theorem 4.11: the extender of the countable tower does not have length `δ` | E13 |
| Before Lemma 6.55: the formula that defines the space of an extender excludes the case that the notes use | E21 |
| Page 66: `Ω`-logic is not always the same in a generic extension. It is under a proper class of Woodin cardinals | E22 |
| Theorem 1.12: the proof gives one of the two inclusions | E2 |
| Theorems 1.63 and 1.65: the proofs use that the ultrafilter is countably complete, which the statements do not assume. The formalization assumes it | E7 |
| Theorem 3.8(2), the HOD Dichotomy Theorem: the case `κ = δ` is not treated. It is true, by another argument | E11 |
| Remark 4.4: the wellordering that is cited for the axiom of choice in `L(Γ^∞, ℝ)` is not shown to belong to this model, and a wellordering of `Γ^∞` is needed too. The remark is true, by a longer argument | E12 |
| The Ultimate-`L` Conjecture (Definition 5.2) and its version in Remark 6.47 are refuted by later work, under large cardinal hypotheses | E15, E20 |

The full list, with counterexamples and repairs, is in the [report](docs/Woodin2019/REPORT.md), Section 3. The proofs follow those of the notes where the notes have one, except for the departures in its Section 7. Each departure repairs a step or adapts it to the representation of classes in Lean.

## Trust

- `lake build` succeeds. The only `sorry`s are the proofs of the Challenge, by design, and there is no project `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration uses only Lean's standard axioms, and lists the claims of the notes that are not proved.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the proof in the notes cites, except for the differences recorded with their reasons in [`route_differences.tsv`](docs/Woodin2019/route_differences.tsv).
- Comparator accepts the Solution, with Lean's kernel and with NanoDa.
- AI agents wrote the statements and the proofs, and other AI agents compared them with the notes. No person has reviewed them.

Lean checks that the hypotheses imply the conclusions. It cannot prove that the large cardinals in the hypotheses exist or that they are consistent with ZFC.

## Building

The project uses the Lean release in [`lean-toolchain`](lean-toolchain), Mathlib, and these packages, at the commits that [`lake-manifest.json`](lake-manifest.json) pins:

| Package | Used for |
| --- | --- |
| [lean4-set-model](https://github.com/vltanh/lean4-set-model) | set theory in models of ZF and ZFC: definability, inner models, large cardinals, stationary sets, Kunen's inconsistency theorem, forcing, stationary towers, universally Baire sets, determinacy |
| [lean4-steel2009](https://github.com/vltanh/lean4-steel2009) | Steel, *The derived model theorem* (2009): the sets of reals of the derived model at a limit of Woodin and of strong cardinals, for Theorem 4.9(2), and a calculus of `Σ₁` formulas |
| [lean4-larson2012](https://github.com/vltanh/lean4-larson2012) | Larson, *Six lectures on the stationary tower* (2012): the generic ultrapower by the full tower at a Woodin cardinal, for Theorems 4.10 and 4.14 and for `T ⊨_Ω φ` on page 66 |

```sh
lake exe cache get
lake build
lake build SetModel DerivedModel Larson2012
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Woodin2019/paper_routes.tsv --accept docs/Woodin2019/route_differences.tsv
lake env lake comparator --config=palomar/Woodin2019/comparator.json
```

`lake build` compiles the modules of the packages that the project imports. The audit reads all of them, so it needs the second build. The route check reads the output of the audit.

| Directory | Contents |
| --- | --- |
| [`Woodin2019/Basic/`](Woodin2019/Basic) | general set theory in models of ZF and ZFC |
| [`Woodin2019/Section1/`](Woodin2019/Section1) to [`Woodin2019/Section6/`](Woodin2019/Section6) | the notes, by section |
| [`palomar/Woodin2019/`](palomar/Woodin2019) | the Challenge, the Solution and their configuration, for the [Palomar](https://palomar-registry.org) registry |
| [`docs/Woodin2019/`](docs/Woodin2019) | the report, the credits and the routes of the proofs |
| [`scripts/`](scripts) | the audit, the route check and the tools for the Challenge and the documents |

## Related work and credits

- [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) formalizes Poveda's preprint of 2026. It proves Tower Sealing at supercompact cardinals, the hypothesis of the conditional results of Section 4, and that the Ultimate-`L` Conjecture of Section 5 fails, if ZFC with an extendible cardinal is consistent.
- The [report](docs/Woodin2019/REPORT.md), Section 10, places the notes in the literature, with the later work on the questions that they ask and other formalizations.
- The formalization was made by Claude Code at the request of The-Anh Vu-Le, with the procedure of [formalize-math-paper](https://github.com/vltanh/formalize-math-paper). [CREDITS](docs/Woodin2019/CREDITS.md) has the details.

Released under the [Apache License 2.0](LICENSE).
