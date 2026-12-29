# Proof dependencies for the target theorems

Dependency notes for the Lean formalization of the outline (Phases I–III). Citation keys are those of the
citing paper. "Local file" is the copy in `sources/`. Theorem numbers are given only where the citing paper
gives them, or where they were checked in the local copy (marked "checked").

## Phase I and II (outline references)

The Phase I and II theorems are already proved in the repo. Outline references not yet in `sources/`:

| Outline ref | Work | Status |
| --- | --- | --- |
| [3] | T. Jech, *Set Theory*, 3rd millennium ed. (2003), book | Not downloaded: copyrighted book, no free copy from author or publisher. |
| [4] | A. Kanamori, *The Higher Infinite*, 2nd ed. (2003), book | Not downloaded: copyrighted book. |
| [5] | K. Gödel, *The Consistency of the Axiom of Choice and of the Generalized Continuum-Hypothesis with the Axioms of Set Theory* (1940), book | Not downloaded: copyrighted book. |
| [6] | K. Kunen, *Set Theory: An Introduction to Independence Proofs* (1980), book | Not downloaded: copyrighted book. |
| [8] | J. Myhill, D. Scott, *Ordinal definable sets*, Proc. Symp. Pure Math. 13.1 (1971), 271–278 | Not obtained: closed access (Unpaywall), no free author copy found. Already formalized as `HOD_modelsZFC`. |
| [9] | D. Scott, *Measurable cardinals and constructible sets* (1961) | `scott1961_measurable_cardinals.pdf` |

The outline's arXiv IDs for [10] (2405.00448) and [12] (2612.16401) do not match the papers; the saved copies are
arXiv:2411.11568 (ABL) and arXiv:2612.36019 (Poveda), confirmed on arxiv.org.

Kunen's inconsistency theorem (used by ABL Theorem 2.10): K. Kunen, *Elementary embeddings and infinitary
combinatorics*, JSL 36 (1971), 407–413, is closed access. A free proof is in `zapletal1996_kunen_inconsistency.pdf`
(J. Zapletal, *A new proof of Kunen's inconsistency*, Proc. AMS 124 (1996)). Zapletal's proof uses a fact of
Shelah on scales cited without proof, so `kunen_inconsistency` in `ImOdLc/Kunen.lean` instead follows Kunen's
ω-Jónsson argument in the self-contained Galvin–Prikry subalgebra form.

## Vendored condensation lemma and GCH

David R. MacIver's general condensation lemma and GCH theorem are imported from
[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
at commit `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee` (Apache-2.0). The copy is the
import closure of `lean/TopologyByExample/Forcing/Constructible/GCH.lean`
(55 Lean files) under `vendor/topology-by-example/`. `ImOdLc/MacIverCondensation.lean`
proves `Lstage_eq_lStage` and exports `condensation_limit`. The case `λ = ω` is proved
in `ImOdLc/OmegaCondensation.lean`: every nonempty elementary substructure of `L_ω`
equals `L_ω`, and its collapse is `L_ω`. The combined theorem `condensation_of_limit`
covers every limit ordinal, without the hypothesis `ω < λ`. The existing
`condensation` theorem is unchanged. `ImOdLc/MacIverGCH.lean` exports
`gch_of_VEqualsL`: if every set is constructible, then `2 ^ κ = κ⁺` for every infinite
cardinal `κ`. MacIver's `gchIn_of_satisfies_axL` is applied to the universe of all sets,
which is a transitive model and, under `V = L`, satisfies `axL`. Pins and the absence of
in-tree edits are recorded in `vendor/SOURCES` and `vendor/FROZEN.txt`.

The vendored proof of `satisfiesAxLProp_lStage_limit` uses `ω < λ` to place `ω`,
`codedFormulas`, `formDepth` and `formOrder` in `lStage λ`. Those sets first appear at
stages `ω + 1`, `ω + 2` and `ω + 3`. The hypothesis is therefore a convenience for
describing the construction of `L` from inside the stage, and it is not needed at `ω`.

## Phase III.1: Aguilera–Bagaria–Lücke, Theorem 2.10 (exacting cardinal ⇒ V ≠ HOD)

Source: `aguilera_bagaria_lucke2024_exacting.pdf`. Proved in `ImOdLc/ExactingTheorem.lean` as
`exactingRegularInHODWith` and `exactingImpliesNotHOD`, with no `sorry` and no additional hypotheses.

| Where | Key | Cited result | Local file |
| --- | --- | --- | --- |
| Before Prop. 2.2; proof of Lemma 2.3; after Def. 2.4; proof of Thm. 2.10 | (none; "Kunen's inconsistency theorem") | No nontrivial elementary j : V → V; critical sequence of j : X → V_ζ with V_λ ⊆ X has supremum λ | Original (Kunen 1971) not free; alternative proof in `zapletal1996_kunen_inconsistency.pdf`. Formalized as `kunen_inconsistency` and `ExactEmb.critSup_eq` |
| Proof of Thm. 2.10 | (none) | Critical sequence, C^(n) (Σ_n-correct cardinals), HOD_{V_λ}, HOD_{x}: defined or standard in the paper; no external citation | — (formalized in `CriticalSequence.lean`, `PartialEmbeddings.lean`, `ParamOD.lean`; reflection of specific formulas replaces C^(n)) |
| Proof of Thm. 2.10 | (none) | Σ_2-definable canonical well-ordering of HOD_{x}: used without citation (standard; cf. Myhill–Scott) | Myhill–Scott 1971 not free; formalized as `hodWithOrder` in `ParamOD.lean`, building on `OrdinalNames.lean`/`HODModel.lean` |
| §2 opening | [30] | Kanamori, background | Book, not downloaded |
| Def. 2.1 | [8] | Definition of n-exact embeddings (Bagaria–Lücke, *Huge reflection*) | Not needed: definition is restated in the paper |
| §2.1 | [29] | Rank-Berkeley cardinals (Goldberg–Schlutzenberg), motivational | Not needed for Thm. 2.10 |

Internal prerequisites: Prop. 2.2, Lemma 2.3, Def. 2.4, Cor. 2.5. V ≠ HOD follows from Thm. 2.10 because
exacting λ has countable cofinality in V (after Def. 2.4) but is regular in HOD_{V_λ}, and V = HOD implies
HOD_{V_λ} = V.

Status: Lemma 2.3 (`lemma_two_three`), Def. 2.4 and the countable cofinality remark (`IsExacting`,
`IsExacting.cofinality`), Cor. 2.5 (`corollary_two_five`) and the restriction to an embedding V_λ → V_λ
(`ExactEmb.exists_rankEmb`) are formalized. For Prop. 2.2 only the claim that X omits some countable sequence
from λ is formalized (`ExactEmb.not_seqs_subset`); the claim λ⁺ ⊈ X, proved in the paper by splitting into
stationary sets, is not needed for Thm. 2.10 and is not formalized.

## Phase III.2: Poveda, failure of the Ultimate-L conjecture

Source: `poveda2026_ultimate_l_false.pdf`.

| Where | Key | Cited result | Local file |
| --- | --- | --- | --- |
| §2, towers P_<δ, Q_<δ | [Lar04] | Stationary tower background | Book (Larson, AMS ULS 32), not free; author lecture notes `larson2012_six_lectures_stationary_tower.pdf` cover part of the material |
| Proof of Lemma 2.8 (Capturing), Claim 2.8.1 | [Lar04, Theorem 2.5.17] | Club of "good" models for semiproperness/capturing | As above; Poveda spells out the proof |
| Before Lemma 2.17 | [DBV22] | Similar argument in Prop. 4.4, (c) ⇒ (d); credit only, not used | `sources/` not needed; arXiv:2212.13797 exists |
| Def. 3.1, Thm. 3.2 | [FMW92] | Universally Baire sets; characterization by complementing trees | Not obtained: closed access (Springer chapter) |
| (same characterization) | — | Restated as Lemma 2.3 of Woodin's 2019 notes | `woodin2019_ims_notes.pdf` |
| Proof of Thm. 3.4 (Tower Sealing), reverse inclusion | [Ste06, Corollary 4.6] | Stationary tower correctness for homogeneity systems | `steel2008_derived_model_theorem.pdf` (Steel's notes; Cor. 4.6 checked there) |
| Def. 3.6 | [Woo19] | Definition of V = Ultimate-L | `woodin2019_ims_notes.pdf` |
| Proof of Thm. 3.7 | [Woo19, Theorem 4.9] | Weak Sealing Theorem, item (2): Γ_∞^H = L(R, Γ_∞^H) ∩ P(R) in the collapse extension | `woodin2019_ims_notes.pdf` (checked) |
| Proof of Cor. 3.8 | (none; "Woodin shows") | V = Ultimate-L ⇒ L(R, Γ_∞) ∩ P(R) is not the set of uB sets | `woodin2019_ims_notes.pdf`, Remark 4.4 citing Theorem 2.7 (checked) |
| §3 introduction | [Ste06], [ST21], [ST24], [MS25b] | Background on sealing | Steel notes as above; `muller_sargsyan2025_chang_models.pdf` (arXiv:2304.07623) |
| §3 | [Gol22] | Ultrapower axiom, background | Book, not downloaded |

Also used without citation: agreement of reals and uB sets between the countable tower extension V[J] and a
collapse extension V[H] (proof of Thm. 3.7); Łoś's theorem for generic ultrapowers; Σ_2 reflection.

### Semantics for forcing over V

No nontrivial generic filter over the actual universe V exists as a `ZFSet`. Statements such as
"every generic extension satisfies φ" or "1 ⊩ φ" are therefore read through the internal weak forcing relation over
V (`ImOdLc/Forcing/`). This is Poveda's own unpacking of □_κ ("1 ⊩_P φ(ǎ)"), and Remark 2.2 stresses that his
argument reasons about the tower without forcing with it. Boolean values are regular predicates on conditions
(`Poset.Val`, `Poset.Reg`), "`1 ⊩` means that every condition forces, and `PovedaRefutation` (Corollary 3.8) stays a
statement about the actual V. Forcing only over countable transitive models would have moved the conclusion away from V.

`forcing_theorem` (`Forcing/Truth.lean`) is the generic-filter form, relative to a family D of names and a filter
meeting the decisions and witnesses that D requires. It is not derived from a concrete countable ground model.

Statements about the generic structure of self-generic models are treated the same way, as density and forcing
statements in `Str.poset`. `Tower.Measure` replaces supercompactness embeddings by Łoś-style measure arguments.

### Status of the Poveda formalization

Done:
- Forcing basics: posets, κ-directed closure, density, weak forcing calculus, names, check names, □_κ (`Box`),
  maximum principle, forcing theorem.
- Generalized stationarity, Fodor, Skolem terms, the towers P_<δ and Q_<δ with projections and meets, and fine
  normal measures on P_δ(X).
- Definition 2.4 and δ_X (`Str`, `dlt`, `EndExt`), Lemma 2.6 with Claims 2.6.1 and 2.6.2 (`Pair.projection`,
  `Pair.claim_2_6_1`, `Pair.std`), Lemma 2.7 (`Str.directedClosed`), Lemma 2.12 (`covering_open`,
  `covering_dense`, and `covering_gen` for both towers).
- `Poveda/Capturing.lean`: Lemma 2.8 (`Setup.capturing`) with Claims 2.8.1 and 2.8.2, Corollary 2.9
  (`Setup.selfGeneric`), for both towers.
- `Poveda/Genericity.lean`: Corollary 2.13 (`Cov.unbounded`); the content of the computation of δ̄ in Lemma 2.14
  (`Cov.lemma_2_14_full`, `Cov.lemma_2_14_countable`); Claims 2.15.2 and 2.15.3.
- `Tower/Generic.lean`: Boolean-valued Łoś theorem for generic ultrapowers `Ult(D, G)` (`ulos`).
- `Poveda/Representation.lean`: Claim 2.17.2, preservation of ∈_G and =_G by k_G (`kG_rel`) and surjectivity for
  the full tower (`Cov.kG_surj_full`).
- `Poveda/Algebra.lean`: a concrete algebra discharging every closure requirement of `Setup`, `Cov` and the
  lemmas above (`concrete`, `concrete_directed`, `concrete_surj`, `exists_concrete`).
- Infrastructure toward Claims 2.17.1–2.17.4. Claims 2.17.1, 2.17.3 and 2.17.4 are not proved.
  - `Poveda/Bounded.lean`, `Poveda/NameWorld.lean`: Δ0 and Π2 formulas, their evaluation over all names and over
    abstract worlds, and invariance under correspondences (`Link.ev`).
  - `Poveda/Mixed.lean`, `Poveda/Reps.lean`: a semantics mixing forcing names with representatives of ultrapower
    elements, and a target statement `ForcesU` for Theorem 2.1.
  - `Poveda/Bridge.lean`, `Poveda/Cells.lean`, `Poveda/Kit.lean`: transfer of forcing values along a filter
    described inside another poset, operations that put the deciding dense sets into submodels, and the proof
    that this supports transfer for any sound system of such sets (`Env.ksupp`).
  - `Poveda/TwoLevel.lean`, `Poveda/Pullback.lean`, `Poveda/Factor.lean`: the pair of posets of Lemma 2.6 with a
    parameter-free lower poset, preservation of the semantics along its projection, agreement of `G` in both
    posets, and the forward direction of Claim 2.17.2 there.
  - `Poveda/Atoms.lean`: the backward direction of Claim 2.17.2 (`Env.intro_atm`), given that the submodel
    contains the relevant condition and club function.

Deviations:
- The algebras of Notation 2.3 are given by countably many Skolem operations. Submodels are the sets closed under
  them (each is elementary in `(V_θ, ∈)`). The "definable function g(u) = t(x⃗, u)" is produced by explicit
  quoting operations stratified by nesting level (`Exp`), and tables are stored as subsets of a stage V_ρ.
- Conditions of Q_<δ consist of at most countable sets (`P_ω₁` convention).
- The measure argument of Lemma 2.12 is run below δ_X directly rather than on all of V_δ.
- Claim 2.8.1 is the same supercompactness argument, run pointwise over the measure instead of with a collapsed
  embedding k. Inner models are sets closed under table application and tupling rather than elementary
  submodels of V_{δ+1}. Lemma 2.8 holds for predense sets. For the full tower the witness N in goodness is not
  size-bounded, and a witness of size < δ is cut out below an ordinal above b.rank and δ_X.
- `G` and the representatives of Lemma 2.17 are handled in uncollapsed coordinates. Claim 2.15.1 and the clause
  of Lemma 2.14 about the collapsed X_* have no counterpart there. In place of δ̄ = δ, arbitrarily long (below δ)
  families of lower bounds are met by one condition; in place of δ̄ = ω₁, initial segments of 𝒳 ∩ δ are countable
  and fixed by one condition while 𝒳 ∩ δ is unbounded.
- In Claim 2.17.2 the relation set is read on the fixed support of the meet, and the enumeration of the covering
  set is canonical. The long sequence of ordinals needed for the order-type coding is built explicitly.

- `Pi2.Box` restates □_κ over an ad hoc Δ0 syntax and is not connected to `Forcing.Box`. In `ForcesU` the
  parameters live in a mixed semantics instead of being collapsed, and representatives take values in a fixed
  set. Agreement with the collapsed reading is not proved.

The earlier modules listed above use no stubs or hypotheses. The structures `Setup` and
`Cov` and the closure parameters of individual lemmas describe the chosen algebra and are discharged in
`Poveda/Algebra.lean`. The requirements of `Env.intro_atm` and `Env.ksupp` are inputs that a concrete
instantiation still has to supply.

### Theorem 2.1 and Section 3

Derived results:

| Poveda | Lean | Depends on |
| --- | --- | --- |
| Theorem 2.1 (both towers, and the □_δ clause) | `theorem_2_1`, `theorem_2_1_full` | stub `lemma_2_17` |
| Theorem 3.2 | `Stubs.theorem_3_2` | stub |
| Lemma 3.3, Claims 3.3.1, 3.3.2 | `lemma_3_3`, `lemma_3_3_tree`, `claim_3_3_1`, `disjoint_abs` | the tree form needs no stub |
| Theorem 3.4, forward inclusion (Remark 3.5) | `theorem_3_4_forward` | stubs |
| Theorem 3.4 | `theorem_3_4` | stubs, `SteelReverseInclusion` |
| Theorem 3.7 | `theorem_3_7` | stubs, both hypotheses |
| Corollary 3.8 | `corollary_3_8` | stubs, both hypotheses |
| Corollary 3.9 | not formalized | needs a proof calculus and V = Ultimate-L inside an inner model |

Stubs (`sorry`, in `ImOdLc/Stubs/`):

| Stub | Content | Source |
| --- | --- | --- |
| `lemma_2_17` | Lemma 2.17 and (Υ), with the surrounding arrangement of §2.1 | Poveda 2.17, left open deliberately |
| `theorem_3_2` | uB ⇔ complementing trees | [FMW92] Thm 3.2; Woodin 2019 Lemma 2.3 |
| `tower_reals` | M and V[J] have the same reals for Q_<δ | [Lar04]; Woodin 2019 Thm 4.11; Larson 2012 Exercises 3.9, 3.13 |
| `collapse_agreement` | V[J] and some V[H] share reals and Γ∞ | uncited; [Lar04] §3.1; cf. Woodin 2019 Lemma 4.13 |
| `weak_sealing` | Γ∞ = L(ℝ, Γ∞) ∩ P(ℝ) after Col(ω, <δ) | Woodin 2019 Thm 4.9(2), no proof given |
| `ultimateL_not_exhausts` | V = Ultimate-L ⇒ Γ∞ ≠ L(ℝ, Γ∞) ∩ P(ℝ) | Woodin 2019 Remark 4.4 and Thm 2.7, no proof given |

Explicit hypotheses (`Poveda/SealingDefs.lean`):

| Hypothesis | Content | Source |
| --- | --- | --- |
| `SteelReverseInclusion` | Γ∞^J ⊆ j(Γ∞) for both towers | Steel Cor. 4.6(2), proved there for Hom_<λ and Q_<δ only, combined with Γ∞ = Hom_<λ |
| `UltraAbsoluteness` | M computes L(j(ℝ), j(Γ)) as the ambient extension does | implicit background in the proof of 3.7 |

Design and deviations:
- Everything stays in the forcing semantics over V. A Π2 property is interpreted as an `Arena` of challenges and
  witnesses. `Form` admits syntactic Π2 formulas and the property "every member of Γ is uB".
- In Theorem 2.1, "M ⊨ □_κ φ(a)" is read pointwise on the domain of the representative, as in step (2) of §2.1.
- X̄[G] is read through the tower's forcing relation along the induced filter G. The stub supplies a poset of
  models of Definition 2.4; its directed closure is the proved Lemma 2.7. The first half of 2.17 is the equation
  b = f(z). (Υ) is a correspondence between stages in the directions used. The choice of λ and the correctness of
  λ̄ are bundled in, and stages are measured by ranks of names or sizes of posets and trees.
- A poset inside V[Q] is presented by a projection onto Q, so Q * Ṡ is its composite poset. Trees use small index
  types instead of ordinals.
- The property used in 3.4 has the single parameter Γ; reals are those of the ambient extension.
- L(R, Γ) is a constructible hierarchy over names, computed in an ambient extension, which builds in absoluteness
  of constructibility. The Weak Sealing stub is stated in that ambient form.
- Truth in M of a statement about j(a) is given by Łoś's theorem.

Review of the draft definitions in `ModernRefutations.lean`:
- `IsUniversallyBaire` is restricted to compact Hausdorff spaces, the form in which FMW92 is recalled by Müller–Sargsyan and Blue–Larson–Sargsyan. Poveda 3.1 and Woodin 2019 2.1 say all spaces.
- `VEqualsUltimateL`, `LWith`, `HODIn` match Poveda 3.6 and Woodin 2019 2.5.
- `IsSigmaTwo` accepts only prenex sentences. An equivalent broader characterization through V_α would be easier to use.
- `IsWoodin`/`IsRankStrongFor` is a rank-embedding variant of the extender form in Woodin 2017, proof of 3.28.
  Left in place and documented; equivalence unproved.
- Former `TowerSealing` is renamed `GammaInfinityExhausts` (conclusion of 3.7). Tower Sealing proper is `Poveda.TowerSealing`.
- `UltimateLConjecture` and `PovedaUltimateLConjectureFails` still take arbitrary parameters. Replacing them
  needs a proof calculus, V = Ultimate-L inside a class, and the δ-genericity property (Woodin 2019, after 5.2 and
  Definition 6.46).

## Phase III.3: Berkeley Inner Model Theory Group, Theorem 3.11 (HOD conjecture)

Source: `berkeley2026_canonical_model.pdf`.

| Where | Key | Cited result | Local file |
| --- | --- | --- | --- |
| Abstract, introduction | [1] | Blue–Larson–Sargsyan, *Nairian models*: motivation only; no theorem of [1] is invoked in a proof | `blue_larson_sargsyan2025_nairian_models.pdf` (arXiv:2501.18958, checked) |
| Thm. 2.16 and throughout §2 | [14] | Poveda, Lemmas 2.6 and 2.12 | `poveda2026_ultimate_l_false.pdf` |
| §2.2 | [8] | Larson, stationary tower book | Not free; notes `larson2012_six_lectures_stationary_tower.pdf` |
| Proof of Thm. 2.5 | [15], [23] | Solovay, Woodin: forcing invariance via collapse homogeneity | Not obtained (journal articles) |
| Proof of Thm. 2.10 | [16, Theorem 4.2] | Steel, Tree Production Lemma (proof) | `steel2008_derived_model_theorem.pdf` (checked) |
| Proof of Cor. 2.11 | [6, Theorem 4] | Ikegami–Trang: under "ω_1 supercompact", AD+ ⇔ AD_R | `ikegami_trang2021_supercompactness_omega1.pdf` (checked) |
| Lemma 2.19 | [8, Lemma 1.1.21, 2.5.4, Thm. 2.5.20] | Larson | Book, not free |
| After Lemma 2.21 | [9, p. 11] | Larson's question on invariance of j ↾ Ord | `larson2012_six_lectures_stationary_tower.pdf` (p. 11 question checked) |
| §2.4 | [8, Lemma 3.1.5, proof of Thm. 3.1.6] | Collapse/tower agreement | Book, not free |
| Before Def. 2.25 | [3, Proposition 3.3] | Eisworth–Roitman: totally proper ⇔ proper + countably distributive | `eisworth_roitman1999_ostaszewski.pdf` (checked) |
| Before Lemma 2.26 | [7, Theorem 31.7] | Jech, characterization of properness | Book, not downloaded |
| Lemma 2.26 | [8, Fact 2.7.3] | Larson | Book, not free |
| Claim in proof of Thm. 2.30 | [2, after Definition 5.2] | Cummings, quotient forcing | `cummings2010_iterated_forcing.pdf` (author's copy) |
| Proof of Thm. 2.29 | [11] | Lévy–Solovay: small forcing preserves supercompactness | Not obtained: closed access |
| Thm. 2.31 | [8, Lemma 3.1.5, proof of Thm. 3.1.6, Cor. 2.7.12] | Larson | Book, not free |
| Prop. 3.1 | [12] | Martin–Woodin, weakly homogeneous trees | Not obtained |
| Proof of Thm. 3.3 | [16, Lemma 4.5(3)] | Steel, commuting ultrapowers | `steel2008_derived_model_theorem.pdf` |
| Def. 3.4 | [5, Definitions 1 and 2], [21, Definition 7] | Approximation and cover properties | `hamkins2003_approximation_cover.pdf` (arXiv:math/0307229); `usuba2021_choiceless_lowenheim_skolem.pdf` (arXiv:1904.00895) |
| Thm. 3.6 | [20]; [26, Theorem 8.30] | Weak extender models have approximation and cover | `woodin2026_ad_plus_duality.pdf` (open access; checked). Usuba [20] is workshop slides, not obtained |
| Before Thm. 3.8 | [26, Theorems 8.23, 8.26, 8.40] | Woodin/Hamkins transference | `woodin2026_ad_plus_duality.pdf` |
| Thm. 3.8 | [26, Theorem 8.15]; [21, Lemma 8] | Hamkins uniqueness theorem | `woodin2026_ad_plus_duality.pdf`; `usuba2021_choiceless_lowenheim_skolem.pdf` |
| Proof of Thm. 3.9 | [26, cf. Theorem 8.17] | Definability theorem | `woodin2026_ad_plus_duality.pdf` |
| Prop. 3.13 | [24, Theorem 227] | Woodin, SEM I: (λ^+)^N regular in N | Not obtained: closed access (World Scientific) |
| Proof of Thm. 3.11 | [24, Definition 223, Remark 224(2), Theorem 226(3), proof of Theorem 226] | Woodin, SEM I: class iteration of collapse forcings giving ZFC | Not obtained: closed access. Related statement: ABL Theorem 6.6 (in `aguilera_bagaria_lucke2024_exacting.pdf`) |
| Proof of Thm. 3.11 | [25, Theorem 3.39] | Woodin, HOD Dichotomy Theorem | `woodin2017_in_search_of_ultimate_l.pdf`; exposition `woodin_davis_rodriguez2016_hod_dichotomy.pdf` (arXiv:1605.00613) |

### Status of the Berkeley formalization

Code is in `ImOdLc/Berkeley/`. The headline theorem is
`theorem_3_11 (H : ExternalHypotheses.{u}) (O : OpenObligations.{u}) (h : ClassOfExt.{u}) : ∃ M : ZFSet.{u}, IsCountermodel M`.

Derived results:

| Paper | Lean | Scope |
| --- | --- | --- |
| 2.3(2) | `theorem_2_3_2` | from 2.13(2) and 2.14 |
| 2.7 | `theorem_2_7` | from 2.3(2) and 2.6 |
| 2.8 (core) | `decided_on_C` | decidedness for subsets of P_ω₁(C_η) |
| 2.9 | `corollary_2_9` | immediate from 2.8 |
| (GH), before 2.13 | `gh_tri`, `gh_congr` | prewellordering and club invariance of Q_<δ-canonical functions |
| 2.13 | `TowerLink.rank_eq`, `fn_iff`, `set_iff` | the rank induction and the reductions |
| 2.14 | `cor_2_14_fn`, `cor_2_14_set` | both clauses |
| 2.20 | `MLam.lemma_2_20` | density of E, given 2.19 |
| 2.21 | `MLam.lemma_2_21` | by induction in the forcing relation, given 2.19 |
| 2.22 | `MLam.corollary_2_22` | given 2.19 and that values can be decided |
| 3.1 | `proposition_3_1` | from the Martin–Woodin stub |
| 3.2 | `proposition_3_2` | from 2.7, 2.8 and N ⊨ ZF |
| 3.6 (cover) | `cover_of_weakExt` | |
| 3.9 | `theorem_3_9` | from the restriction statement |
| 3.10 (extendibility) | `theorem_3_10` | |
| 3.11 | `measSucc_N`, `not_hodHyp`, `theorem_3_11` | |
| 3.13 | `proposition_3_13` | |

Proved background: `clubTower` (clubs versus the countable tower, recalled in 2.8) and `no_inj` (in ZF a
measurable μ does not inject into P(λ) for λ < μ, used in 3.11).

Stubs (`ImOdLc/Stubs/Berkeley.lean`):

| Stub | Content | Source |
| --- | --- | --- |
| `martin_woodin` | measures in σ match principal ultrafilters | [12] |
| `woodin_227` | (λ⁺)^N is regular in N | [24, Thm 227] |
| `woodin_226` | a ground model M with the established properties of N and an outer ZFC model W with HOD^W ⊆ M | [24, Def 223, Rem 224(2), Thm 226] |

External hypotheses (`ExternalHypotheses` in `Assumptions.lean`):
- `approx_of_weakExt`: approximation half of 3.6 ([26, Thm 8.30]).
- `uniqueness`: 3.8 in class form ([26, Thm 8.15]; cf. [21, Lemma 8]).
- `dichotomy`: HOD Dichotomy inside a transitive model ([25, Thm 3.39]).
- Standard facts used without citation: `ext_sc`, `ext_inacc`, `ext_restrict`, `cof_of_small`,
  `hod_inj`, `lim_card`.

Open obligations (`OpenObligations`):

| Field | Content |
| --- | --- |
| `zf` | N is an inner model of ZF |
| `thm215` | 2.15 (via 2.16, 2.19–2.23) |
| `link` | the Claim and the reflection step of 2.13 |
| `thm23_1` | 2.3(1) |
| `sealing` | 2.29 and 2.3(3)–(4) (via 2.18, 2.24, 2.26–2.28, 2.30–2.32) |
| `prop24` | 2.4 |
| `lem26` | 2.6 |
| `thm28` | rest of 2.8, including membership of the filters in N |
| `thm33` | 3.3 |
| `thm37` | 3.7, first sentence |
| `restricts` | transfer argument of 3.9 |
| `prop312` | 3.12 |
| `cut` | cutting W at an extendible above its first extendible in 3.11 |

Skipped: 2.5, 2.10 and 2.11, which are off the path to 3.11. Results 2.16, 2.18, 2.19, 2.23, 2.24, 2.26, 2.27,
2.28, 2.30, 2.31 and 2.32 have no separate statements. The external results they cite (Steel, Lévy–Solovay,
Larson, Cummings, Solovay, Ikegami–Trang) are therefore not stated separately either.

Design and deviations:
- Clubs are generated by finitary algebras with countable outputs. The Galvin–Hajnal rank is computed in
  `Ordinal.{u+1}`.
- Collapsed values in the generic ultrapower are defined by recursion over `tower .countable δ`. Supports in G_<κ are
  taken inside V_κ, so that overlapping supports are compared consistently in the tower.
- N is the explicit union ⋃_η L(C_η)[F_η]; its identification with the smallest closed inner model is not proved.
- Canonicity in V[P] is a Boolean-valued reading of Definition 2.1 with ordinal supports, using the supercompacts
  of V above |P|. Agreement of N in 2.3(3)–(4) is read as agreement of all C_η.
- 2.6 is stated only for sets of ordinals and for the point j[C_η] tested against subsets of P_ω₁(C_η).
- 2.20–2.22 are proved for an arbitrary presentation `MLam` satisfying 2.19. No stub asserts 2.19 for all such
  presentations, since that would be too strong.
- 3.2 is stated as the well-ordering property of the displayed order, without its definability.
- 3.8 is in class form rather than for inner models of V_γ.
- An actual generic for a collapse iteration over the whole of N need not exist, even in a higher universe. The
  properties of N needed in 3.11 are proved first (`measSucc_N`), and the stub `woodin_226` then supplies a
  transitive ground model M with those properties and an outer model W of M.
- The cut in 3.11 is taken at a later extendible of W rather than at an arbitrary supercompact.
- Ordinal definability inside a model only uses stages below the model's height, and the witness in ω-strong
  measurability is an infinite cardinal.
- The countermodel is transitive and satisfies first-order ZFC (`ModelsZFCClass`). Extendibility and the HOD
  Hypothesis are interpreted inside it. `hodConjecture_fails` is the semantic form; provability is not formalized.
- The earlier draft definitions in `ModernRefutations.lean` were removed. `IsWeakExtenderModel` remains there only
  for the draft Ultimate-L conjecture.
