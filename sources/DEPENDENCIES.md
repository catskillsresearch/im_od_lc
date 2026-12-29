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
