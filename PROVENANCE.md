# Provenance

This repository is a standalone Lean 4 / Mathlib formalization and survey of
inner models, ordinal definability, and large cardinals. Original Lean modules
and documentation were written by Lars Warren Ericson with Grok Bot and Grok
Build cloud agents under his direction and review. None of the cited paper
authors participated in, reviewed, or endorsed this formalization.

## Unified Palomar Packaging

This repository uses the single Challenge / Solution / `comparator.json` /
`formalization.yaml` layout of `catskillsresearch/lyasoff2016`
(PALOMAR-2026-11-19-000018):

- `ImOdLcComparator/Challenge.lean` (767 lines, 39,511 bytes / 38.59 KiB) is a
  self-contained Mathlib-only statement file with `definition_names: []`. All
  18 headline theorems are bundled into one master conjunction
  `ImOdLc.im_od_lc_main_results.{u, v}`, with each conjunct scoping its own
  quantifiers and hypotheses verbatim so no statement is weakened.
- `ImOdLcComparator/Solution.lean` imports the 13 `ImOdLc` modules that prove
  all 18 conjuncts (11 `ZFSet` modules plus `ImOdLc.Berkeley.Theorem311` and
  `ImOdLc.UltimateLResults`) and proves `ImOdLc.im_od_lc_main_results`.
- Every compared conjunct uses only `propext`, `Classical.choice`, and
  `Quot.sound`, with zero `sorry` and zero custom axioms, verified by Lean's
  default kernel, `con-ron`, and `nanoda`.
- **Attribution of definitions copied into `Challenge.lean`:** To keep
  `Challenge.lean` Mathlib-only without hiding any definitions, 120
  `def`/`inductive` declarations are copied verbatim (with comments,
  docstrings, and blank lines stripped) from The-Anh Vu-Le's vendored
  libraries: 104 from `vendor/lean4-set-model`
  (`4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30`) and 16 from
  `vendor/lean4-woodin2019` (`baa334b3f5783eadd9afcbadf64618d513ec0785`),
  alongside 14 original `ImOdLc.Berkeley` declarations and the original `ZFSet`
  declarations.
- **Conditionality and hypotheses:** Conjuncts 15–16
  (`ImOdLc.Berkeley.theorem_3_11` and `ImOdLc.Berkeley.hodConjecture_fails`)
  are explicitly conditional on the six fields of `ImOdLc.Berkeley.TBD N`
  (`inner`, `thm_3_7`, `thm_3_10`, `prop_3_12`, `woodin_227`, `woodin_226`)
  with an abstract class parameter `N : V → Prop` in place of constructing
  `L(C_η)[F_η]`. Conjunct 18 (`ImOdLc.corollary_3_9`) carries the explicit
  countable-model consistency hypothesis that a countable model of ZFC with an
  extendible cardinal exists.

## Extensive Provenance of All Five Vendored Repositories

All third-party Lean code used by `ImOdLc` is vendored unmodified inside
`vendor/` as the exact transitive import closure of `ImOdLc` (855 Lean files,
289,106 lines total). No vendored source file is edited. Upstream licenses,
READMEs, and credit/licensing files are preserved verbatim.

### 1. `vendor/topology-by-example` (`TopologyByExample`)
- **Author & upstream contributors:** David R. MacIver. Upstream file headers
  retain copyright notices and notes that files were written by Gemini or
  Claude under MacIver's direction.
- **Upstream repository & exact commit:**
  [DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
  at `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee`.
- **License:** Apache-2.0 for Lean code (see `vendor/topology-by-example/LICENSE`
  and `vendor/topology-by-example/LICENSING.md`; CC-BY-4.0 applies to upstream
  prose, not vendored Lean code).
- **Files copied & modification status:** 55 unmodified Lean files, 17,648
  lines (exact transitive import closure of `ImOdLc`), compiled as root
  `lean_lib TopologyByExample`.
- **Imported by:** `ImOdLc/MacIverCondensation.lean`
  (`TopologyByExample.Forcing.Constructible.Condensation`) and
  `ImOdLc/MacIverGCH.lean` (`TopologyByExample.Forcing.Constructible.GCH`).
- **Compared conjuncts & proof ownership:** Conjunct 6
  (`ImOdLc.condensation_of_limit` for `ω < λ`; `λ = ω` is proved originally in
  `ImOdLc/OmegaCondensation.lean`), conjunct 8 (`ImOdLc.gch_of_VEqualsL`), and
  conjunct 9 (`ImOdLc.continuum_eq_aleph_one_of_VEqualsL`). The underlying
  condensation and GCH proofs are MacIver's; the bridge theorems to `ImOdLc`'s
  `ZFSet` vocabulary are ours.
- **Mathematical source:** Gödel (1940), Jech (2003).
- **Upstream Palomar registration:** None found in the Palomar registry
  (queried 2026-12-30).
- **Upstream AI-use notes:** Upstream headers state files were written by
  Gemini or Claude under David R. MacIver's direction.

### 2. `vendor/lean4-set-model` (`SetModel`)
- **Author & upstream contributors:** The-Anh Vu-Le.
- **Upstream repository & exact commit:**
  [vltanh/lean4-set-model](https://github.com/vltanh/lean4-set-model)
  at `4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30`.
- **License:** Apache-2.0 (`vendor/lean4-set-model/LICENSE`).
- **Files copied & modification status:** 302 unmodified Lean files, 121,752
  lines (exact transitive import closure of `ImOdLc`), vendored as a
  contained Lake path dependency with its original `[leanOptions]`.
- **Imported by:** Directly by `ImOdLc/Berkeley/Notions.lean` and
  `ImOdLc/Berkeley/Lemmas.lean`; transitively by `vendor/lean4-steel2009`,
  `vendor/lean4-woodin2019`, and `vendor/lean4-ultimate-l`.
- **Compared conjuncts & proof ownership:** Conjuncts 15–18. Supplies 104
  definitions copied verbatim into `ImOdLcComparator/Challenge.lean` and the
  foundational `SetModel` theorems. Conjuncts 15–16 are our conditional
  proofs; conjuncts 17–18 are Vu-Le's upstream proofs.
- **Mathematical sources:** First-order ZFC model theory, forcing, stationary
  towers, universally Baire sets, and determinacy.
- **Upstream Palomar registration:** None found in the Palomar registry
  (queried 2026-12-30).
- **Upstream AI-use notes:** Upstream `README.md` states that AI agents wrote
  the definitions and proofs and that no person has reviewed them.

### 3. `vendor/lean4-steel2009` (`DerivedModel`)
- **Author & upstream contributors:** The-Anh Vu-Le.
- **Upstream repository & exact commit:**
  [vltanh/lean4-steel2009](https://github.com/vltanh/lean4-steel2009)
  at `ccfb972cc40da8130a08e8a6a4b03bd5ccec3346`.
- **License:** Apache-2.0 (`vendor/lean4-steel2009/LICENSE`).
- **Files copied & modification status:** 245 unmodified Lean files, 79,486
  lines (exact transitive import closure of `ImOdLc`), vendored as a
  contained Lake path dependency with its original `[leanOptions]`.
- **Imported by:** Transitively by `vendor/lean4-woodin2019` and
  `vendor/lean4-ultimate-l` (not imported directly by `ImOdLc/`).
- **Compared conjuncts & proof ownership:** Transitive support for conjuncts
  15–18 (Woodin 2019 and Poveda Ultimate-L proofs). All proofs in
  `DerivedModel` are Vu-Le's work.
- **Mathematical source:** J. R. Steel, *The derived model theorem* (Logic
  Colloquium '06, Lecture Notes in Logic 32, 2009, pp. 280–327).
- **Upstream Palomar registration:** None found in the Palomar registry
  (queried 2026-12-30).
- **Upstream AI-use notes:** Upstream formalization by Vu-Le with AI agents;
  upstream `README.md` documents statement refinements and unreviewed
  definitions.

### 4. `vendor/lean4-woodin2019` (`Woodin2019`)
- **Author & upstream contributors:** The-Anh Vu-Le.
- **Upstream repository & exact commit:**
  [vltanh/lean4-woodin2019](https://github.com/vltanh/lean4-woodin2019)
  at `baa334b3f5783eadd9afcbadf64618d513ec0785`.
- **License:** Apache-2.0 (`vendor/lean4-woodin2019/LICENSE`).
- **Files copied & modification status:** 233 unmodified Lean files, 66,218
  lines (exact transitive import closure of `ImOdLc`), vendored as a
  contained Lake path dependency with its original `[leanOptions]`.
- **Imported by:** Directly by `ImOdLc/Berkeley/Notions.lean`,
  `ImOdLc/Berkeley/Lemmas.lean`, `ImOdLc/Berkeley/Theorem313.lean`,
  `ImOdLc/Berkeley/TBD.lean`, and `ImOdLc/Berkeley/Theorem311.lean`;
  transitively by `vendor/lean4-ultimate-l`.
- **Compared conjuncts & proof ownership:** Conjuncts 15–18. Supplies 16
  definitions copied verbatim into `ImOdLcComparator/Challenge.lean`
  (including `HODHypothesis`, `HODConjecture`, `IsUltimateL`,
  `UltimateLConjecture`) plus the HOD Dichotomy and weak extender theorems
  used in conjuncts 15–16 (our conditional proofs calling Vu-Le's theorems)
  and conjuncts 17–18 (Vu-Le's proofs).
- **Mathematical source:** W. H. Woodin, *Notes for the IMS Summer School in
  Mathematical Logic-2019* (19 July 2019).
- **Upstream Palomar registration:** None found in the Palomar registry
  (queried 2026-12-30).
- **Upstream AI-use notes:** Upstream formalization by Vu-Le with AI agents;
  upstream `README.md` documents statement refinements and unreviewed
  definitions.

### 5. `vendor/lean4-ultimate-l` (`UltimateL`)
- **Author & upstream contributors:** The-Anh Vu-Le.
- **Upstream repository & exact commit:**
  [vltanh/lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l)
  at `5140b5652aa268713be5d0e2404a833078ec1046`.
- **License:** Apache-2.0 (`vendor/lean4-ultimate-l/LICENSE`).
- **Files copied & modification status:** 20 unmodified Lean files, 4,002
  lines (exact transitive import closure of `ImOdLc`), vendored as a
  contained Lake path dependency with its original `[leanOptions]`.
- **Imported by:** Directly by `ImOdLc/UltimateLResults.lean`
  (`UltimateL.Section3.Conjecture`).
- **Compared conjuncts & proof ownership:** Directly supplies the proofs of
  conjunct 17 (`ImOdLc.corollary_3_8` = `UltimateL.corollary3_8`) and
  conjunct 18 (`ImOdLc.corollary_3_9` = `UltimateL.corollary3_9`). The
  mathematics is Alejandro Poveda's; the Lean proofs are Vu-Le's work, not
  this repository's.
- **Mathematical source:** Alejandro Poveda, *The failure of the Ultimate-L
  conjecture*, arXiv:2612.36019v1 (21 December 2026).
- **Upstream Palomar registration:** Registered as `PALOMAR-2026-12-24-000248`
  v1. That earlier registered version assumed Woodin 2019 Remark 4.4 as a
  named hypothesis; our vendored commit
  `5140b5652aa268713be5d0e2404a833078ec1046` proves Corollaries 3.8 and 3.9
  without that hypothesis using only Lean's standard axioms.
- **Upstream AI-use notes:** Upstream `README.md` documents departures from
  Poveda's preprint and states that no person has reviewed the definitions.

## Original to This Repository

All modules in `ImOdLc/` outside the two re-exports in
`ImOdLc/UltimateLResults.lean` (including the cumulative hierarchy, large
cardinals, `L_{κ,κ}` compactness, `L` models ZF/ZFC, `OmegaCondensation`,
the `MacIverCondensation` and `MacIverGCH` bridges, `OD`/`HOD` and
Myhill–Scott, Mostowski collapse, Scott 1961, Kunen's inconsistency,
Aguilera–Bagaria–Lücke exacting cardinals, and the conditional Berkeley
Theorem 3.11 derivation in `ImOdLc/Berkeley/`) are original to
`catskillsresearch/im_od_lc`.

## Reference Papers and Listing Style

- `sources/` contains 19 downloaded third-party reference PDFs kept for
  offline reference, each attributed with its original author(s) and URL in
  `README.md`.
- `scripts/lstlean.tex` is by Jeremy Avigad, Assia Mahboubi, and Olivier
  Verdier under Apache-2.0 (see `LICENSE-lstlean.txt`).
