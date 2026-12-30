# Provenance

This repository is a standalone Lean 4 / Mathlib formalization and survey of
inner models, ordinal definability, and large cardinals. Original Lean modules
and documentation were written by Lars Warren Ericson with Grok Bot and Grok
Build cloud agents under his direction and review. None of the cited paper
authors participated in, reviewed, or endorsed this formalization.

## Palomar packaging

This repository uses the Challenge / Solution / `comparator.json` /
`formalization.yaml` layout of `catskillsresearch/lyasoff2016`
(PALOMAR-2026-11-19-000018):

- `ImOdLcComparator/Challenge.lean` is a self-contained Mathlib-only statement
  file (767 lines, 39,511 bytes, `definition_names: []`). It states one master
  conjunction, `ImOdLc.im_od_lc_main_results.{u, v}`, whose 18 conjuncts are the
  14 headline results over Mathlib's `ZFSet`, the conditional Berkeley Theorem
  3.11 and the failure of the HOD conjecture, and Poveda's Corollaries 3.8 and
  3.9. Each conjunct keeps its own quantifiers and hypotheses, so no statement is
  weakened. The only deliberate `sorry` is the body of the master theorem.
  Comments, docstrings and blank lines are omitted to keep the file compact.
- `ImOdLcComparator/Solution.lean` imports the 13 `ImOdLc` modules that prove
  those 18 conjuncts (the 11 `ZFSet` modules plus `ImOdLc.Berkeley.Theorem311`
  and `ImOdLc.UltimateLResults`) and proves `ImOdLc.im_od_lc_main_results`.
- Every compared theorem uses only `propext`, `Quot.sound`, and
  `Classical.choice`, with no `sorry` and no custom axioms.
- Poveda's Ultimate-L corollaries (`ImOdLc.UltimateLResults`) and the
  conditional Berkeley Theorem 3.11 (`ImOdLc.Berkeley.Theorem311`) are stated
  over countable models in the vendored `SetModel` / `Woodin2019` /
  `UltimateL` libraries. They are conjuncts 15-18 of the master theorem.

## Vendored condensation and GCH development

David R. MacIver's general condensation lemma and GCH theorem are vendored from
[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
at commit `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee`. The Lean code is
Apache-2.0 (see `vendor/topology-by-example/LICENSING.md`).

The copy is the exact transitive import closure of `ImOdLc` in that repo:
55 unmodified Lean files, 17,648 lines, stored under
`vendor/topology-by-example/` with original module paths and compiled as root
`lean_lib TopologyByExample`. Upstream copyright headers and notes that files
were written by Gemini or Claude under MacIver's direction are kept.

The compared theorems `condensation_of_limit` (for `ω < λ`), `gch_of_VEqualsL`,
and `continuum_eq_aleph_one_of_VEqualsL` (conjuncts 6, 8 and 9 of the master
theorem) rely on MacIver's vendored proofs via
the original bridge modules `ImOdLc/MacIverCondensation.lean` (together with
original `ImOdLc/OmegaCondensation.lean` for `λ = ω`) and
`ImOdLc/MacIverGCH.lean`.

## Vendored Ultimate-L and SetModel libraries

Following `catskillsresearch/lyasoff2016` (`vendor/brownian-motion`), the four
used libraries from The-Anh Vu-Le's formalization of Alejandro Poveda's
*The failure of the Ultimate-L conjecture* are vendored as contained Lake path
dependencies under `vendor/`, copying only the exact transitive import closure
of `ImOdLc` (800 unmodified Lean files, 271,458 lines total):

- `vendor/lean4-set-model` (`SetModel`): commit `4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30`, 302 files, 121,752 lines
- `vendor/lean4-steel2009` (`DerivedModel`): commit `ccfb972cc40da8130a08e8a6a4b03bd5ccec3346`, 245 files, 79,486 lines
- `vendor/lean4-woodin2019` (`Woodin2019`): commit `baa334b3f5783eadd9afcbadf64618d513ec0785`, 233 files, 66,218 lines
- `vendor/lean4-ultimate-l` (`UltimateL`): commit `5140b5652aa268713be5d0e2404a833078ec1046`, 20 files, 4,002 lines

Upstream modules outside this import closure and upstream `palomar/` Challenge/Solution files are excluded. Each
vendored package keeps its own slim `lakefile.toml` with its original
`[leanOptions]`, plus its upstream LICENSE, README, and CREDITS files.

The mathematics of Corollaries 3.8 and 3.9 is Poveda's. The Lean proofs in those
four directories are Vu-Le's work, not this repository's. Upstream documents
departures from the paper and states that no person has reviewed the definitions.

## Original to this repository

All other modules in `ImOdLc/` (including the cumulative hierarchy, large
cardinals, `L_{κ,κ}` compactness, `L` models ZF/ZFC, `OmegaCondensation`,
`MacIverCondensation` bridge, `MacIverGCH` bridge, `OD`/`HOD` and Myhill–Scott,
Mostowski collapse, ultrapowers, Scott's 1961 theorem, Kunen's inconsistency,
Aguilera–Bagaria–Lücke's exacting-cardinal theorem, and the conditional Berkeley
Theorem 3.11 derivation) are original to this repository.

## Extensive provenance of the five vendored repositories

The sections above are kept as recorded. This section adds, for each vendored
repository, its author, license, credit files, copy date, import map, role in the
unified Challenge, mathematical sources, upstream Palomar registration, and
upstream notes on AI use. Copy dates and credit files are also in
`vendor/FROZEN.txt`.

### 1. `vendor/topology-by-example` (`TopologyByExample`)
- **Author and upstream contributors:** David R. MacIver. Upstream copyright
  headers and notes that files were written by Gemini or Claude under MacIver's
  direction are kept.
- **Upstream repository and commit:**
  [DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
  at `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee`, copied 2026-12-29.
- **License:** Apache-2.0 for the Lean code (see
  `vendor/topology-by-example/LICENSE`, `LICENSING.md` and
  `LICENSES/Apache-2.0.txt`).
- **Files copied:** 55 unmodified Lean files, 17,648 lines, a sparse copy of
  `lean/TopologyByExample/Forcing` plus the license files; compiled as root
  `lean_lib TopologyByExample`.
- **Imported by:** `ImOdLc/MacIverCondensation.lean` and
  `ImOdLc/MacIverGCH.lean`.
- **Compared conjuncts and proof ownership:** conjunct 6
  (`condensation_of_limit` for `ω < λ`; `λ = ω` is proved originally in
  `ImOdLc/OmegaCondensation.lean`), conjunct 8 (`gch_of_VEqualsL`) and
  conjunct 9 (`continuum_eq_aleph_one_of_VEqualsL`). The condensation and GCH
  proofs are MacIver's; the bridges are ours.
- **Mathematical source:** Gödel (1940), Jech (2003).
- **Upstream Palomar registration:** none found (queried 2026-12-30).

### 2. `vendor/lean4-set-model` (`SetModel`)
- **Author:** The-Anh Vu-Le. Copied 2026-12-30. Credit files: LICENSE,
  README.md, REFERENCES.md.
- **Upstream repository and commit:**
  [vltanh/lean4-set-model](https://github.com/vltanh/lean4-set-model)
  at `4bc5e18c9cf44e5aa6e29ccebf4f2b4224d47f30`. License: Apache-2.0.
- **Files copied:** 302 unmodified Lean files, 121,752 lines.
- **Imported by:** `ImOdLc/Berkeley/Notions.lean` and
  `ImOdLc/Berkeley/Lemmas.lean` directly, and transitively by the other three
  Vu-Le packages; `ImOdLc/UltimateLResults.lean` reaches it through
  `UltimateL`.
- **Compared conjuncts:** 15-18. 104 `def`/`inductive` declarations are
  copied verbatim, with comments and docstrings removed, into
  `ImOdLcComparator/Challenge.lean`. Conjuncts 15-16 are our conditional
  proofs; conjuncts 17-18 are Vu-Le's upstream proofs.
- **Mathematical sources:** first-order models of ZF and ZFC, forcing,
  stationary towers, universally Baire sets and determinacy.
- **Upstream Palomar registration:** none found (queried 2026-12-30).
- **Upstream AI-use notes:** upstream README states that AI agents wrote the
  definitions and proofs and that no person has reviewed them.

### 3. `vendor/lean4-steel2009` (`DerivedModel`)
- **Author:** The-Anh Vu-Le. Copied 2026-12-30. Credit files: LICENSE,
  README.md, docs/DerivedModel/CREDITS.md.
- **Upstream repository and commit:**
  [vltanh/lean4-steel2009](https://github.com/vltanh/lean4-steel2009)
  at `ccfb972cc40da8130a08e8a6a4b03bd5ccec3346`. License: Apache-2.0.
- **Files copied:** 245 unmodified Lean files, 79,486 lines.
- **Imported by:** transitively, through `vendor/lean4-woodin2019` and
  `vendor/lean4-ultimate-l`.
- **Compared conjuncts:** 15-18, as transitive support. The proofs in
  `DerivedModel` are Vu-Le's.
- **Mathematical source:** J. R. Steel, *The derived model theorem* (Logic
  Colloquium '06, Lecture Notes in Logic 32, 2009).
- **Upstream Palomar registration:** none found (queried 2026-12-30).

### 4. `vendor/lean4-woodin2019` (`Woodin2019`)
- **Author:** The-Anh Vu-Le. Copied 2026-12-30. Credit files: LICENSE,
  README.md, docs/Woodin2019/CREDITS.md.
- **Upstream repository and commit:**
  [vltanh/lean4-woodin2019](https://github.com/vltanh/lean4-woodin2019)
  at `baa334b3f5783eadd9afcbadf64618d513ec0785`. License: Apache-2.0.
- **Files copied:** 233 unmodified Lean files, 66,218 lines.
- **Imported by:** `ImOdLc/Berkeley/Notions.lean`, `Lemmas.lean`,
  `Theorem313.lean`, `TBD.lean` and `Theorem311.lean`, and transitively by
  `vendor/lean4-ultimate-l`.
- **Compared conjuncts:** 15-18. 16 `def`/`inductive` declarations are
  copied verbatim, with comments and docstrings removed, into
  `ImOdLcComparator/Challenge.lean`, including `HODHypothesis`,
  `HODConjecture`, `IsUltimateL` and `UltimateLConjecture`. Conjuncts 15-16
  are our conditional proofs, which use Vu-Le's HOD dichotomy; conjuncts 17-18
  are Vu-Le's proofs.
- **Mathematical source:** W. H. Woodin, *Notes for the IMS Summer School in
  Mathematical Logic-2019*.
- **Upstream Palomar registration:** none found (queried 2026-12-30).

### 5. `vendor/lean4-ultimate-l` (`UltimateL`)
- **Author:** The-Anh Vu-Le. Copied 2026-12-30. Credit files: LICENSE,
  README.md, docs/UltimateL/CREDITS.md, docs/UltimateL/REPORT.md,
  UltimateL/External/*/README.md.
- **Upstream repository and commit:**
  [vltanh/lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l)
  at `5140b5652aa268713be5d0e2404a833078ec1046`. License: Apache-2.0.
- **Files copied:** 20 unmodified Lean files, 4,002 lines.
- **Imported by:** `ImOdLc/UltimateLResults.lean`
  (`UltimateL.Section3.Conjecture`).
- **Compared conjuncts:** 17 (`ImOdLc.corollary_3_8`, from
  `UltimateL.corollary3_8`) and 18 (`ImOdLc.corollary_3_9`, from
  `UltimateL.corollary3_9`). The mathematics is Alejandro Poveda's; the Lean
  proofs are Vu-Le's.
- **Mathematical source:** Alejandro Poveda, *The failure of the Ultimate-L
  conjecture*, arXiv:2612.36019v1 (21 December 2026).
- **Upstream Palomar registration:** `PALOMAR-2026-12-24-000248` v1. That
  registered version assumed Woodin 2019 Remark 4.4 as a named hypothesis; the
  vendored commit proves Corollaries 3.8 and 3.9 without that hypothesis.
- **Upstream AI-use notes:** upstream README documents departures from Poveda's
  preprint and states that no person has reviewed the definitions.

## Definitions copied into the Challenge

To keep `ImOdLcComparator/Challenge.lean` dependent on Mathlib only, without
hiding definitions through `definition_names` or surrogates, 120
`def`/`inductive` declarations are copied into it verbatim, with comments and
docstrings removed: 104 from `vendor/lean4-set-model` and 16 from
`vendor/lean4-woodin2019`. They are The-Anh Vu-Le's work. The remaining
Challenge definitions are the original `ZFSet` definitions and 14 original
`ImOdLc.Berkeley` declarations.

## Conditionality of conjuncts 15, 16 and 18

Conjuncts 15 and 16 (`ImOdLc.Berkeley.theorem_3_11` and
`ImOdLc.Berkeley.hodConjecture_fails`) assume the six fields of
`ImOdLc.Berkeley.TBD N`: `inner`, `thm_3_7`, `thm_3_10`, `prop_3_12`,
`woodin_227` and `woodin_226`. The class `N : V → Prop` is an abstract
parameter, because the construction of `L(C_η)[F_η]` is not formalized.
Conjunct 18 (`ImOdLc.corollary_3_9`) assumes that a countable model of ZFC with
an extendible cardinal exists.
