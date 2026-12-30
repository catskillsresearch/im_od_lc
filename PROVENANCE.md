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
  file for 14 fully proved headline results (deliberate `sorry` stubs only on
  the 14 compared theorems).
- `ImOdLcComparator/Solution.lean` imports the 11 `ImOdLc` modules that prove
  those 14 results.
- Every compared theorem uses only `propext`, `Quot.sound`, and
  `Classical.choice`, with no `sorry` and no custom axioms.
- Poveda's Ultimate-L corollaries (`ImOdLc.UltimateLResults`) and the
  conditional Berkeley Theorem 3.11 (`ImOdLc.Berkeley.Theorem311`) are stated
  over countable models in the vendored `SetModel` / `Woodin2019` /
  `UltimateL` libraries and are outside Comparator.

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
and `continuum_eq_aleph_one_of_VEqualsL` rely on MacIver's vendored proofs via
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

`lean4-larson2012` has 0 files in the transitive import closure of `ImOdLc` and
is not vendored. Upstream `palomar/` Challenge/Solution files are excluded. Each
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
