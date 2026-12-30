# Vendored dependencies

Every third-party Lean file imported by `ImOdLc` (outside Mathlib and its standard
dependencies) is vendored unmodified under `vendor/`. Unused upstream modules and
repositories (including `lean4-larson2012`, which has 0 files in the transitive import
closure of `ImOdLc`) are omitted.

## MacIver condensation and GCH

- `topology-by-example/` — unchanged copy of the exact transitive import closure of
  `ImOdLc` in [DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
  at commit `ae2e1e1ad6010985425bfa34ced8ac8bbd27e6ee` (55 Lean files, 17,648 lines).
  Compiled as root `lean_lib TopologyByExample` (`srcDir = "vendor/topology-by-example"`).
  Bridges live in `ImOdLc/MacIverCondensation.lean` and `ImOdLc/MacIverGCH.lean`.

## The-Anh Vu-Le's Ultimate-L and supporting libraries

Following [catskillsresearch/lyasoff2016](https://github.com/catskillsresearch/lyasoff2016)
(`vendor/brownian-motion`), the four used Vu-Le libraries are vendored as contained Lake
path dependencies (`[[require]] ... path = "vendor/<repo>"`), keeping only the exact
transitive import closure of `ImOdLc` (800 unmodified Lean files, 271,458 lines total)
plus each package's slim `lakefile.toml`, `lean-toolchain`, and upstream LICENSE/README/CREDITS files:

- `lean4-set-model/` (`SetModel`, 302 files, 121,752 lines)
- `lean4-steel2009/` (`DerivedModel`, 245 files, 79,486 lines)
- `lean4-woodin2019/` (`Woodin2019`, 233 files, 66,218 lines)
- `lean4-ultimate-l/` (`UltimateL`, 20 files, 4,002 lines)

The mathematics of the Ultimate-L corollaries is Poveda's. The Lean proofs in these four
directories are Vu-Le's work, not this repository's. Upstream `palomar/` Challenge/Solution
files are excluded.

Pins and upstream SHAs are recorded in `SOURCES`; copy dates and file counts in `FROZEN.txt`.

## Unified Palomar Challenge

The single Palomar Challenge compares one master conjunction,
`ImOdLc.im_od_lc_main_results`, whose 18 conjuncts include the conditional Berkeley
Theorem 3.11 and the failure of the HOD conjecture (conjuncts 15-16) and Poveda's
Corollaries 3.8 and 3.9 (conjuncts 17-18). All five vendored libraries above take part
in the Solution proof, and none of their Lean files is edited.

To keep `ImOdLcComparator/Challenge.lean` dependent on Mathlib only, 104 definitions
from `lean4-set-model/` and 16 from `lean4-woodin2019/` are copied into it verbatim,
with comments and docstrings removed. Those definitions are The-Anh Vu-Le's work.
See [`../PROVENANCE.md`](../PROVENANCE.md), [`../NOTICE`](../NOTICE), [`SOURCES`](SOURCES)
and [`FROZEN.txt`](FROZEN.txt).
