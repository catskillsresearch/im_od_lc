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

## References

Downloaded reference papers are kept in [`sources/`](sources/).

- L. C. Paulson, *The relative consistency of the axiom of choice — mechanized using Isabelle/ZF* (2003). [`sources/paulson2003_ac_isabelle_zf.pdf`](sources/paulson2003_ac_isabelle_zf.pdf), from [arXiv:2104.12674](https://arxiv.org/abs/2104.12674).
- J. P. Aguilera, J. Bagaria, P. Lücke, *Large cardinals, structural reflection, and the HOD Conjecture* (2024). [`sources/aguilera_bagaria_lucke2024_exacting.pdf`](sources/aguilera_bagaria_lucke2024_exacting.pdf), from [arXiv:2411.11568](https://arxiv.org/abs/2411.11568).
- A. Poveda, *The failure of the Ultimate-L conjecture* (2026). [`sources/poveda2026_ultimate_l_false.pdf`](sources/poveda2026_ultimate_l_false.pdf), from [arXiv:2612.36019](https://arxiv.org/abs/2612.36019).
- D. S. Scott, *Measurable cardinals and constructible sets* (1961). [`sources/scott1961_measurable_cardinals.pdf`](sources/scott1961_measurable_cardinals.pdf), from [CMU-HoTT/scott](https://github.com/CMU-HoTT/scott/blob/main/pdfs/1961-measurable-cardinals-and-constructible-sets.pdf).
- W. H. Woodin, *In search of Ultimate-L* (2017). [`sources/woodin2017_in_search_of_ultimate_l.pdf`](sources/woodin2017_in_search_of_ultimate_l.pdf), from [the Bulletin of Symbolic Logic](https://doi.org/10.1017/bsl.2016.34).
- Berkeley Inner Model Theory Group, *A canonical model of set theory* (2026). [`sources/berkeley2026_canonical_model.pdf`](sources/berkeley2026_canonical_model.pdf), from [Gabriel Goldberg's page](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf).
