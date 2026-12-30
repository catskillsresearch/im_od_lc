module

public import Woodin2019.Section6.WeakExtenderCover
public import Woodin2019.Section6.Universality

/-!
# Universality for weak extender models

Let `N` be a weak extender model for the supercompactness of `δ`.

* `theorem6_29`: `U ∩ N ∈ N` for every `δ`-complete ultrafilter `U` on an ordinal `λ ≥ δ`.
* `theorem6_30`: the `N`-extenders with critical point at least `δ` that belong to `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {δ η κ : V}

/-- **Theorem 6.29, the Weak Universality Theorem for weak extender models** (`thm:6.29`). Let `N` be
a weak extender model for the supercompactness of `δ`. If `λ ≥ δ` is an ordinal and `U` is a
`δ`-complete ultrafilter on `λ`, then `U ∩ N ∈ N`. -/
theorem theorem6_29 (hN : IsWeakExtenderModel N δ) {lam U : V} (hl : IsOrd lam) (hδl : δ ⊆ lam)
    (hU : IsUF U lam) (hc : IsCompl U lam δ) : N (sep U N) :=
  theorem6_17 hN.toIsInnerModel hN.supercompact.isInacc.1 hN.supercompact.2.1 (theorem6_26 hN).1 hl
    hδl hU hc

/-- **Theorem 6.30, the Universality Theorem for weak extender models** (`thm:6.30`). Let `N` be a weak
extender model for the supercompactness of `δ`. Let `E` be an `N`-extender of length `η` with
ultrapower embedding `π : N → M` and critical point `κ` with `δ ≤ κ < η`. Then `π(A) ∩ η^{<ω} ∈ N` for
all `A ∈ P(η^{<ω}) ∩ N` if and only if `E ∈ N`. -/
theorem theorem6_30 (hN : IsWeakExtenderModel N δ) {E : V} (h : IsUltExt N E η j M)
    (hκ : IsCritP j κ) (hκη : κ ∈ η) (hδκ : δ ⊆ κ) :
    (∀ A, N A → A ⊆ FinSeq η → N (j A ∩ FinSeq η)) ↔ N E :=
  theorem6_18 hN.toIsInnerModel hN.supercompact.isInacc.1 hN.supercompact.2.1 (theorem6_26 hN).2
    (theorem6_26 hN).1 h hκ hκη hδκ

end Woodin2019
