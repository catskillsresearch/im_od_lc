module
public import ImOdLc.Stubs.Lemma217

/-!
# Theorem 2.1 of Poveda (2026)

The Π₂-maximality of the stationary tower, derived from Lemma 2.17 by the argument of
Section 2.1.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- Theorem 2.1 in the form for the closure degree `κ` attached to the tower: `δ` for
`P_<δ` and `ω₁` for `Q_<δ`. If `c` forces `M ⊨ □_κ φ([f])`, read through Łoś's theorem as
in step (2) of Section 2.1, then `c` forces `V[J] ⊨ φ([f])`. -/
theorem theorem_2_1_bound {k : Kind} {δ : Cardinal.{u}} (hδ : IsSupercompact δ) (φ : Form)
    (c : (tower k δ.ord).C) (f : ZFSet.{u} → φ.Par.{u})
    (hbox : ∀ z ∈ Cond.get c, φ.Box (Kind.bound k δ) (f z)) : (φ.ultra c f).full c := by
  by_contra hn
  -- (1): some `p ⊩ ¬φ(a)`
  obtain ⟨p, hp, hneg⟩ := (Reg.all' (fun _ => reg_reg _) : Reg (φ.ultra c f).full).exists_neg hn
  -- reflection of the refutation to initial stages
  obtain ⟨q, hq, x₀, hx, _⟩ := Arena.reflect hneg
  have hqc := (tower k δ.ord).trans hq hp
  obtain ⟨N⟩ := Stubs.lemma_2_17 hδ φ f hqc x₀ hx
  -- `X̄[G]_λ̄ ⊨ ¬φ(b)`
  have h1 := N.loc_neg fun r o s => hx r o fun t l =>
    let ⟨t', l', y, w⟩ := s t l; ⟨t', l', y.1, w⟩
  -- `V[H]_λ̄ ⊨ ¬φ(b)` by (Υ)
  have h2 := N.transfer h1
  -- `V[H] ⊨ ¬φ(b)` by upward absoluteness
  have h3 := Arena.upward N.correct h2
  -- `k_G([f̄]_G) = f(z)`, where `□_κ φ` holds
  have hb : φ.Box N.S.μ N.b := by
    rw [N.b_eq, N.hμ]
    exact hbox _ (N.z_mem hqc)
  exact h3 N.h₀ (N.S.poset.refl _) (hb N.S.poset N.S.directedClosed N.h₀)

/-- **Theorem 2.1** of Poveda (2026), for either tower: `M ⊨ □_{ω₁} φ(a)` implies
`V[J] ⊨ φ(a)`. -/
theorem theorem_2_1 {k : Kind} {δ : Cardinal.{u}} (hδ : IsSupercompact δ) (φ : Form)
    (c : (tower k δ.ord).C) (f : ZFSet.{u} → φ.Par.{u})
    (hbox : ∀ z ∈ Cond.get c, φ.Box ℵ₁ (f z)) : (φ.ultra c f).full c := by
  refine theorem_2_1_bound hδ φ c f fun z hz P hP => hbox z hz P (hP.mono P ?_)
  cases k
  · exact Cardinal.aleph_one_le_iff.2 hδ.aleph0_lt
  · exact le_rfl

/-- The "moreover" clause of Theorem 2.1: for `P_<δ`, `M ⊨ □_δ φ(a)` implies
`V[J] ⊨ φ(a)`. -/
theorem theorem_2_1_full {δ : Cardinal.{u}} (hδ : IsSupercompact δ) (φ : Form)
    (c : (tower .full δ.ord).C) (f : ZFSet.{u} → φ.Par.{u})
    (hbox : ∀ z ∈ Cond.get c, φ.Box δ (f z)) : (φ.ultra c f).full c :=
  theorem_2_1_bound hδ φ c f hbox

end

end ImOdLc.Poveda
