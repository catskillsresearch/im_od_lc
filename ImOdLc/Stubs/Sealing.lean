module
public import ImOdLc.Poveda.SealingDefs

/-!
# Stubs for external results used in Section 3 of Poveda (2026)

Each declaration stands for a result whose proof is in a reference that is not available, or
that the available sources state without proof.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Stubs

noncomputable section

open Tower Forcing Forcing.Poset UB Poveda
open Classical

/-- **Stub.** Poveda, Theorem 3.2: the characterization of universally Baire sets by
complementing trees. Source: Feng–Magidor–Woodin 1992, Theorem 3.2 (not available); restated
without proof as Woodin 2019, Lemma 2.3.
Inferred: Poveda's clause (2) omits the quantifier "for every poset `Q` there are trees",
which is restored from Woodin's Lemma 2.3. Trees are indexed by small types. -/
theorem theorem_3_2 (A : Set BaireReal) : IsUniversallyBaire.{u} A ↔ TreeUB.{u} A := sorry

/-- **Stub.** The generic ultrapower `M` by `Q_<δ` has the same reals as `V[J]`, used in
the proofs of Poveda's Theorems 3.4 and 3.7. Source: Larson 2004 (not available); stated
without proof as Woodin 2019, Theorem 4.11 (`M^ω ⊆ V[J]`). Larson 2012 proves the analogue
for `P_<δ` (Corollary 3.11) and leaves `Q_<δ` to Exercises 3.9 and 3.13.
Inferred: the hypothesis is supercompactness of `δ` rather than that `δ` is Woodin. -/
theorem tower_reals {δ : Cardinal.{u}} (_hδ : IsSupercompact δ) :
    Valid ((URep.reals .countable δ.ord).eq (topReals _)) := sorry

/-- **Stub.** The agreement used in the proof of Poveda's Theorem 3.7: in a further extension
there is `H ⊆ Col(ω, <δ)` generic over `V` with `ℝ^{V[J]} = ℝ^{V[H]}` and
`Γ∞^J = Γ∞^H`. Poveda gives no citation. Source: Larson 2004, Section 3.1 (Lemma 3.1.5 and
the proof of Theorem 3.1.6, as cited for this construction in Section 2.4 of the Berkeley
paper); compare Woodin 2019, Lemma 4.13. Larson 2012, Theorem 6.2 proves agreement of the
reals only.
Inferred: the hypotheses on `δ`, and that the construction covers every condition of the
collapse. -/
theorem collapse_agreement {δ : Cardinal.{u}} (_hδ : IsSupercompact δ) (_hW : ClassOfWoodins.{u}) :
    ∃ C : Common δ, Valid ((realsOf C.E.π).eq (realsOf C.ρ)) ∧
      Valid (FEq ((gamma _).up C.E.π) ((gamma _).up C.ρ)) := sorry

/-- **Stub.** Woodin's Weak Sealing Theorem, Woodin 2019, Theorem 4.9(2), stated there
without proof: after forcing with `Col(ω, <δ)`, `Γ∞ = L(ℝ, Γ∞) ∩ P(ℝ)`. (Steel's Theorem 8.3
proves the related fact for the derived model `L(ℝ*, Hom*)`.)
Adapted: the statement is read in any ambient extension containing the collapse extension. -/
theorem weak_sealing {δ : Cardinal.{u}} (_hδ : IsSupercompact δ) (_hW : ClassOfWoodins.{u})
    {W : Poset.{u}} (ρ : Proj W (levy δ.ord)) : Valid (ExhaustsOf ρ) := sorry

/-- **Stub.** The fact used in Poveda's Corollary 3.8: under `V = Ultimate-L`,
`L(ℝ, Γ∞) ∩ P(ℝ)` is not `Γ∞`. Source: Woodin 2019, Remark 4.4, referring to Theorem 2.7;
both are stated without proof. -/
theorem ultimateL_not_exhausts (_h : VEqualsUltimateL.{u}) : ¬ GammaInfinityExhausts.{u} := sorry

end

end ImOdLc.Stubs
