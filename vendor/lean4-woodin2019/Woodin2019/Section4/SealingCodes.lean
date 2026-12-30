module

public import Woodin2019.Section4.SealingReflection

/-!
# Measures on one cardinal above a supercompact cardinal (Section 4)

Let `δ` be supercompact, let there be a proper class of Woodin cardinals, and let `V[G]` be a generic
extension by a forcing notion in `V_κ`, where `δ < κ`. A set of reals of `V[G]` that is given by measures
of `V` on the single cardinal `κ` is universally Baire in `V[G]` (`Generic.se_isUB_of_code`).

Suppose that this fails. By Magidor's reflection there is an elementary submodel `M` of `V` with a
counterexample, for a forcing notion whose collapse is in `V_δ`, and an extension `M[G]` that is
contained in a generic extension `V[K]`. The set of `M[G]` does not have the property of Baire in a
space whose collapse is in `V_δ[K]`. The inclusion of `M` in `V` transfers the code to `V[K]`
(`Se_Lift.isCode`), so in `V[K]` the set is given by measures on a cardinal `κ > δ`, and it has the
property of Baire in this space.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ κ : V} {ℙ : ForcingNotion V}

/-- An elementary embedding preserves that there is a proper class of Woodin cardinals. -/
theorem se_manyWoodin {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (e : A ↪ₑ[L] B) :
    ManyWoodin B ↔ ManyWoodin A :=
  UP.map_iff (P := fun A _ => ManyWoodin A) (by prove_up) e ![]

section Pulled

variable {r : Reflection δ} {𝕂 : ForcingNotion r.M} {K : Generic (r.ι.mapF 𝕂)}
  {E : EndEmb (K.pull r.ι).Ext K.Ext}

/-- In the situation of a reflection, a set of reals that is given in `M[G]` by measures on a cardinal
above `δ` is given in `V[K]` by measures on the same cardinal. -/
theorem _root_.SetModel.Reflection.se_isCode (hδ : IsSupercompact δ)
    (hE : ∀ x, E ((K.pull r.ι).chkEmb x) = K.chkEmb (r.ι x)) {κ : r.M} (hκ : IsLim κ)
    (hδκ : ⟨δ, r.δ_mem⟩ ∈ κ) (hP : 𝕂.P ∈ Vs κ) {σ D A : (K.pull r.ι).Ext}
    (hc : Se_IsCode (K.pull r.ι) κ σ D A) : ∃ σ', Se_IsCode K (κ : V) σ' (E D) (E A) := by
  have hδM : IsSupercompact (⟨δ, r.δ_mem⟩ : r.M) :=
    (UP.isSupercompact.map_iff (Sub.inc r.M) ![⟨δ, r.δ_mem⟩]).1 hδ
  refine (r.se_lift hδ K hE).isCode (T := Vs ⟨δ, r.δ_mem⟩) hκ (hκ.1.trans hδM.2.1 hδκ) hP
    (Vs_mem_Vs hκ hδκ) ?_ hc rfl rfl
  rw [se_Vs]
  exact opair_mem_Vs hδ.isInacc.1.1 (r.mem_Vs _) (r.mem_Vs _)

/-- In the situation of a reflection, a set of reals of `M[G]` that is given in `V[K]` by measures on a
cardinal above `δ` is universally Baire in `M[G]`. -/
theorem _root_.SetModel.Reflection.se_isUB_of_code (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hE : ∀ x, E ((K.pull r.ι).chkEmb x) = K.chkEmb (r.ι x)) (hκ : IsLim κ) (hδκ : δ ∈ κ)
    {σ D : K.Ext} {A : (K.pull r.ι).Ext} (hc : Se_IsCode K κ σ D (E A)) : IsUB A := by
  have hAR : A ⊆ Rl (K.pull r.ι).Ext := fun x hx =>
    mem_Rl.2 (E.isReal_iff.1 (mem_Rl.1 (hc.subR _ (E.mem_iff.2 hx))))
  have hWM : ManyWoodin (K.pull r.ι).Ext := ld_manyWoodin_ext ((se_manyWoodin (Sub.inc r.M)).1 hW) _
  by_contra hA
  obtain ⟨κ₁, τ, h1, -, h2⟩ := exists_failBP hWM hAR hA
  have hi := hδ.isInacc
  have hl : IsLim (K.chkEmb δ) := K.chkEmb.isLim_iff.2 hi.1.1
  have hκ₁ : E κ₁ ∈ K.chkEmb δ := by
    obtain ⟨β, rfl⟩ := (K.pull r.ι).exists_eq_chk_of_isOrd h1.1.1.1
    have h3 : IsOrd (r.ι β) := r.ι.isOrd_iff.2 ((K.pull r.ι).chkEmb.isOrd_iff.1 h1.1.1.1)
    have h4 := (SetModel.mem_Vs hδ.1).1 (r.mem_Vs β)
    rw [hE, K.chkEmb.mem_iff, ← rk_ord h3]
    exact h4
  have hω : (omega : K.Ext) ∈ K.chkEmb δ := by
    rw [← K.chkEmb.map_omega]; exact K.chkEmb.mem_iff.2 hδ.2.1
  obtain ⟨S, N, h3⟩ := K.se_witBP_of_measures hi.1 (r.mem_Vs 𝕂.P) hκ (hκ.1.trans hδ.2.1 hδκ) hδκ hc
    (P := colP (E κ₁)) (R := colR (E κ₁)) (levyCol (E κ₁)).isPoset (colP_mem_Vs hl hω hκ₁) (E τ)
  refine h2 ((se_full_pull r.ι_full K hE).witBP (S := S) (N := N) ?_)
  rw [E.map_colP, E.map_colR]
  exact h3

end Pulled

/-- **Measures on one cardinal above a supercompact cardinal.** Let `δ` be supercompact, let there be a
proper class of Woodin cardinals, let `δ < κ` and `ℙ ∈ V_κ`. A set of reals of `V[G]` that is given by
measures of `V` on `κ` is universally Baire in `V[G]`. -/
theorem _root_.SetModel.Generic.se_isUB_of_code (G : Generic ℙ) (hδ : IsSupercompact δ)
    (hW : ManyWoodin V) (hκ : IsLim κ) (hδκ : δ ∈ κ) (hP : ℙ.P ∈ Vs κ) {σ D A : G.Ext}
    (hc : Se_IsCode G κ σ D A) : IsUB A := by
  by_contra hA
  have hS : ∃ κ', opair κ (cms κ (Vs κ)) = opair κ' (cms κ' (Vs κ')) ∧ IsLim κ' ∧ δ ∈ κ' ∧
    ℙ.P ∈ Vs κ' := ⟨κ, rfl, hκ, hδκ, hP⟩
  have hQ : ∃ κ' C σ D X, G.chkEmb (opair κ (cms κ (Vs κ))) = opair κ' C ∧ IsFunc σ omega C ∧
      D ⊆ prod omega (fins (prod omega omega)) ∧ X ⊆ Rl G.Ext ∧
      (∀ x, IsFunc x omega omega → (x ∈ X ↔ Coded σ D x)) ∧ ¬ IsUB X :=
    ⟨_, _, σ, D, A, G.chkEmb.map_opair _ _, hc.func, hc.sub, hc.subR, hc.mem_iff, hA⟩
  obtain ⟨W, _, _, _, e, hδ', r, 𝕂, b, K, ⟨κ', hb, h1, h2, h3⟩, κ₀, C, σ₀, D₀, A₀, h4, h5, h6, h7, h8,
    h9⟩ := se_exists_reflected hδ
      (S := fun _ d P _ a => ∃ κ, a = opair κ (cms κ (Vs κ)) ∧ IsLim κ ∧ d ∈ κ ∧ P ∈ Vs κ)
      (by prove_up)
      (Q := fun A _ a => ∃ κ C σ D X, a = opair κ C ∧ IsFunc σ omega C ∧
        D ⊆ prod omega (fins (prod omega omega)) ∧ X ⊆ Rl A ∧
        (∀ x, IsFunc x omega omega → (x ∈ X ↔ Coded σ D x)) ∧ ¬ IsUB X) (by prove_up) G
      (a := opair κ (cms κ (Vs κ))) hS hQ
  rw [hb, (K.pull r.ι).chkEmb.map_opair] at h4
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
  obtain ⟨E, hE⟩ := K.exists_pullEmb r.ι
  obtain ⟨σ', hσ'⟩ := r.se_isCode hδ' hE h1 h2 h3 ⟨h5, h6, h7, h8⟩
  exact h9 (r.se_isUB_of_code hδ' ((se_manyWoodin e).2 hW) hE
    ((UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) (Sub.inc r.M) ![κ']).2 h1)
    (Sub.coe_mem.2 h2) hσ')

end Woodin2019
