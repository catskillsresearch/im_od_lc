module

public import Woodin2019.Section4.SealingCodes
public import Woodin2019.Section4.SealingSmall
public import Woodin2019.Section4.TowerSealing

/-!
# The Sealing Theorem in all generic extensions (Section 4)

Let `δ` be supercompact and let there be a proper class of Woodin cardinals. Then
`Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in every generic extension of `V` (`Generic.se_sealed`). This gives Theorem 4.3(1)
and Theorem 4.3(3).

Suppose that the equality fails in `V[G]`. By Magidor's reflection there are an elementary submodel `M` of
`V`, an extension `M[G]` in which the equality fails, and a generic extension `V[K]` by a forcing notion in
`V_δ` such that the collapse of `M[G]` is contained in `V[K]` and contains the subsets of its elements. The
two models have the same sets of reals, and they have the same universally Baire sets
(`Reflection.se_isUB_iff`): such a set is given, in both models, by measures of the ground model on one
cardinal above `δ`. So `P(ℝ) ∩ L(Γ^∞, ℝ)` of `M[G]` is contained in that of `V[K]`. The cardinal `δ` is
supercompact in `V[K]`, and there the equality follows from Tower Sealing (`TowerSealingAtSupercompacts.sealed`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {ℙ : ForcingNotion V}

section Pulled

variable {r : Reflection δ} {𝕂 : ForcingNotion r.M} {K : Generic (r.ι.mapF 𝕂)}
  {E : EndEmb (K.pull r.ι).Ext K.Ext}

/-- In the situation of a reflection, the models `M[G]` and `V[K]` have the same universally Baire sets. -/
theorem _root_.SetModel.Reflection.se_isUB_iff (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hE : ∀ x, E ((K.pull r.ι).chkEmb x) = K.chkEmb (r.ι x)) {A : (K.pull r.ι).Ext} :
    IsUB (E A) ↔ IsUB A := by
  have hδl := hδ.isInacc.1.1
  constructor
  · intro h
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hW δ hδ.1
    have hδ₁l := hδ₁'.1.1.1
    have h1 := Vs_mono hδ.1 hδ₁l.1 (hδ₁l.1.1 _ hδ₁)
    obtain ⟨κ, hκ, hPκ, hκl, h2⟩ := K.exists_measures hδ₁'.hasStrongEmb (h1 _ (r.mem_Vs _))
      (h1 _ (r.mem_Vs _)) h hδ₁
    rcases h2 with h2 | ⟨σ, D, h3, h4, h5⟩
    · obtain rfl : A = ∅ := ext fun x =>
        iff_of_false (fun hx => h2 _ (E.mem_iff.2 hx)) (notMem_empty x)
      exact isUB_empty
    · exact r.se_isUB_of_code hδ hW hE hκl hκ ⟨h3, h4, h.1, h5⟩
  · intro h
    have hWM : ManyWoodin r.M := (se_manyWoodin (Sub.inc r.M)).1 hW
    obtain ⟨α, hα, hαV⟩ := exists_Vs_bound ![(⟨δ, r.δ_mem⟩ : r.M), 𝕂.P, 𝕂.R]
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hWM α hα
    have hδ₁l := hδ₁'.1.1.1
    have h1 := Vs_mono hα hδ₁l.1 (hδ₁l.1.1 _ hδ₁)
    have hδM : IsOrd (⟨δ, r.δ_mem⟩ : r.M) :=
      (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc r.M) ![⟨δ, r.δ_mem⟩]).1 hδ.1
    have h6 : (⟨δ, r.δ_mem⟩ : r.M) ∈ δ₁ := by
      have h7 := (SetModel.mem_Vs hδ₁l.1).1 (h1 _ (hαV 0))
      rwa [show (![(⟨δ, r.δ_mem⟩ : r.M), 𝕂.P, 𝕂.R] : Fin 3 → r.M) 0 = ⟨δ, r.δ_mem⟩ from rfl, rk_ord hδM] at h7
    obtain ⟨κ, hκ, hPκ, hκl, h2⟩ := (K.pull r.ι).exists_measures hδ₁'.hasStrongEmb (h1 _ (hαV 1))
      (h1 _ (hαV 2)) h h6
    rcases h2 with h2 | ⟨σ, D, h3, h4, h5⟩
    · obtain rfl : A = ∅ := ext fun x => iff_of_false (h2 x) (notMem_empty x)
      rw [E.map_empty]
      exact isUB_empty
    · obtain ⟨σ', hσ'⟩ := r.se_isCode hδ hE hκl hκ hPκ ⟨h3, h4, h.1, h5⟩
      have hκl' : IsLim (κ : V) :=
        (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) (Sub.inc r.M) ![κ]).2 hκl
      have hκ' : δ ∈ (κ : V) := Sub.coe_mem.2 hκ
      exact K.se_isUB_of_code hδ hW hκl' hκ'
        (Vs_mono hδ.1 hκl'.1 (hκl'.1.1 _ hκ') _ (r.mem_Vs _)) hσ'

end Pulled

/-- **The Sealing Theorem**, from Tower Sealing at supercompact cardinals. Let `δ` be supercompact and let there be a
proper class of Woodin cardinals. Then `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in every generic extension of `V`. -/
theorem _root_.SetModel.Generic.se_sealed (hTS : TowerSealingAtSupercompacts.{u}) (G : Generic ℙ)
    (hδ : IsSupercompact δ) (hW : ManyWoodin V) : Sealed G.Ext := by
  by_contra hG
  obtain ⟨W, _, _, _, e, hδ', r, 𝕂, b, K, -, h1⟩ := se_exists_reflected hδ (S := fun _ _ _ _ _ => True)
    (by prove_up) (Q := fun A _ _ => ¬ Sealed A) (Seal.UP.sealed.not.rename ![]) G (a := ∅) trivial hG
  obtain ⟨E, hE⟩ := K.exists_pullEmb r.ι
  have hF : E.Full := se_full_pull r.ι_full K hE
  have hW' : ManyWoodin W := (se_manyWoodin e).2 hW
  have hUB : ∀ A, IsUB (E A) ↔ IsUB A := fun A => r.se_isUB_iff hδ' hW' hE
  have h2 : Sealed K.Ext :=
    hTS.sealed (se_isSupercompact_chk K hδ' (r.mem_Vs _)) (ld_manyWoodin_ext hW' K)
  have h3 : E (uBs (K.pull r.ι).Ext) = uBs K.Ext := E.eq_of fun u => by
    rw [mem_uBs]
    constructor
    · intro hu
      obtain ⟨A, rfl⟩ := hF (Rl _) u (by rw [hF.map_Rl]; exact hu.1)
      exact ⟨A, mem_uBs.2 ((hUB A).1 hu), rfl⟩
    · rintro ⟨A, hA, rfl⟩
      exact (hUB A).2 (mem_uBs.1 hA)
  refine h1 fun A => ⟨fun hA => ⟨(inL_right _ _).mem (mem_uBs.2 hA), hA.1⟩, fun ⟨hA, hA'⟩ => ?_⟩
  · rw [← hUB, h2, ← h3, ← hF.map_Rl, ← E.map_opair]
    obtain ⟨α, hα, h4⟩ := hA
    exact ⟨⟨E α, E.isOrd_iff.2 hα, by rw [← E.map_Lv]; exact E.mem_iff.2 h4⟩, E.subset_iff.2 hA'⟩

end Woodin2019
