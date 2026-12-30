module

public import Woodin2019.Section4.SealingBelow
public import SetModel.StationaryTower.HullPair

/-!
# Towers and universally Baire sets of full inner models (Section 4)

Let `E : A → U` be an end embedding of models of set theory such that `U` has no new subsets of the
elements of `A` (`EndEmb.Full`). An example is the inclusion of `V_ζ[G]` in `V[G]`.

* `EndEmb.Full.cs_map_condP`, `EndEmb.cs_map_towerRel`: `A` and `U` have the same stationary towers.
* `EndEmb.Full.cs_exists_tower`: a stationary tower of `U` at an ordinal of `A` is a stationary tower
  of `A`.
* `EndEmb.Full.cs_ubBelow`: a set of reals that is universally Baire in `A` has in `U` the property of
  Baire in the spaces of `V_ζ`, if the ordinals below `ζ` are in `A`.
* `EndEmb.Full.cs_map_uBs`: if the sets with this property are universally Baire in `U`, then `A` and `U`
  have the same universally Baire sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Tower

variable {A U : Type u} [L.Structure A] [L.Structure U] [IsZF A] [IsZF U] {E : EndEmb A U}

theorem _root_.SetModel.EndEmb.Full.cs_map_condP (hE : E.Full) {κ : A} (hκ : IsOrd κ) :
    E (condP κ) = condP (E κ) := by
  rw [condP, E.map_sep (P' := IsStat) fun w _ => hE.isStat_iff, hE.map_Vs hκ, condP]

theorem _root_.SetModel.EndEmb.cs_map_towerRel (E : EndEmb A U) (P : A) :
    E (towerRel P) = towerRel (E P) := by
  rw [towerRel, E.map_sep (P' := fun z => ∃ c, ∃ a, z = opair c a ∧ Pr c a) fun z hz => ?_, E.map_prod,
    towerRel]
  obtain ⟨c, a, -, -, rfl⟩ := mem_prod.1 hz
  constructor
  · rintro ⟨c', a', h1, h2⟩
    rw [E.map_opair] at h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨c, a, rfl, E.pr_iff.1 h2⟩
  · rintro ⟨c', a', h1, h2⟩
    exact ⟨E c', E a', by rw [h1, E.map_opair], E.pr_iff.2 h2⟩

/-- A stationary tower of `U` at an ordinal of a full inner model `A` is a stationary tower of `A`. -/
theorem _root_.SetModel.EndEmb.Full.cs_exists_tower (hE : E.Full) {κ : A} {𝕋 : ForcingNotion U}
    (h : IsTower (E κ) 𝕋) : ∃ 𝕋₀ : ForcingNotion A, IsTower κ 𝕋₀ ∧ 𝕋 = E.mapF 𝕋₀ := by
  have key : ∀ {ℙ ℙ' : ForcingNotion U}, ℙ.P = ℙ'.P → ℙ.R = ℙ'.R → ℙ = ℙ' := by
    rintro ⟨P, R, h⟩ ⟨P', R', h'⟩ (rfl : P = P') (rfl : R = R')
    rfl
  cases h with
  | full hl =>
    have hl' := E.isLim_iff.1 hl
    have h1 := hE.cs_map_condP hl'.1
    exact ⟨towerP κ hl', .full hl', key h1.symm (by
      change towerRel (condP (E κ)) = E (towerRel (condP κ))
      rw [E.cs_map_towerRel, h1])⟩
  | countable hl =>
    have hl' := E.isLim_iff.1 hl
    have h1 := hE.map_condQ hl'.1
    exact ⟨towerQ κ hl', .countable hl', key h1.symm (by
      change towerRel (condQ (E κ)) = E (towerRel (condQ κ))
      rw [E.cs_map_towerRel, h1])⟩

end Tower

section UB

variable {A U : Type u} [L.Structure A] [L.Structure U] [IsZFC A] [IsZFC U] {E : EndEmb A U}

/-- Let the ordinals below the limit ordinal `ζ > ω` be in the full inner model `A`. A set that is
universally Baire in `A` has in `U` the property of Baire in the spaces of `V_ζ`. -/
theorem _root_.SetModel.EndEmb.Full.cs_ubBelow (hE : E.Full) {ζ : U} (hζ : IsLim ζ) (hω : omega ∈ ζ)
    (h1 : ∀ α, α ∈ ζ → ∃ a, α = E a) {X : A} (hX : IsUB X) : UBBelow ζ (E X) := by
  intro Y τ f hY hτ hf
  obtain ⟨α, hα, h2⟩ := exists_common_stage hζ ![Y, τ, f, omega]
    (Fin.forall_fin_succ.2 ⟨hY, Fin.forall_fin_succ.2 ⟨hτ, Fin.forall_fin_succ.2
      ⟨hf, Fin.forall_fin_succ.2 ⟨ord_mem_Vs hζ hω, fun i => i.elim0⟩⟩⟩⟩)
  obtain ⟨a, rfl⟩ := h1 α hα
  have ha : IsOrd a := E.isOrd_iff.1 (hζ.1.mem hα)
  obtain ⟨γ, hγ, haγ, -⟩ := exists_add_omega ha
  have hγ' : IsLim (E γ) := E.isLim_iff.2 hγ
  have h3 := Vs_mono (E.isOrd_iff.2 ha) hγ'.1 (hγ'.1.1 _ (E.mem_iff.2 haγ))
  have h4 : omega ∈ E γ := by
    have h5 := (SetModel.mem_Vs hγ'.1).1 (h3 _ (h2 3))
    rwa [show (![Y, τ, f, omega] : Fin 4 → U) 3 = omega from rfl, rk_ord isOrd_omega] at h5
  have h5 : UBForm.UBIn (Vs γ) omega X :=
    (ubIn_iff hγ (by rw [← E.mem_iff, E.map_omega]; exact h4)).2 fun Y τ f _ _ _ => hX.2 Y τ f
  have h6 := (UBForm.d0_ubIn.endEmb E ![Vs γ, omega, X]).2 h5
  change UBForm.UBIn (E (Vs γ)) (E omega) (E X) at h6
  rw [hE.map_Vs hγ.1, E.map_omega] at h6
  exact (ubIn_iff hγ' h4).1 h6 Y τ f (h3 _ (h2 0)) (h3 _ (h2 1)) (h3 _ (h2 2))

/-- Let the ordinals below the limit ordinal `ζ > ω` be in the full inner model `A`, and let the sets of
reals of `U` with the property of Baire in the spaces of `V_ζ` be universally Baire. Then `A` and `U` have
the same universally Baire sets. -/
theorem _root_.SetModel.EndEmb.Full.cs_map_uBs (hE : E.Full) {ζ : U} (hζ : IsLim ζ) (hω : omega ∈ ζ)
    (h1 : ∀ α, α ∈ ζ → ∃ a, α = E a) (h2 : ∀ X : U, X ⊆ Rl U → UBBelow ζ X → IsUB X) :
    E (uBs A) = uBs U := E.eq_of fun u => by
  rw [mem_uBs]
  constructor
  · intro hu
    obtain ⟨X, rfl⟩ := hE (Rl A) u (by rw [hE.map_Rl]; exact hu.1)
    refine ⟨X, mem_uBs.2 (se_isUB_of_push hE (by rw [← E.subset_iff, hE.map_Rl]; exact hu.1) ?_), rfl⟩
    exact fun _ _ X τ f _ _ _ => hu.2 X τ f
  · rintro ⟨X, hX, rfl⟩
    have hX := mem_uBs.1 hX
    exact h2 _ (by rw [← hE.map_Rl]; exact E.subset_iff.2 hX.1) (hE.cs_ubBelow hζ hω h1 hX)

end UB

end Woodin2019
