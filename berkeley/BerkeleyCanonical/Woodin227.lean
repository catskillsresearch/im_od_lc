module

public import SetModel.SetTheory.Cardinals
public import SetModel.SetTheory.Supercompact
public import SetModel.Embeddings.Cofinality
public import SetModel.SetTheory.Measures

/-!
# Successors of infinite ordinals in ZF

In a model of ZF the successor `λ⁺` is the Hartogs number `cardSucc λ`. The lemmas below
record that this ordinal is a cardinal. Regularity of `λ⁺` is equivalent to the
non-existence of a cofinal map from `λ`, once `λ⁺` is known to be a limit.

These are the ZF preliminaries for Woodin's theorem that a singular limit of supercompact
cardinals has regular successor. The full theorem is Usuba, *Choiceless Löwenheim–Skolem
property and uniform definability of grounds* (2021), Corollary 2, and Spoerl, *Cardinals
Beyond Choice and the HOD-Dichotomy* (2020), Theorem 41.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Hartogs successors in ZF -/

/-- In ZF, `cardSucc x` is the Hartogs number of `x`. -/
theorem cardSucc_eq_hartogs (x : V) :
    IsOrd (cardSucc x) ∧ ¬ cardSucc x ≼ᶜ x ∧
      ∀ α, α ∈ cardSucc x → IsOrd α ∧ α ≼ᶜ x := by
  obtain ⟨H, hH, hH'⟩ := exists_hartogs x
  have hnot : ¬ H ≼ᶜ x := fun h => mem_irrefl H ((hH' H).2 ⟨hH.1, h⟩)
  obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun μ => ¬ μ ≼ᶜ x) hH.1 hnot
  have heq : cardSucc x = H := by
    change IsOrd (cardSucc x) at h1
    change ¬ cardSucc x ≼ᶜ x at h2
    rcases h1.trichotomy hH.1 with h | h | h
    · exact absurd ((hH' _).1 h).2 h2
    · exact h
    · exact absurd hnot (h3 H h)
  rw [heq]
  exact ⟨hH.1, hnot, fun α hα => (hH' α).1 hα⟩

theorem mem_cardSucc_iff {x α : V} :
    α ∈ cardSucc x ↔ IsOrd α ∧ α ≼ᶜ x := by
  obtain ⟨hord, hnot, hmem⟩ := cardSucc_eq_hartogs x
  constructor
  · exact hmem α
  · rintro ⟨hα, hle⟩
    rcases hα.trichotomy hord with h | rfl | h
    · exact h
    · exact (hnot hle).elim
    · exact (hnot ((leC_of_subset (hα.1 _ h)).trans hle)).elim

theorem mem_cardSucc_self {lam : V} (hlam : IsOrd lam) : lam ∈ cardSucc lam :=
  mem_cardSucc_iff.2 ⟨hlam, .refl lam⟩

theorem isCard_cardSucc (x : V) : IsCard (cardSucc x) := by
  obtain ⟨hord, hnot, hmem⟩ := cardSucc_eq_hartogs x
  refine ⟨hord, fun α hα hle => ?_⟩
  exact hnot (hle.trans (hmem α hα).2)

/-! ### Cofinal maps -/

/-- A function `f : μ → ν` is cofinal in the ordinal `ν`. -/
def CofMap (f μ ν : V) : Prop :=
  IsFunc f μ ν ∧ ∀ β, β ∈ ν → ∃ ξ, ξ ∈ μ ∧ β ⊆ app f ξ

@[defn] theorem DP.cofMap {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => CofMap (f c) (g c) (h c) := by unfold CofMap; prove_def

/-- A cofinal map from `μ` into an ordinal `ν` yields a cofinal map from any set into which
`μ` injects. -/
theorem CofMap.of_leC {f μ ν ρ : V} (h : CofMap f μ ν) (hν : IsOrd ν) (hν0 : ∃ β, β ∈ ν)
    (hle : μ ≼ᶜ ρ) : ∃ g, CofMap g ρ ν := by
  obtain ⟨i, hi, hinj⟩ := hle
  obtain ⟨β₀, hβ₀⟩ := hν0
  let F : V → V := fun ζ =>
    sUnion (sep ν fun β => ∃ ξ, ξ ∈ μ ∧ app i ξ = ζ ∧ app f ξ = β)
  have hF : DT fun c : Fin 1 → V => F (c 0) := by unfold F; prove_def
  have hval : ∀ ξ, ξ ∈ μ → F (app i ξ) = app f ξ := by
    intro ξ hξ
    refine ext fun z => ?_
    simp only [F, mem_sUnion]
    constructor
    · rintro ⟨γ, hγ, hz⟩
      obtain ⟨-, ξ', hξ', hi', hf'⟩ := (mem_sep (P := fun γ =>
        ∃ ξ', ξ' ∈ μ ∧ app i ξ' = app i ξ ∧ app f ξ' = γ) (by prove_def)).1 hγ
      have := hinj ξ' ξ hξ' hξ hi'
      subst this
      rwa [hf']
    · intro hz
      exact ⟨app f ξ, (mem_sep (by prove_def)).2 ⟨h.1.app_mem hξ, ξ, hξ, rfl, rfl⟩, hz⟩
  have hFν : ∀ ζ, ζ ∈ ρ → F ζ ∈ ν := by
    intro ζ hζ
    by_cases hr : ∃ ξ, ξ ∈ μ ∧ app i ξ = ζ
    · obtain ⟨ξ, hξ, rfl⟩ := hr
      rw [hval ξ hξ]
      exact h.1.app_mem hξ
    · have : F ζ = ∅ :=
        eq_empty_iff.2 fun z hz => by
          obtain ⟨γ, hγ, _⟩ := mem_sUnion.1 hz
          obtain ⟨-, ξ, hξ, hi', -⟩ := (mem_sep (P := fun γ =>
            ∃ ξ, ξ ∈ μ ∧ app i ξ = ζ ∧ app f ξ = γ) (by prove_def)).1 hγ
          exact hr ⟨ξ, hξ, hi'⟩
      rw [this]
      rcases isOrd_empty.trichotomy hν with h | h | h
      · exact h
      · exact (notMem_empty β₀ (h ▸ hβ₀)).elim
      · exact (notMem_empty ν h).elim
  refine ⟨lam ρ F, (isFn_lam _).isFunc fun ζ hζ => by rw [app_lam hζ hF]; exact hFν ζ hζ,
    fun β hβ => ?_⟩
  obtain ⟨ξ, hξ, hβf⟩ := h.2 β hβ
  refine ⟨app i ξ, hi.app_mem hξ, ?_⟩
  rw [app_lam (hi.app_mem hξ) hF, hval ξ hξ]
  exact hβf

/-- If `λ⁺` is a limit ordinal and is not regular, then there is a cofinal map from `λ` into
`λ⁺`. -/
theorem exists_cofMap_of_not_isReg {lam : V} (hlam : IsOrd lam)
    (hlim : IsLim (cardSucc lam)) (h : ¬ IsReg (cardSucc lam)) :
    ∃ f, CofMap f lam (cardSucc lam) := by
  have hreg : ¬ ∀ μ, μ ∈ cardSucc lam → ∀ f, IsFunc f μ (cardSucc lam) →
      ∃ β, β ∈ cardSucc lam ∧ ∀ ξ, ξ ∈ μ → app f ξ ∈ β := by
    intro hall
    exact h (And.intro hlim hall)
  push Not at hreg
  obtain ⟨μ, hμ, f, hf, hunb⟩ := hreg
  have hcof : CofMap f μ (cardSucc lam) := by
    refine ⟨hf, fun β hβ => ?_⟩
    obtain ⟨ξ, hξ, hn⟩ := hunb β hβ
    exact ⟨ξ, hξ, (hlim.1.mem (hf.app_mem hξ)).not_mem_iff (hlim.1.mem hβ) |>.1 hn⟩
  exact CofMap.of_leC hcof hlim.1 ⟨lam, mem_cardSucc_self hlam⟩ (mem_cardSucc_iff.1 hμ).2

/-- If `λ⁺` is a limit ordinal and there is no cofinal map from `λ` into `λ⁺`, then `λ⁺` is
regular. -/
theorem isReg_cardSucc_of_no_cofMap {lam : V}
    (hlim : IsLim (cardSucc lam)) (h : ¬ ∃ f, CofMap f lam (cardSucc lam)) :
    IsReg (cardSucc lam) := by
  refine And.intro hlim fun μ hμ f hf => ?_
  by_contra hunb
  push Not at hunb
  have hcof : CofMap f μ (cardSucc lam) := by
    refine ⟨hf, fun β hβ => ?_⟩
    obtain ⟨ξ, hξ, hn⟩ := hunb β hβ
    exact ⟨ξ, hξ, (hlim.1.mem (hf.app_mem hξ)).not_mem_iff (hlim.1.mem hβ) |>.1 hn⟩
  obtain ⟨g, hg⟩ := CofMap.of_leC hcof hlim.1 ⟨μ, hμ⟩ (mem_cardSucc_iff.1 hμ).2
  exact h ⟨g, hg⟩

end BerkeleyCanonical
