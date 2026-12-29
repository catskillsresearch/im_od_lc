module

public import BerkeleyCanonical.Woodin227
public import BerkeleyCanonical.Covering
public import Woodin2019.Section3.HODDichotomy
public import Woodin2019.Section1.LargeCardinals
public import SetModel.SetTheory.SmallSets

/-!
# The HOD computation in the proof of Theorem 3.11

The last computation in the proof of Theorem 3.11 of the Berkeley Inner Model Theory Group,
*A canonical model of set theory* (December 28, 2026). The HOD Dichotomy is Theorem 3.8 of
Woodin's notes, proved in The-Anh Vu-Le's `Woodin2019` library.
-/

@[expose] public section

open Classical
open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- A `κ`-complete nonprincipal ultrafilter on `κ` forbids an injection from `κ` into the power
set of a smaller ordinal. -/
theorem no_inj_power_of_measure {κ α U : V} (hκ : IsOrd κ) (hα : α ∈ κ)
    (hU : IsUF U κ) (hn : IsNonprincipal U κ) (hc : IsCompl U κ κ)
    {f : V} (hf : IsInj f κ (power α)) : False := by
  let A : V → V := fun ξ => sep κ fun ν => ξ ∈ app f ν
  have hA : ∀ ξ, ξ ∈ α → A ξ ⊆ κ := fun ξ _ => fun _ h => ((mem_sep (by prove_def)).1 h).1
  let S : V := sep α fun ξ => A ξ ∈ U
  let piece : V → V := fun ξ => if A ξ ∈ U then A ξ else κ \ A ξ
  have hpiece : DT fun c : Fin 1 → V => piece (c 0) := by unfold piece A; prove_def
  let Z : V := repl α piece
  have hZU : Z ⊆ U := by
    intro X hX
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hpiece).1 hX
    by_cases hmem : A ξ ∈ U
    · simp only [piece, ite_eq_left hmem]; exact hmem
    · simp only [piece, ite_eq_right hmem]
      exact (hU.ultra (A ξ) (hA ξ hξ)).resolve_left hmem
  have hZlt : SizeLt Z κ :=
    ⟨α, hα, repl_leC_of_leC_ord (hκ.mem hα) (.refl α) hpiece⟩
  have hinter : interIn κ Z ∈ U := hc Z hZU hZlt
  have hne : ∃ ν, ν ∈ interIn κ Z := by
    by_contra h
    push Not at h
    exact hU.empty_notMem ((eq_empty_iff.2 h) ▸ hinter)
  obtain ⟨ν, hν⟩ := hne
  have hfS : ∀ ν, ν ∈ interIn κ Z → app f ν = S := by
    intro ν hν
    obtain ⟨hνκ, hνZ⟩ := mem_interIn.1 hν
    refine ext fun ξ => ?_
    constructor
    · intro hξf
      have hξα : ξ ∈ α := mem_power.1 (hf.1.app_mem hνκ) ξ hξf
      refine (mem_sep (by prove_def)).2 ⟨hξα, ?_⟩
      have hmemZ : piece ξ ∈ Z := (mem_repl hpiece).2 ⟨ξ, hξα, rfl⟩
      have hνA := hνZ _ hmemZ
      by_cases hmem : A ξ ∈ U
      · exact hmem
      · simp only [piece, ite_eq_right hmem] at hνA
        exact ((mem_sdiff.1 hνA).2 ((mem_sep (P := fun ν => ξ ∈ app f ν) (by prove_def)).2
          ⟨hνκ, hξf⟩)).elim
    · intro hξS
      obtain ⟨hξα, hAU⟩ := (mem_sep (by prove_def)).1 hξS
      have hmemZ : piece ξ ∈ Z := (mem_repl hpiece).2 ⟨ξ, hξα, rfl⟩
      have hνA := hνZ _ hmemZ
      simp only [piece, ite_eq_left hAU] at hνA
      exact ((mem_sep (P := fun ν => ξ ∈ app f ν) (by prove_def)).1 hνA).2
  have htwo : ∃ ν₁ ν₂, ν₁ ∈ interIn κ Z ∧ ν₂ ∈ interIn κ Z ∧ ν₁ ≠ ν₂ := by
    by_contra hnone
    push Not at hnone
    have hsing : interIn κ Z = upair ν ν :=
      ext fun z => ⟨fun hz => mem_upair.2 (.inl (hnone z ν hz hν)),
        fun hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hν⟩
    exact hn ν (mem_interIn.1 hν).1 (hsing ▸ hinter)
  obtain ⟨ν₁, ν₂, h1, h2, hne⟩ := htwo
  exact hne (hf.2 ν₁ ν₂ (mem_interIn.1 h1).1 (mem_interIn.1 h2).1 (by rw [hfS ν₁ h1, hfS ν₂ h2]))

end ZF

section ZFC

variable [IsZFC V]

/-- If `δ` is extendible and some regular `κ ≥ δ` is `ω`-strongly measurable in HOD, then the
HOD Hypothesis fails. This is the last step of the dichotomy: one strongly measurable regular
cardinal forces every larger regular cardinal to be strongly measurable. -/
theorem not_hodHypothesis_of_stronglyMeasurable {δ κ : V} (hδ : IsExtendible δ)
    (hκ : IsReg κ) (hδκ : δ ⊆ κ) (hm : IsOmegaStronglyMeasurable κ) :
    ¬ HODHypothesis V := by
  intro hH
  have hall : ∀ μ : V, IsReg μ → δ ⊆ μ → IsOmegaStronglyMeasurable μ :=
    (theorem3_8 hδ).resolve_right fun hnone => hnone κ hκ hδκ hm
  obtain ⟨μ, hδμ, hμ, hn⟩ := hH δ hδ.1.1.1
  exact hn (hall μ hμ (hμ.1.1.1 δ hδμ))

end ZFC

end BerkeleyCanonical
