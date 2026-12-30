module

public import Woodin2019.Section6.ImageModel
public import Woodin2019.Section1.ExtendersBasic

/-!
# The space of an extender

Let `E` be an extender with the ultrapower embedding `j_E : V → M_E` and the critical point `κ_E`. The
notes attach to `E` the cardinal `ι_E` that bounds the domains of the functions in the representation of
`M_E`.

* `extSpace j M`: the cardinal `ι_E`, for `j = j_E` and `M = M_E`.
* `IsUltExt.extSpace_spec`: its defining property.
* `IsUltExt.crit_subset_extSpace`: `κ_E ≤ ι_E`.
* `IsUltExt.crit_eq_extSpace_iff`: `κ_E = ι_E` if and only if every element of `M_E` is `j_E(f)(s)` for
  a finite set `s ⊆ j_E(κ_E)`.
* `IsUltExt.crit_mem_extSpace_printed`: the formula for `ι_E` that the notes print gives a cardinal
  greater than `κ_E`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V]

/-- The cardinal `ι_E`, for the ultrapower embedding `j = j_E : V → M_E = M` of an extender `E`: the
least cardinal `γ` with

`M_E = {j_E(f)(s) | f ∈ V, s ∈ [j_E(γ)]^{<ω}}`.

The notes print `s ∈ [γ]^{<ω}` in place of `s ∈ [j_E(γ)]^{<ω}`. The proof of Theorem 6.66 uses the
representation `j_E(N) = {j_E(f)(α) | f : ι_E → N, α < j_E(ι_E⁺)}`, in which `ι_E` bounds the domains of
the functions. With the printed formula `ι_E` is greater than `κ_E` for every extender `E`
(`IsUltExt.crit_mem_extSpace_printed`), and the hypothesis `κ_E = ι_E` of Lemma 6.55 never holds. -/
noncomputable def extSpace [IsZF V] (j : V → V) (M : V → Prop) : V :=
  lst fun γ => IsCard γ ∧ ∀ y, M y → ∃ f s, s ∈ fins (j γ) ∧ y = app (j f) s

variable [IsZFC V] {j : V → V} {M : V → Prop} {E η κ : V}

/-- The defining property of `ι_E`. -/
theorem IsUltExt.extSpace_spec (hU : IsUltExt (fun _ => True) E η j M) : IsCard (extSpace j M) ∧
    (∀ y, M y → ∃ f s, s ∈ fins (j (extSpace j M)) ∧ y = app (j f) s) ∧
      ∀ γ, γ ∈ extSpace j M → IsCard γ → ¬ ∀ y, M y → ∃ f s, s ∈ fins (j γ) ∧ y = app (j f) s := by
  have hj := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => hU.emb.lc_dt hf
  have hM := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => DP.comp₁ hU.def_M hf
  have hI := hU.isInnerModel isInnerModel_true
  obtain ⟨γ, hγ, hγm⟩ := exists_hartogs η
  have hηγ : η ⊆ γ := fun ξ hξ => (hγm ξ).2 ⟨hU.isOrd.mem hξ, leC_of_subset (hU.isOrd.1 ξ hξ)⟩
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := lst_spec (P := fun γ => IsCard γ ∧ ∀ y, M y → ∃ f s,
    s ∈ fins (j γ) ∧ y = app (j f) s) hγ.1 ⟨hγ, fun y hy => by
      obtain ⟨f, s, -, -, hs, rfl⟩ := hU.exists_rep y hy
      exact ⟨f, s, fins_mono (Subset.trans hηγ (hU.emb.subset_map isInnerModel_true hI hγ.1)) s hs, rfl⟩⟩
    (by prove_def)
  exact ⟨h1, h2, fun γ hγ hc h => h3 γ hγ ⟨hc, h⟩⟩

/-- If the critical point of `j_E` is at least `γ`, then some element of `M_E` is not of the form
`j_E(f)(s)` for a finite set `s ⊆ γ`. An element of this form is in the range of `j_E`, which omits
`κ_E`. -/
theorem IsUltExt.exists_not_rep (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ) {γ : V}
    (hγ : γ ⊆ κ) : ¬ ∀ y, M y → ∃ f s, s ∈ fins γ ∧ y = app (j f) s := fun h => by
  have hT := isInnerModel_true (V := V)
  have hI := hU.isInnerModel hT
  obtain ⟨f, s, hs, h1⟩ := h κ (hI.ord κ hκ.1)
  have h2 : j s = s := hU.emb.map_fins hT hI trivial hκ.2.1 (fins_mono hγ s hs)
  rw [← h2, ← hU.emb.map_app hT hI trivial trivial] at h1
  have h3 : IsOrd (app f s) := (hU.emb.isOrd_iff hT hI trivial).1 (h1 ▸ hκ.1)
  rcases h3.mem_or_subset hκ.1 with h4 | h4
  · rw [hκ.2.1 _ h4] at h1
    exact mem_irrefl κ (by rwa [← h1] at h4)
  · have h5 : κ ∈ j κ := (hU.emb.isEmbedding hI).lc_crit_mem hκ
    exact mem_irrefl κ (by
      have h6 := (hU.emb.subset_iff hT hI trivial trivial).2 h4 κ h5
      rwa [← h1] at h6)

/-- `κ_E ≤ ι_E`. -/
theorem IsUltExt.crit_subset_extSpace (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ) :
    κ ⊆ extSpace j M := by
  obtain ⟨h1, h2, -⟩ := hU.extSpace_spec
  rcases h1.1.mem_or_subset hκ.1 with h3 | h3
  · exact (hU.exists_not_rep hκ (hκ.1.1 _ h3) (by rwa [hκ.2.1 _ h3] at h2)).elim
  · exact h3

/-- `κ_E = ι_E` if and only if every element of `M_E` is `j_E(f)(s)` for a finite set `s ⊆ j_E(κ_E)`. -/
theorem IsUltExt.crit_eq_extSpace_iff (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ)
    (hc : IsCard κ) : κ = extSpace j M ↔ ∀ y, M y → ∃ f s, s ∈ fins (j κ) ∧ y = app (j f) s := by
  obtain ⟨h1, h2, h3⟩ := hU.extSpace_spec
  refine ⟨fun h => h ▸ h2, fun h => Subset.antisymm (hU.crit_subset_extSpace hκ) ?_⟩
  rcases hκ.1.mem_or_subset h1.1 with h4 | h4
  · exact (h3 κ h4 hc h).elim
  · exact h4

/-- The least cardinal `γ` with `M_E = {j_E(f)(s) | f ∈ V, s ∈ [γ]^{<ω}}`, which is the formula that the
notes print for `ι_E`, is greater than `κ_E`. -/
theorem IsUltExt.crit_mem_extSpace_printed (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ) :
    κ ∈ lst fun γ : V => IsCard γ ∧ ∀ y, M y → ∃ f s, s ∈ fins γ ∧ y = app (j f) s := by
  have hj := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => hU.emb.lc_dt hf
  have hM := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => DP.comp₁ hU.def_M hf
  obtain ⟨γ, hγ, hγm⟩ := exists_hartogs η
  have hηγ : η ⊆ γ := fun ξ hξ => (hγm ξ).2 ⟨hU.isOrd.mem hξ, leC_of_subset (hU.isOrd.1 ξ hξ)⟩
  obtain ⟨h0, ⟨-, h2⟩, -⟩ := lst_spec (P := fun γ : V => IsCard γ ∧ ∀ y, M y → ∃ f s,
    s ∈ fins γ ∧ y = app (j f) s) hγ.1 ⟨hγ, fun y hy => by
      obtain ⟨f, s, -, -, hs, rfl⟩ := hU.exists_rep y hy
      exact ⟨f, s, fins_mono hηγ s hs, rfl⟩⟩ (by prove_def)
  rcases hκ.1.mem_or_subset h0 with h3 | h3
  · exact h3
  · exact (hU.exists_not_rep hκ h3 h2).elim

end Woodin2019
