module

public import Woodin2019.Section1.ExtendersWellFounded

/-!
# The ultrapower of the universe by the extender of a set embedding (Section 1.4)

Let `π : V_{γ+1} → V_{γ'+1}` be an elementary embedding, where `γ > ω` is a limit ordinal. The sets
`{X ⊆ V_γ | a ∈ π(X)}`, for `a ∈ V_{γ'}`, form an extender.

* `isWFExt_of_setEmb`: `π` preserves the well-founded relations on `V_γ`, since all subsets of `V_{γ'}` belong
  to `V_{γ'+1}`. So the ultrapower of the universe by the extender is well-founded.
* `exists_isEmbedding_of_setEmb`: there is an elementary embedding `j : V → M` in a transitive class `M`
  with `V_{γ'} ⊆ M`, `j(x) = π(x)` for all `x ∈ V_γ`, and `M = {j(f)(a) | a ∈ V_{γ'}}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {π γ γ' : V}

/-- An elementary embedding `π : V_{γ+1} → V_{γ'+1}` sends `V_γ`, the largest element of its domain, to
`V_{γ'}`. -/
theorem lc_setEmb_map_Vs (hγ : IsOrd γ) (hγ' : IsOrd γ') (hπ : SetEmb π (Vs (succ γ)) (Vs (succ γ'))) :
    app π (Vs γ) = Vs γ' := by
  have hS : Vs γ ∈ Vs (succ γ) := by rw [Vs_succ hγ]; exact mem_power.2 (Subset.refl _)
  have h1 := (hπ.all_d0_iff (isTrans_Vs hγ.succ) (isTrans_Vs hγ'.succ)
    (P := fun _ c x => ∀ y, y ∈ x → y ∈ c 0) (by simp only [Fin.init]; prove_d0) ![Vs γ]
      fun i => by fin_cases i; exact hS).2 fun x hx => by rw [Vs_succ hγ] at hx; exact mem_power.1 hx
  have h2 := hπ.func.app_mem hS
  rw [Vs_succ hγ'] at h1 h2
  exact Subset.antisymm (mem_power.1 h2) (h1 _ (mem_power.2 (Subset.refl _)))

/-- An elementary embedding `π : V_{γ+1} → V_{γ'+1}` preserves the well-founded relations on `V_γ`. That a
relation on `V_γ` is well-founded is a bounded property of the relation, `V_γ` and the set of all subsets of
`V_γ`. -/
theorem isWFExt_of_setEmb (hγ : IsLim γ) (hγ' : IsLim γ') (hω : omega ∈ γ)
    (hπ : SetEmb π (Vs (succ γ)) (Vs (succ γ'))) : IsWFExt π γ (Vs (succ γ)) (Vs (succ γ')) := by
  have hT := isTrans_Vs hγ.1.succ
  have hN := isTrans_Vs hγ'.1.succ
  have hsub : ∀ X, X ⊆ Vs γ → X ∈ Vs (succ γ) := fun X hX => by rw [Vs_succ hγ.1]; exact mem_power.2 hX
  refine ⟨hγ, hω, hT, hN, hsub, hπ, fun R hR hwf B hB hne => ?_⟩
  refine (hπ.all_d0_iff hT hN (P := fun _ c B => (∀ x, x ∈ B → x ∈ c 0) → (∃ x, x ∈ B ∧ x ∈ B) →
    ∃ x, x ∈ B ∧ ∀ y, y ∈ B → opair y x ∉ c 1) (by simp only [Fin.init]; prove_d0) ![Vs γ, R]
    fun i => by fin_cases i <;> [exact hsub _ (Subset.refl _); exact hsub _ hR]).2
    (fun B _ hB hne => hwf B hB (hne.imp fun _ h => h.1)) B ?_ hB (hne.imp fun _ h => ⟨h, h⟩)
  rw [Vs_succ hγ'.1]
  exact mem_power.2 (lc_setEmb_map_Vs hγ.1 hγ'.1 hπ ▸ hB)

/-- **The ultrapower by the extender of a set embedding.** Let `π : V_{γ+1} → V_{γ'+1}` be an elementary
embedding, where `γ > ω` and `γ'` are limit ordinals. Then there is an elementary embedding `j : V → M`
in a transitive class `M` such that `j` agrees with `π` on `V_γ`, `V_{γ'} ⊆ M`, and every element of `M`
is `j(f)(a)` for a function `f` on `V_γ` and an element `a` of `V_{γ'}`. -/
theorem exists_isEmbedding_of_setEmb (hγ : IsLim γ) (hγ' : IsLim γ') (hω : omega ∈ γ)
    (hπ : SetEmb π (Vs (succ γ)) (Vs (succ γ'))) : ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧
      (∀ x, x ∈ Vs γ → j x = app π x) ∧ (∀ x, x ∈ Vs γ' → M x) ∧
        ∀ y, M y → ∃ f a, IsFn f (Vs γ) ∧ a ∈ Vs γ' ∧ y = app (j f) a := by
  obtain ⟨j, M, hj, h1, -, h2, h3⟩ := (isWFExt_of_setEmb hγ hγ' hω hπ).exists_isEmbedding
  rw [lc_setEmb_map_Vs hγ.1 hγ'.1 hπ] at h2 h3
  exact ⟨j, M, hj, h1, h2, h3⟩

end Woodin2019
