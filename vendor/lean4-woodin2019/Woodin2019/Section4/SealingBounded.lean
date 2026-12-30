module

public import SetModel.HODWoodin.BoundedWoodin
public import SetModel.SetTheory.BethFixed
public import SetModel.SetTheory.LevyLevels

/-!
# Woodin cardinals in the levels of the universe

The models and the embeddings that show that `δ` is a Woodin cardinal can be found in `V_δ`, by the
theorem of Lévy on the reflection of `Σ₁` formulas at regular cardinals. So a Woodin cardinal below a
limit ordinal `θ` is a Woodin cardinal in every model with the same subsets of the sets of `V_θ`.

* `se_isWoodinB`: a Woodin cardinal has bounded witnesses.
* `se_isWoodin_of_full`: Woodin cardinals pass to full inner models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

/-- The pair `x = (N, j)` consists of a transitive set and an elementary embedding `j : X → N` that is
`l`-strong for `A`. Here `X = V_θ`, `v = V_l`, `a = A ∩ V_κ` and `b = A ∩ V_l`. -/
def Se_Wit {V : Type u} [L.Structure V] [IsZF V] (X κ l v a b x : V) : Prop :=
  ∃ N, ∃ j, x = opair N j ∧ IsTrans N ∧ IsElemEmb j X N ∧ ((∀ α, α ∈ κ → app j α = α) ∧ κ ∈ app j κ) ∧
    l ∈ app j κ ∧ v ⊆ N ∧ ∀ z, z ∈ v → (z ∈ app j a ↔ z ∈ b)

theorem se_s1_wit : S1.{u} fun A (c : Fin 7 → A) =>
    Se_Wit (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  have h : D1.{u} fun A (c : Fin 9 → A) => c 6 = opair (c 7) (c 8) ∧ IsTrans (c 7) ∧
      (IsFunc (c 8) (c 0) (c 7) ∧ ∀ d, d ∈ Vs (omega : A) → ∀ s, s ∈ FinSeq (c 0) →
        (s ∈ Sat (c 0) d ↔ SetModel.cmp (c 8) s ∈ Sat (c 7) d)) ∧
      ((∀ α, α ∈ c 1 → app (c 8) α = α) ∧ c 1 ∈ app (c 8) (c 1)) ∧
      c 2 ∈ app (c 8) (c 1) ∧ c 3 ⊆ c 7 ∧ ∀ z, z ∈ c 3 → (z ∈ app (c 8) (c 4) ↔ z ∈ c 5) := by
    unfold SetModel.cmp
    prove_s1
  exact S1.ex (S1.ex h.pos)

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Bounded witnesses.** The models and the embeddings that show that `δ` is a Woodin cardinal can be
found in `V_δ`. This is the reflection of `Σ₁` formulas at a regular cardinal between `θ`, `l` and
`δ`. -/
theorem se_isWoodinB [Countable V] {δ : V} (hδ : IsWoodin δ) : IsWoodinB δ := by
  have hl : IsLim δ := hδ.1.1.1
  refine ⟨hδ.1, fun A hA => ?_⟩
  obtain ⟨κ, hκ, h1⟩ := hδ.2 A hA
  refine ⟨κ, hκ, fun l hlδ => ?_⟩
  obtain ⟨θ, hθ, h2, N, j, h3, h4, h5, h6, h7, h8⟩ := h1 l hlδ
  refine ⟨θ, hθ, h2, ?_⟩
  obtain ⟨φ, hφ, h9⟩ := se_s1_wit.{u}
  -- a level that contains the parameters
  let w : Fin 6 → V := ![Vs θ, κ, l, Vs l, A ∩ Vs κ, A ∩ Vs l]
  have hw : ∀ i, w i ∈ Vs δ := by
    have h : ∀ {ξ}, ξ ∈ δ → A ∩ Vs ξ ∈ Vs δ := fun hξ =>
      isTrans_mem_Vs hl (fun z hz => (mem_inter.1 hz).2) (Vs_mem_Vs hl hξ)
    refine Fin.forall_fin_succ.2 ⟨Vs_mem_Vs hl hθ, Fin.forall_fin_succ.2 ⟨ord_mem_Vs hl hκ,
      Fin.forall_fin_succ.2 ⟨ord_mem_Vs hl hlδ, Fin.forall_fin_succ.2 ⟨Vs_mem_Vs hl hlδ,
      Fin.forall_fin_succ.2 ⟨h hκ, Fin.forall_fin_succ.2 ⟨h hlδ, fun i => i.elim0⟩⟩⟩⟩⟩⟩
  obtain ⟨α, hα, hwα⟩ := exists_common_stage hl w hw
  have hsm : SmallCard δ := hδ.1.smallCard
  have h0 : ∀ z, z ∈ Vs l → (z ∈ app j (A ∩ Vs κ) ↔ z ∈ A ∩ Vs l) := fun z hz => by
    rw [← h8, mem_inter]
    exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
  have h10 : Se_Wit (Vs θ) κ l (Vs l) (A ∩ Vs κ) (A ∩ Vs l) (opair N j) :=
    ⟨N, j, rfl, h3, h4, h5, h6, h7, h0⟩
  obtain ⟨x, hx, h10⟩ := exists_mem_Vs_of_sigma1 hsm (isTrans_Vs (hl.1.mem hα)) (hδ.1.sizeLt_Vs hα)
    hφ hwα ⟨opair N j, (h9 ⟨V⟩ (Fin.snoc w (opair N j))).1 h10⟩
  have h10 : Se_Wit (Vs θ) κ l (Vs l) (A ∩ Vs κ) (A ∩ Vs l) x := (h9 ⟨V⟩ (Fin.snoc w x)).2 h10
  obtain ⟨N', j', rfl, h12, h13, h14, h15, h16, h17⟩ := h10
  have hT := isTrans_Vs hl.1
  have h18 : upair N' j' ∈ Vs δ := hT _ hx _ (by simp [opair])
  refine ⟨N', hT _ h18 _ (by simp), j', hT _ h18 _ (by simp), h12, h13, h14, h15, h16, ext fun z => ?_⟩
  rw [mem_inter]
  exact ⟨fun h => (h17 z h.2).1 h.1, fun h => ⟨(h17 z (mem_inter.1 h).2).2 h, (mem_inter.1 h).2⟩⟩

/-- **Woodin cardinals in inner models.** Let `W` be a model of ZFC with a full end embedding in `V`, for
example a level `V_μ` with `μ` inaccessible. If the image of `δ` is a Woodin cardinal in `V`, then `δ` is a
Woodin cardinal in `W`. -/
theorem se_isWoodin_of_full [Countable V] {W : Type v} [L.Structure W] [IsZF W] {e : EndEmb W V}
    (he : e.Full) {δ : W} (h : IsWoodin (e δ)) : IsWoodin δ := by
  have hO : IsOrd δ := e.isOrd_iff.1 h.1.1.1.1
  obtain ⟨θ, hθ, h1, -⟩ := exists_add_omega hO
  exact (((he.fullOn (Vs θ)).isWoodinB_iff hθ h1).1 (se_isWoodinB h)).isWoodin

end Woodin2019
