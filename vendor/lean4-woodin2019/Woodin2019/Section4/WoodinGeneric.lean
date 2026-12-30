module

public import Woodin2019.Section4.StrongCardinals
public import SetModel.HODWoodin.BoundedWoodin
public import SetModel.Forcing.SmallForcing

/-!
# Woodin cardinals in generic extensions

Small forcing preserves Woodin cardinals. The embeddings of a Woodin cardinal lift to the generic extension
(`Generic.hasStrongEmb_chk`), as elementary embeddings for the formulas of the language. The ultrapower of
the universe by the extender of such an embedding gives an elementary embedding of the universe, and its
restrictions to sets are elementary in the sense of the model.

* `StrongEmb.exists_isEmbedding`: a strong embedding of a set gives a strong embedding of the universe.
* `isWoodin_iff_hasStrongEmb`: the two definitions of Woodin cardinals are equivalent.
* `ld_isWoodin_chk`, `ld_manyWoodin_ext`: Woodin cardinals in a generic extension.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {A δ κ l μ N i : V}

/-- A strong embedding with critical point `κ` gives an elementary embedding `j` of the universe with the same
critical point and the same strength: `l < j(κ)`, `V_l ⊆ j(V_κ)` and `j(A ∩ V_κ) ∩ V_l = A ∩ V_l`. It is the
ultrapower embedding of the extender `{X ⊆ V_κ | a ∈ i(X)}`, for `a ∈ i(V_κ)`. -/
theorem _root_.SetModel.StrongEmb.exists_isEmbedding (h : StrongEmb A κ l μ N i) :
    ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧ IsCritP j κ ∧ l ∈ j κ ∧ Vs l ⊆ j (Vs κ) ∧
      j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l := by
  have hκ : IsOrd κ := h.lim.1
  have hκV : κ ⊆ Vs κ := ord_subset_Vs hκ
  have h0 : ∀ {x}, x ∈ Vs κ → app i x ∈ N := fun hx => h.emb.func.app_mem (h.mem_of_mem hx)
  have h1 : IsCritEmb i κ μ N := ⟨hκ, h.omega_mem, h.card.1.1.1, h.card.1.isCard.2 κ h.κ_mem, h.trans, h.emb,
    h.crit, fun x hx => h.app_eq_self hx ▸ h0 hx⟩
  obtain ⟨j, M, hj, hj1, hj2, -, -⟩ := h1.isWFExt.exists_isEmbedding
  have h2 : l ∈ j κ := (hj2 κ hκV l (h1.emb.subset h1.transθ h1.trans h1.mem h1.Vs_mem hκV l h.l_mem)).2 h.l_mem
  have h3 : κ ∈ j κ :=
    (hj2 κ hκV κ (h1.emb.subset h1.transθ h1.trans h1.mem h1.Vs_mem hκV κ h.crit.2)).2 h.crit.2
  refine ⟨j, M, hj, ⟨hκ, fun α hα => (hj1 α (hκV α hα)).trans (h1.crit.1 α hα), fun h5 => ?_⟩, h2, fun x hx =>
    (hj2 _ (Subset.refl _) x (h.Vs_sub x hx)).2 (h.Vs_sub x hx), SetModel.ext fun x => ?_⟩
  · rw [h5] at h3
    exact mem_irrefl κ h3
  · rw [← h.agree, mem_inter, mem_inter]
    exact and_congr_left fun hx => hj2 _ (fun z hz => (mem_inter.1 hz).2) x (h.Vs_sub x hx)

/-- **The definitions of Woodin cardinals.** A cardinal with the strong embeddings of `HasStrongEmb` is a
Woodin cardinal. -/
theorem isWoodin_iff_hasStrongEmb : IsWoodin δ ↔ HasStrongEmb δ := by
  refine ⟨IsWoodin.hasStrongEmb, fun h => ⟨h.1, fun A _ => ?_⟩⟩
  have hlδ : IsLim δ := h.1.1.1
  obtain ⟨κ, hκδ, hωκ, h1⟩ := h.2 A omega h.1.2.1
  have hκO : IsOrd κ := hlδ.1.mem hκδ
  have hω : omega ⊆ κ := hκO.1 _ hωκ
  obtain ⟨θ, hθδ, hθ, hκθ, hθκ⟩ := h.1.exists_succCard hκδ hω
  have hθO : IsOrd θ := hθ.isOrd
  have hordV : ∀ {α : V}, α ∈ θ → α ∈ Vs θ := fun hα =>
    (ord_mem_Vs_iff hθO (hθO.mem hα)).2 hα
  refine ⟨κ, hκδ, fun l hl => ?_⟩
  obtain ⟨μ, N, i, h2⟩ := h1 l hl
  obtain ⟨j, M, hj, hc, h3, h4, h5⟩ := h2.exists_isEmbedding
  have hjd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  have hjθ : IsOrd (j θ) := hj.isOrd_iff.2 hθO
  have hVκ : Vs κ ∈ Vs θ := Vs_mem_Vs_of_mem hκθ
  have hsub : ∀ {X}, X ⊆ Vs κ → X ∈ Vs θ := fun hX => mem_Vs'.2 ⟨κ, hκθ, hX⟩
  refine ⟨θ, hθδ, hθκ, j (Vs θ), lam (Vs θ) j, fun x hx y hy => ?_, hj.isElemEmb_lam _,
    ⟨fun α hα => ?_, ?_⟩, ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := (hj.mem_map_Vs hθO).1 hx
    exact (hj.mem_map_Vs hθO).2 ⟨hj.trans _ _ h3 hy, isTrans_Vs hjθ x h4 y hy⟩
  · rw [app_lam (hordV (hθO.trans hα hκθ)) (hjd (.var 0))]
    exact hc.2.1 α hα
  · rw [app_lam (hordV hκθ) (hjd (.var 0))]
    exact hj.lc_crit_mem hc
  · rw [app_lam (hordV hκθ) (hjd (.var 0))]
    exact h3
  · obtain ⟨h6, h7⟩ := (hj.mem_map_Vs hκO).1 (h4 x hx)
    exact (hj.mem_map_Vs hθO).2 ⟨h6, isTrans_Vs hjθ _ (Vs_mem_Vs_of_mem (hj.mem_iff.2 hκθ)) x h7⟩
  · rw [app_lam (hsub fun z hz => (mem_inter.1 hz).2) (hjd (.var 0))]
    exact h5

/-- **Small forcing preserves Woodin cardinals.** -/
theorem ld_isWoodin_chk {ℙ : ForcingNotion V} (G : Generic ℙ) (hδ : IsWoodin δ) (hP : ℙ.P ∈ Vs δ)
    (hR : ℙ.R ∈ Vs δ) : IsWoodin (G.chkEmb δ) :=
  isWoodin_iff_hasStrongEmb.2 (G.hasStrongEmb_chk hδ.hasStrongEmb hP hR)

/-- A generic extension of a model with a proper class of Woodin cardinals has a proper class of Woodin
cardinals. -/
theorem ld_manyWoodin_ext (hW : ManyWoodin V) {ℙ : ForcingNotion V} (G : Generic ℙ) : ManyWoodin G.Ext := by
  intro α hα
  obtain ⟨α, rfl⟩ := G.exists_eq_chk_of_isOrd hα
  have hα := G.chkEmb.isOrd_iff.1 hα
  -- an ordinal above `α` and above the ranks of the forcing notion and of its ordering
  have hβ : IsOrd (α ∪ rk (opair ℙ.P ℙ.R)) := hα.union (isOrd_rk _)
  obtain ⟨δ, h1, hδ⟩ := hW _ hβ
  have hδO : IsOrd δ := hδ.1.1.1.1
  have h2 : opair ℙ.P ℙ.R ∈ Vs δ := (mem_Vs hδO).2
    ((isOrd_rk _).mem_of_subset_of_mem hδO (fun z hz => mem_union.2 (.inr hz)) h1)
  obtain ⟨hP, hR⟩ := (isTrans_Vs hδO).of_opair_mem h2
  exact ⟨G.chkEmb δ, G.chkEmb.mem_iff.2 (hα.mem_of_subset_of_mem hδO (fun z hz => mem_union.2 (.inl hz)) h1),
    ld_isWoodin_chk G hδ hP hR⟩

end Woodin2019
