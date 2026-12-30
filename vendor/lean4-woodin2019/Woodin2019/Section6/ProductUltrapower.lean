module

public import Woodin2019.Section6.ProductSequence
public import Woodin2019.Section1.LargeCardinalsMeasurable

/-!
# Ultrapowers in distributive extensions

Let `V[G]` be a generic extension by a forcing notion that is distributive for `κ`, and let `U` be a
normal ultrafilter on `κ` in `V`.

* `Generic.isReg_chk_of_distr`, `Generic.isNormalUF_chk`: in `V[G]`, `κ` is regular and `U` is a normal ultrafilter on
  `κ`.
* `Generic.ae_chk`: a property that is absolute between `V` and `V[G]` holds at almost all `α < κ` in
  `V` exactly if it does in `V[G]`.
* `cl_subset_cl`: the inclusion of elements of the ultrapower.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

section Ult

variable {U κ f g : V} (hU : IsCompleteUltrafilter U κ)

include hU

theorem cl_subset_cl (hf : IsFn f κ) (hg : IsFn g κ) :
    cl U κ f ⊆ cl U κ g ↔ AE U κ fun α => app f α ⊆ app g α := by
  constructor
  · intro h
    by_contra h1
    obtain ⟨k, hk, h2, h3⟩ := exists_memU_not_memU hU ((hU.ae_not (P := fun α => app f α ⊆ app g α)).2 h1)
    exact h3 ((cl_mem_cl_iff hU hg hk).1 (h _ ((cl_mem_cl_iff hU hf hk).2 h2)))
  · intro h z hz
    obtain ⟨k, hk, h1, rfl⟩ := (mem_cl hU hf).1 hz
    exact (cl_mem_cl_iff hU hg hk).2 (hU.ae_mono (hU.ae_and (P := fun α => app f α ⊆ app g α)
      (Q := fun α => app k α ∈ app f α) h h1) fun α _ h => h.1 _ h.2)

/-- The ultrapower is closed under intersections. -/
theorem ult_inter {x y : V} (hx : Ult U κ x) (hy : Ult U κ y) : Ult U κ (x ∩ y) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  have hl : ∀ α, α ∈ κ → app (lam κ fun α => app f α ∩ app g α) α = app f α ∩ app g α :=
    fun α hα => app_lam hα
  have h1 : IsFn (lam κ fun α => app f α ∩ app g α) κ := isFn_lam _
  refine ⟨_, h1, ext fun z => ?_⟩
  rw [mem_inter]
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨k, hk, h2, rfl⟩ := (mem_cl hU hf).1 hz
    have h3 := (cl_mem_cl_iff hU hg hk).1 hz'
    exact (cl_mem_cl_iff hU h1 hk).2 (hU.ae_mono (hU.ae_and (P := fun α => app k α ∈ app f α)
      (Q := fun α => app k α ∈ app g α) h2 h3) fun α hα h => hl α hα ▸ mem_inter.2 h)
  · intro hz
    obtain ⟨k, hk, h2, rfl⟩ := (mem_cl hU h1).1 hz
    have h3 : AE U κ fun α => app k α ∈ app f α ∧ app k α ∈ app g α :=
      hU.ae_mono (P := fun α => app k α ∈ app (lam κ fun α => app f α ∩ app g α) α) h2
        fun α hα h => mem_inter.1 (hl α hα ▸ h)
    exact ⟨(cl_mem_cl_iff hU hf hk).2 (hU.ae_mono h3 fun _ _ h => h.1),
      (cl_mem_cl_iff hU hg hk).2 (hU.ae_mono h3 fun _ _ h => h.2)⟩

end Ult

variable {ℙ : ForcingNotion V} (G : Generic ℙ) {U κ : V}

/-- A property that is absolute between `V` and `V[G]` holds almost everywhere in `V` exactly if it
does in `V[G]`. -/
theorem _root_.SetModel.Generic.ae_chk {P : V → Prop} {P' : G.Ext → Prop}
    (h : ∀ α, α ∈ κ → (P' (G.chkEmb α) ↔ P α))
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hP' : DP fun c : Fin 1 → G.Ext => P' (c 0) := by prove_def) :
    AE (G.chkEmb U) (G.chkEmb κ) P' ↔ AE U κ P := by
  unfold AE
  rw [← G.chkEmb.map_sep (x := κ) (P := P) (P' := P') h hP hP', G.chkEmb.mem_iff]

/-- A regular cardinal `κ` is regular in an extension by a forcing notion that is distributive for
`κ`. -/
theorem _root_.SetModel.Generic.isReg_chk_of_distr (hκ : IsReg κ) (hc : IsDistr ℙ.P ℙ.R κ) :
    IsReg (G.chkEmb κ) := by
  refine ⟨G.chkEmb.isLim_iff.2 hκ.1, fun α hα f hf => ?_⟩
  obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
  obtain ⟨f₀, hf₀, rfl⟩ := G.exists_eq_chk_of_distr
    (hc.mono ℙ.isPoset (leC_of_subset (hκ.1.1.1 α hα'))) hf
  obtain ⟨β, hβ, h⟩ := hκ.2 α hα' f₀ hf₀
  refine ⟨G.chkEmb β, G.chkEmb.mem_iff.2 hβ, fun ξ hξ => ?_⟩
  obtain ⟨ξ, hξ', rfl⟩ := G.chkEmb.mem_map.1 hξ
  exact G.chkEmb.map_app f₀ ξ ▸ G.chkEmb.mem_iff.2 (h ξ hξ')

/-- A normal ultrafilter on `κ` is a normal ultrafilter in an extension by a forcing notion that is
distributive for `κ`. -/
theorem _root_.SetModel.Generic.isNormalUF_chk (hc : IsDistr ℙ.P ℙ.R κ) (hU : IsNormalUF U κ) :
    IsNormalUF (G.chkEmb U) (G.chkEmb κ) := by
  obtain ⟨hUF, hu, hn⟩ := hU
  refine ⟨⟨fun A hA => ?_, fun h => ?_, fun A B hA hB => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_⟩,
    fun α hα => ?_, fun f hf h => ?_⟩
  · obtain ⟨A, hA', rfl⟩ := G.chkEmb.mem_map.1 hA
    exact G.chkEmb.subset_iff.2 (hUF.subset A hA')
  · rw [← G.chkEmb.map_empty, G.chkEmb.mem_iff] at h
    exact hUF.empty_notMem h
  · obtain ⟨A, hA', rfl⟩ := G.chkEmb.mem_map.1 hA
    obtain ⟨B, hB', rfl⟩ := G.chkEmb.mem_map.1 hB
    rw [← G.chkEmb.map_inter]
    exact G.chkEmb.mem_iff.2 (hUF.inter A B hA' hB')
  · obtain ⟨A, hA', rfl⟩ := G.chkEmb.mem_map.1 hA
    obtain ⟨B, hB', rfl⟩ := G.exists_eq_chk_subset hc hB
    exact G.chkEmb.mem_iff.2 (hUF.mono A B hA' (G.chkEmb.subset_iff.1 hAB) hB')
  · obtain ⟨A, hA', rfl⟩ := G.exists_eq_chk_subset hc hA
    rw [← G.chkEmb.map_sdiff, G.chkEmb.mem_iff, G.chkEmb.mem_iff]
    exact hUF.ultra A hA'
  · obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    exact (G.ae_chk (P := fun β => α ∈ β) fun β _ => G.chkEmb.mem_iff).2 (hu α hα')
  · obtain ⟨f, hf', rfl⟩ := G.exists_eq_chk_of_distr hc hf
    obtain ⟨α₀, hα₀, h1⟩ := hn f hf' ((G.ae_chk (P := fun α => app f α ∈ α) fun α _ => by
      rw [show app (G.val (chk f)) (G.chkEmb α) = G.chkEmb (app f α) from (G.chkEmb.map_app f α).symm]
      exact G.chkEmb.mem_iff).1 h)
    refine ⟨G.chkEmb α₀, G.chkEmb.mem_iff.2 hα₀, (G.ae_chk (P := fun α => app f α = α₀)
      fun α _ => ?_).2 h1⟩
    rw [show app (G.val (chk f)) (G.chkEmb α) = G.chkEmb (app f α) from (G.chkEmb.map_app f α).symm]
    exact ⟨fun h => G.chkEmb.inj h, fun h => congrArg _ h⟩

end Woodin2019
