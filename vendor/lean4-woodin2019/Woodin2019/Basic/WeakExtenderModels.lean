module

public import Woodin2019.DefsUltimateL
public import SetModel.SetTheory.InnerMeasures

/-!
# Weak extender models and supercompact cardinals

A weak extender model for the supercompactness of `δ` satisfies that `δ` is supercompact
(`IsWeakExtenderModel.isSupercompact`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Woodin2019

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- A weak extender model for the supercompactness of `δ` satisfies that `δ` is supercompact. -/
theorem IsWeakExtenderModel.isSupercompact (h : IsWeakExtenderModel N δ) :
    haveI := h.zfc
    IsSupercompact (⟨δ, h.ord δ h.supercompact.1⟩ : classSub N) := by
  have := h.zfc
  have hδ := h.supercompact
  let e := classEmb h.trans
  let d : classSub N := ⟨δ, h.ord δ hδ.1⟩
  have hd : IsOrd d := e.isOrd_iff.1 hδ.1
  have hc : IsCard (e d) := hδ.isCard
  have hω : omega ∈ d := e.mem_iff.1 (by rw [e.map_omega]; exact hδ.2.1)
  -- the ordinals above `δ`
  have key : ∀ l : classSub N, IsOrd l → d ∈ l → ∃ D, IsNormalMeasure D d l := fun l hl hdl => by
    obtain ⟨U, hU, hP, hUN⟩ := h.exists_measure l (e.isOrd_iff.2 hl) (e.mem_iff.2 hdl)
    have hN : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => N (f c) := fun hf => DP.comp₁ h.definable hf
    have hPk : e (Pk d l) = sep (Pk δ l) N := e.eq_of fun u => by
      rw [mem_sep]
      constructor
      · rintro ⟨hu, hu'⟩
        exact ⟨⟨u, hu'⟩, (e.mem_Pk_iff (s := ⟨u, hu'⟩) hl hc).1 hu, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(e.mem_Pk_iff hl hc).2 hw, w.2⟩
    refine ⟨⟨_, hUN⟩, e.isNormalMeasure_trace hl hc hω hU (hPk ▸ hP) fun A => ?_⟩
    rw [← e.mem_iff]
    change (A : V) ∈ sep U N ↔ _
    rw [mem_sep]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨fun s hs => (e.mem_Pk_iff hl hc).1 (hU.subset _ h1 _ (e.mem_iff.2 hs)), h1⟩
    · rintro ⟨-, h1⟩; exact ⟨h1, A.2⟩
  refine ⟨hd, hω, fun l hl hdl => ?_⟩
  rcases (hd.subset_iff hl).1 hdl with h1 | h1
  · exact key l hl h1
  · subst h1
    obtain ⟨D, hD⟩ := key (succ d) hd.succ (mem_succ.2 (.inr rfl))
    exact hD.proj hω fun z hz => mem_succ.2 (.inl hz)

end Woodin2019
