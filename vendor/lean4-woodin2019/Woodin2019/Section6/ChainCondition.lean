module

public import Woodin2019.Section6.ChainConditionSplit

/-!
# Extensions that satisfy a chain condition

* `text6_3_pre`: if `V = N[G]` for a forcing notion that is `δ`-cc in `V`, then `N` has the `δ`-cover
  property and the `δ`-approximation property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- **Text before Definition 6.3** (`txt:6.3-pre`). Let `δ` be an uncountable regular cardinal and let
`V = N[G]` for an `N`-generic filter `G` on the forcing notion `(P, R)` of `N`, which is `δ`-cc in
`V`. Then `N` has the `δ`-cover property and the `δ`-approximation property.

The notes give no proof. Cover: a function in `N[G]` has less than `δ` possible values at each
argument (`IsCC.exists_cover`). Approximation: if the pieces of size less than `δ` of a set `X ⊆ N`
are in `N` and `X` is not in `N`, then a maximal antichain in the set of the conditions that force a
wrong statement on `X` has size at least `δ` in `V` (`not_isCC_of_new`). -/
theorem text6_3_pre (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) {P R g : V}
    (h : IsForcingExt N P R g) (hcc : IsCCIn (fun _ => True) P R δ) :
    HasCover N δ ∧ HasApprox N δ := by
  have := hN.zfc
  have hccV : IsCC P R δ := isCCIn_univ.1 hcc
  -- an antichain of `N` is an antichain of `V`, and `δ` is a cardinal of `V`
  have hccN : IsCCIn N P R δ := fun A hA hAP hAC =>
    (hN.sizeLtIn_iff_sizeLt hA hδ.isCard).2 (hccV A ⟨hAP, hAC⟩)
  have hδN : IsRegIn N δ := ⟨hδ.1, fun α hα f _ hf => hδ.2 α hα f hf⟩
  have hcov : HasCover N δ := (h.hasUniformCover hN hδN hω hccN).hasCover hN
  refine ⟨hcov, fun X hX happ => ?_⟩
  by_contra hXN
  let D := h.genData hN
  obtain ⟨B, hB, hXB⟩ := hN.exists_superset hX
  let B : classSub N := ⟨B, hB⟩
  obtain ⟨X, rfl⟩ := h.exists_emb hN X
  obtain ⟨d, hd⟩ := h.exists_emb hN δ
  have hBe : D.emb (D.filter.chkEmb B) = B := D.emb_chk B
  refine not_isCC_of_new (G := D.filter) (δ := d) (B := B) (X := X) ?_ ?_ ?_ ?_
  · rw [← D.emb.subset_iff, hBe]; exact hXB
  · rintro Y rfl
    exact hXN (by rw [D.emb_chk Y]; exact Y.property)
  · intro Y hY hYd
    have hY' : D.emb Y ⊆ B := by rw [← hBe]; exact D.emb.subset_iff.2 hY
    obtain ⟨τ, hτ, h1, h2⟩ := hcov (D.emb Y) (fun x hx => hN.trans _ _ hB (hY' x hx))
      (by rw [hd]; exact (h.full hN).sizeLt_iff.2 hYd)
    let τ : classSub N := ⟨τ, hτ⟩
    have hτe : D.emb (D.filter.chkEmb τ) = τ := D.emb_chk τ
    let t : classSub N := ⟨_, happ τ hτ h2⟩
    have hte : D.emb (D.filter.chkEmb t) = t := D.emb_chk t
    refine ⟨τ, t, ?_, ?_⟩
    · rw [← D.emb.subset_iff, hτe]; exact h1
    · apply D.emb.inj
      rw [D.emb.map_inter, hτe, hte]
  · rw [← (h.full hN).isCC_iff, ← hd, D.emb_chk, D.emb_chk]; exact hccV

end Woodin2019
