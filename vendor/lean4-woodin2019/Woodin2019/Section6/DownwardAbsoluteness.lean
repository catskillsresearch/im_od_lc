module

public import Woodin2019.Section6.ExtenderAbsoluteness
public import Woodin2019.Section1.ExtendersExtendible

/-!
# Large cardinals in inner models with cover and approximation

The consequences of Theorem 6.19 for large cardinals greater than `δ`. Let `N` have the `δ`-cover and
the `δ`-approximation property, let `j : V → M` have critical point greater than `δ`, and let `Λ` be a
strong limit cardinal with `V_{j(Λ)+1} ⊆ M`.

* `isStrongLimit_map`, `subset_cof_map`, `sizeLt_Vs_map`: `j(Λ)` is a strong limit cardinal of `V`, with
  the closure properties of `Λ`.
* `imCls_iff_of_mem_Vs`, `map_sep_Vs`: `j(N) ∩ V_{j(Λ)} = N ∩ V_{j(Λ)}`, and `j` maps `N ∩ V_α` to
  `N ∩ V_{j(α)}`, for `α < Λ`.
* `lam_sep_Vs_mem`: the restriction of `j` to `N ∩ V_α` belongs to `N`, for `α < Λ`.
* `theorem6_36`: extendible cardinals greater than `δ` are extendible in `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {δ κ Λ : V}

omit [IsZFC V] in
theorem Hc_subset_Vs [IsZF V] (γ : V) : Hc γ ⊆ Vs γ := fun _ h => (mem_sep (by prove_def)).1 h |>.1

/-- The image of `N ∩ X` under an elementary embedding `j` is `j(N) ∩ j(X)`. -/
theorem _root_.SetModel.IsEmbedding.map_sep (hj : IsEmbedding j M) (hN : IsInnerModel N) (X : V) :
    j (sep X N) = sep (j X) (imCls j N) := by
  have := hj.isZFC
  obtain ⟨θ, p, hθ⟩ := exists_inCls hN.definable
  have h1 := (hj.up_iff (P := fun A (c : Fin 3 → A) => ∀ x, x ∈ c 2 ↔ x ∈ c 1 ∧ inCls θ A (c 0) x)
    (by prove_up) ![p, X, sep X N]).2 fun x => (mem_sep hN.definable).trans
      (and_congr_right fun _ => hθ x)
  refine SetModel.ext fun x => ?_
  rw [mem_sep (isInnerModel_imCls hj hN).definable]
  constructor
  · intro hx
    have hxM := hj.trans _ _ (hj.mem _) hx
    have h2 := (h1 ⟨x, hxM⟩).1 (coe_mem_coe.1 hx)
    exact ⟨coe_mem_coe.2 h2.1, (imCls_iff hj hθ).2 ⟨hxM, h2.2⟩⟩
  · rintro ⟨hx, h2⟩
    obtain ⟨hxM, h2⟩ := (imCls_iff hj hθ).1 h2
    exact coe_mem_coe.2 ((h1 ⟨x, hxM⟩).2 ⟨coe_mem_coe.1 hx, h2⟩)

section Image

variable (hj : IsEmbedding j M) (hΛ : IsStrongLimit Λ) (hsm : ∀ β, β ∈ Λ → SizeLt (Vs β) Λ)
  (hMV : ∀ x, x ∈ Vs (succ (j Λ)) → M x)

include hj hΛ hsm hMV

/-- If `V_{j(Λ)+1} ⊆ M`, then `|V_β| < j(Λ)` for all `β < j(Λ)`. -/
theorem sizeLt_Vs_map {β : V} (hβ : β ∈ j Λ) : SizeLt (Vs β) (j Λ) := by
  have hM := hj.isInnerModel
  have := hj.isZFC
  have hO : IsOrd (j Λ) := hj.isOrd_iff.2 hΛ.1.1
  have h1 := (hj.up_iff (P := fun A (c : Fin 1 → A) => ∀ β, β ∈ c 0 → SizeLt (Vs β) (c 0))
    (by prove_up) ![Λ]).2 hsm ⟨β, hM.ord _ (hO.mem hβ)⟩ (coe_mem_coe.1 hβ)
  have h2 : ((Vs (⟨β, hM.ord _ (hO.mem hβ)⟩ : classSub M) : classSub M) : V) = Vs β := by
    have h3 : IsOrd (⟨β, hM.ord _ (hO.mem hβ)⟩ : classSub M) :=
      (classEmb hj.trans).isOrd_iff.1 (hO.mem hβ)
    refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have hxM := hj.trans _ _ (Subtype.property _) hx
      exact ((classEmb hj.trans).mem_Vs_iff (x := ⟨x, hxM⟩) h3).2 ((coe_mem_coe (x := ⟨x, hxM⟩)).1 hx)
    · have hxM := hMV x (Vs_mono (hO.mem hβ) hO.succ (fun z hz => mem_succ.2 (.inl (hO.trans hz hβ))) _ hx)
      exact (coe_mem_coe (x := ⟨x, hxM⟩)).2
        (((classEmb hj.trans).mem_Vs_iff (x := ⟨x, hxM⟩) h3).1 hx)
  obtain ⟨α, hα, f, -, hf⟩ := (sizeLtIn_iff hj.trans _ _).2 h1
  exact ⟨α, hα, f, h2 ▸ hf⟩

omit hsm in
/-- A function between subsets of `j(Λ)` belongs to `M`, if `V_{j(Λ)+1} ⊆ M`. -/
theorem rel_mem_of_Vs_map {a b f : V} (ha : a ⊆ j Λ) (hb : b ⊆ j Λ) (hf : f ⊆ prod a b) : M f := by
  have hO : IsOrd (j Λ) := hj.isOrd_iff.2 hΛ.1.1
  have := hj.isZFC
  have hL : IsLim (j Λ) := (classEmb hj.trans).isLim_iff.2
    ((hj.up_iff (P := fun A (c : Fin 1 → A) => IsLim (c 0)) (by prove_up) ![Λ]).2
      (hΛ.1.isLim hΛ.2.1))
  refine hMV f ((Vs_succ hO).symm ▸ mem_power.2 fun z hz => ?_)
  obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hf z hz)
  exact opair_mem_Vs hL (ord_mem_Vs hL (ha x hx)) (ord_mem_Vs hL (hb y hy))

/-- If `V_{j(Λ)+1} ⊆ M`, then `j(Λ)` is a strong limit cardinal. -/
theorem isStrongLimit_map : IsStrongLimit (j Λ) := by
  have hM := hj.isInnerModel
  have := hj.isZFC
  have hO : IsOrd (j Λ) := hj.isOrd_iff.2 hΛ.1.1
  have hL : IsLim (j Λ) := (classEmb hj.trans).isLim_iff.2
    ((hj.up_iff (P := fun A (c : Fin 1 → A) => IsLim (c 0)) (by prove_up) ![Λ]).2
      (hΛ.1.isLim hΛ.2.1))
  have h1 : IsCardIn M (j Λ) := (isCardIn_iff hj.trans (hj.toFun Λ)).2
    ((hj.up_iff (P := fun A (c : Fin 1 → A) => IsCard (c 0)) (by prove_up) ![Λ]).2 hΛ.1)
  refine ⟨⟨hO, fun α hα ⟨f, hf⟩ => h1.2 α hα ⟨f, rel_mem_of_Vs_map hj hΛ hMV (Subset.refl _)
    (hO.1 α hα) hf.1.1, hf⟩⟩, fun n hn => ?_, fun α hα => ?_⟩
  · exact Subset.trans hΛ.2.1 (hj.subset_map hΛ.1.1) n hn
  · refine SizeLt.mono (leC_of_subset fun x hx => ?_) (sizeLt_Vs_map hj hΛ hsm hMV (hL.2.2 α hα))
    exact (Vs_succ (hO.mem hα)).symm ▸ mem_power.2 (Subset.trans (mem_power.1 hx)
      (ord_subset_Vs (hO.mem hα)))

omit hsm in
/-- If `V_{j(Λ)+1} ⊆ M` and `cof(Λ) ≥ δ`, where `j(δ) = δ`, then `cof(j(Λ)) ≥ δ`. -/
theorem subset_cof_map (hδ : IsOrd δ) (hjδ : j δ = δ) (hcof : δ ⊆ cof Λ) (hδΛ : δ ⊆ Λ) :
    δ ⊆ cof (j Λ) := by
  have := hj.isZFC
  have hM := hj.isInnerModel
  have hO : IsOrd (j Λ) := hj.isOrd_iff.2 hΛ.1.1
  have hsub : Λ ⊆ j Λ := hj.subset_map hΛ.1.1
  rcases (isOrd_cof (j Λ)).mem_or_subset hδ with h | h
  · have h' : cof (j Λ) ∈ j δ := by rw [hjδ]; exact h
    obtain ⟨f, hf⟩ := exists_isCofFn hO
    have h1 := (hj.up_iff (P := fun A (c : Fin 2 → A) => ∀ μ, μ ∈ c 0 → ¬ ∃ f, IsCofFn f μ (c 1))
      (by unfold IsCofFn; prove_up) ![δ, Λ]).2 fun μ hμ => (cof_spec hΛ.1.1).2.2 μ (hcof μ hμ)
    have hfM : M f := rel_mem_of_Vs_map hj hΛ hMV (Subset.trans (hδ.1 _ h)
      (Subset.trans hδΛ hsub)) (Subset.refl _) hf.1.1
    refine (h1 ⟨cof (j Λ), hM.ord _ (isOrd_cof _)⟩ (coe_mem_coe.1 h') ⟨⟨f, hfM⟩, ?_⟩).elim
    exact (D1.map_endEmb (P := fun A (c : Fin 3 → A) => IsCofFn (c 0) (c 1) (c 2))
      (by unfold IsCofFn; prove_s1) (classEmb hj.trans)
      ![⟨f, hfM⟩, ⟨cof (j Λ), hM.ord _ (isOrd_cof _)⟩, hj.toFun Λ]).1 hf
  · exact h

end Image

/-! ### Embeddings of the universe in `N` -/

section Core

variable (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ)
  (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ) (hΛ : IsStrongLimit Λ) (hκΛ : κ ∈ Λ)
  (hsm : ∀ β, β ∈ Λ → SizeLt (Vs β) Λ) (hMV : ∀ x, x ∈ Vs (succ (j Λ)) → M x)

include hN hδ hω hc ha hj hκ hδκ hΛ hκΛ hsm hMV

/-- `j(N) ∩ V_{j(Λ)} = N ∩ V_{j(Λ)}`. -/
theorem imCls_iff_of_mem_Vs {x : V} (hx : x ∈ Vs (j Λ)) : imCls j N x ↔ N x := by
  have hO : IsOrd (j Λ) := hj.isOrd_iff.2 hΛ.1.1
  have hS := isStrongLimit_map hj hΛ hsm hMV
  have hL := hS.1.isLim hS.2.1
  have hsub : Λ ⊆ j Λ := hj.subset_map hΛ.1.1
  refine imCls_iff_of_mem_Hc hj hN hδ hω hc ha hκ hδκ hS (hsub _ (hΛ.1.1.trans hδκ hκΛ))
    (fun y hy => hMV y (Vs_mono hO hO.succ (fun z hz => mem_succ.2 (.inl hz)) _ (Hc_subset_Vs _ _ hy))) ?_
  exact (mem_Hc hS.1).2 ⟨Vs (succ (rk x)), isTrans_Vs (isOrd_rk x).succ,
    sizeLt_Vs_map hj hΛ hsm hMV (hL.2.2 _ ((mem_Vs hO).1 hx)),
    (mem_Vs (isOrd_rk x).succ).2 (mem_succ.2 (.inr rfl))⟩

/-- The embedding `j` maps `N ∩ V_α` to `N ∩ V_{j(α)}`, for `α < Λ`. -/
theorem map_sep_Vs {α : V} (hα : α ∈ Λ) : j (sep (Vs α) N) = sep (Vs (j α)) N := by
  have hαO := hΛ.1.1.mem hα
  have hO : IsOrd (j Λ) := hj.isOrd_iff.2 hΛ.1.1
  have hjα : j α ∈ j Λ := hj.mem_iff.2 hα
  have hsubV : ∀ x, x ∈ Vs (j α) → x ∈ Vs (j Λ) := Vs_mono (hO.mem hjα) hO (hO.1 _ hjα)
  refine SetModel.ext fun x => ?_
  rw [hj.map_sep hN, mem_sep (isInnerModel_imCls hj hN).definable, hj.mem_map_Vs hαO, mem_sep hN.definable]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h1, (imCls_iff_of_mem_Vs hN hδ hω hc ha hj hκ hδκ hΛ hκΛ hsm hMV (hsubV x h1)).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hMV x (Vs_mono hO hO.succ (fun z hz => mem_succ.2 (.inl hz)) _ (hsubV x h1)), h1⟩,
      (imCls_iff_of_mem_Vs hN hδ hω hc ha hj hκ hδκ hΛ hκΛ hsm hMV (hsubV x h1)).2 h2⟩

/-- The restriction of `j` to `N ∩ V_α` belongs to `N`, for `α < Λ`, by Theorem 6.19 for the
`N`-extender of length `j(Λ)` given by `j`. -/
theorem lam_sep_Vs_mem (hcof : δ ⊆ cof Λ) {α : V} (hα : α ∈ Λ) : N (lam (sep (Vs α) N) j) := by
  have hO : IsOrd (j Λ) := hj.isOrd_iff.2 hΛ.1.1
  have hS := isStrongLimit_map hj hΛ hsm hMV
  have hL := hΛ.1.isLim hΛ.2.1
  have hsub : Λ ⊆ j Λ := hj.subset_map hΛ.1.1
  have hδΛ := hΛ.1.1.trans hδκ hκΛ
  obtain ⟨jE, NE, -, hU, -⟩ := (isClassEmb_imCls hj hN).exists_isUltExt hN (isInnerModel_imCls hj hN) hO
  have hE := (theorem6_19 hN hδ hω hc ha hS (hsub _ hδΛ)
    (subset_cof_map hj hΛ hMV hδ.1.1 (hκ.2.1 δ hδκ) hcof (hΛ.1.1.1 _ hδΛ)) hj hκ hδκ
    (fun y hy => hMV y (Vs_mono hO hO.succ (fun z hz => mem_succ.2 (.inl hz)) _ (Hc_subset_Vs _ _ hy))) hU).2
  have hαO := hΛ.1.1.mem hα
  obtain ⟨θ, g, hθ, hg, hb, h1⟩ := hN.exists_enum (hN.Vs_mem hαO)
  have hθΛ : θ ∈ Λ := h1 Λ hΛ.1 (.mono (leC_of_subset fun x hx => ((mem_sep hN.definable).1 hx).1)
    (hsm α hα))
  refine lam_mem_of_enum hj hN hO hE hθ (hO.1 _ (hj.mem_iff.2 hθΛ)) hg hb ?_
  have hgV : g ∈ Vs Λ := mem_Vs_of_subset (y := prod θ (sep (Vs α) N)) hb.1.1.1 (prod_mem_Vs hL (ord_mem_Vs hL hθΛ)
    (mem_Vs_of_subset (fun x hx => ((mem_sep hN.definable).1 hx).1) (Vs_mem_Vs hL hα)))
  exact (imCls_iff_of_mem_Vs hN hδ hω hc ha hj hκ hδκ hΛ hκΛ hsm hMV
    ((hj.mem_map_Vs hΛ.1.1).1 (hj.mem_iff.2 hgV)).2).1 ((isClassEmb_imCls hj hN).mem g hg)

end Core

/-! ### Extendible cardinals -/

omit [IsZFC V] in
/-- The set `V_α` in the sense of an inner model `N` is `N ∩ V_α`. -/
theorem coe_Vs [IsZF V] (hN : IsInnerModel N) {α : V} (hα : IsOrd α) : haveI := hN.zfc
    ((Vs (⟨α, hN.ord α hα⟩ : classSub N) : classSub N) : V) = sep (Vs α) N := by
  have := hN.zfc
  have hα' : IsOrd (⟨α, hN.ord α hα⟩ : classSub N) := hN.emb.isOrd_iff.1 hα
  refine SetModel.ext fun x => ?_
  rw [mem_sep hN.definable]
  constructor
  · intro hx
    have hxN := hN.trans _ _ (Subtype.property _) hx
    exact ⟨(hN.emb.mem_Vs_iff (x := ⟨x, hxN⟩) hα').2 ((coe_mem_coe (x := ⟨x, hxN⟩)).1 hx), hxN⟩
  · rintro ⟨hx, hxN⟩
    exact (coe_mem_coe (x := ⟨x, hxN⟩)).2 ((hN.emb.mem_Vs_iff (x := ⟨x, hxN⟩) hα').1 hx)

omit [IsZFC V] in
/-- A regular cardinal is regular in every inner model. -/
theorem isReg_classSub [IsZF V] (hN : IsInnerModel N) (hκ : IsReg κ) : haveI := hN.zfc
    IsReg (⟨κ, hN.ord κ hκ.1.1⟩ : classSub N) := by
  have := hN.zfc
  exact (isRegIn_iff hN.trans (⟨κ, hN.ord κ hκ.1.1⟩ : classSub N)).1
    ⟨hκ.1, fun α hα f _ hf => hκ.2 α hα f hf⟩

/-- **Theorem 6.36** (`thm:6.36`; Hamkins). Let `δ` be an uncountable regular cardinal, and let `N` be
an inner model with the `δ`-cover and the `δ`-approximation property. If `κ > δ` is an extendible
cardinal, then `κ` is an extendible cardinal in `N`. -/
theorem theorem6_36 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) (hδκ : δ ∈ κ) (hκ : IsExtendible κ) :
    haveI := hN.zfc
    IsExtendible (⟨κ, hN.ord κ hκ.1.1.1⟩ : classSub N) := by
  have := hN.zfc
  have hκO := hκ.1.1.1
  refine ⟨isReg_classSub hN hκ.1, ?_, fun l hl hκl => ?_⟩
  · refine coe_mem_coe.1 ?_
    rw [show ((omega : classSub N) : V) = omega from hN.emb.map_omega]
    exact hκ.2.1
  have hl' : IsOrd (l : V) := hN.emb.isOrd_iff.2 hl
  have hκl' : κ ∈ (l : V) := coe_mem_coe.2 hκl
  obtain ⟨Λ, hΛ, hlΛ, hcof, hsm⟩ := exists_isStrongLimit hl' hδ
  have hκΛ := hΛ.1.1.trans hκl' hlΛ
  obtain ⟨j, M, hj, hcrit, h1, h2⟩ := (lemma1_35 hκ.1 hκ.2.1).1 hκ Λ hΛ.1.1 hκΛ
  have hL := hΛ.1.isLim hΛ.2.1
  have hslΛ := hL.2.2 _ hlΛ
  have h3 := lam_sep_Vs_mem hN hδ hω hc ha hj hcrit hδκ hΛ hκΛ hsm h2 hcof hslΛ
  have h4 := map_sep_Vs hN hδ hω hc ha hj hcrit hδκ hΛ hκΛ hsm h2 hslΛ
  -- the values of the restriction at ordinals
  have h5 : ∀ α, α ∈ succ (l : V) → app (lam (sep (Vs (succ (l : V))) N) j) α = j α := fun α hα =>
    app_lam ((mem_sep hN.definable).2 ⟨(ord_mem_Vs_iff hl'.succ (hl'.succ.mem hα)).2 hα,
      hN.ord _ (hl'.succ.mem hα)⟩) hj.def_j
  let i : classSub N := ⟨_, h3⟩
  have h6 : ∀ a : classSub N, (a : V) ∈ succ (l : V) → ((app i a : classSub N) : V) = j a := fun a ha =>
    (hN.emb.map_app i a).trans (h5 a ha)
  have hκs : κ ∈ succ (l : V) := mem_succ.2 (.inl hκl')
  have hls : (l : V) ∈ succ (l : V) := mem_succ.2 (.inr rfl)
  have hjκ : IsOrd (j κ) := hj.isOrd_iff.2 hκO
  refine ⟨i, ?_, ⟨fun α hα => Subtype.ext ?_, coe_mem_coe.1 ?_⟩, coe_mem_coe.1 ?_⟩
  · refine (hN.emb.isElemEmb_iff (j := i)).1 ?_
    have h7 : ((succ l : classSub N) : V) = succ (l : V) := hN.emb.map_succ l
    have h8 : ((Vs (succ l) : classSub N) : V) = sep (Vs (succ (l : V))) N := by
      have := coe_Vs hN hl'.succ
      rwa [show (⟨succ (l : V), hN.ord _ hl'.succ⟩ : classSub N) = succ l from Subtype.ext h7.symm] at this
    have hjl : IsOrd (j l) := hj.isOrd_iff.2 hl'
    have h9 : ((Vs (succ (app i l)) : classSub N) : V) = sep (Vs (succ (j l))) N := by
      have := coe_Vs hN hjl.succ
      rwa [show (⟨succ (j l), hN.ord _ hjl.succ⟩ : classSub N) = succ (app i l) from Subtype.ext
        (((hN.emb.map_succ (app i l)).trans (congrArg succ (h6 l hls))).symm)] at this
    change IsElemEmb (lam (sep (Vs (succ (l : V))) N) j) ((Vs (succ l) : classSub N) : V)
      ((Vs (succ (app i l)) : classSub N) : V)
    rw [h8, h9, ← hj.map_succ, ← h4]
    exact hj.isElemEmb_lam _
  · have hα' : (α : V) ∈ κ := coe_mem_coe.2 hα
    rw [h6 α (hl'.succ.trans hα' hκs)]
    exact hcrit.2.1 _ hα'
  · rw [h6 _ hκs]
    exact hj.lc_crit_mem hcrit
  · rw [h6 _ hκs]
    exact hjκ.trans hlΛ h1

end Woodin2019
