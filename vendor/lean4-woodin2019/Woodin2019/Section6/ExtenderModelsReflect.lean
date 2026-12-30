module

public import Woodin2019.Section6.WeakExtenderCover
public import Woodin2019.Section6.GenericityMeasure
public import Woodin2019.Section6.ExtenderModelsSets
public import Woodin2019.Section6.HamkinsEmbeddings
public import Woodin2019.Section1.ExtendersExtendible

/-!
# Embeddings of the universe and ultrapowers of weak extender models

Let `N` be a weak extender model for the supercompactness of `δ`, let `E ∈ V_δ` be an `N`-extender with
ultrapower embedding `j : N → M`, and let `i : V → P` be the ultrapower embedding by a normal fine
ultrafilter on `P_δ(l)`, for a large `l`. The critical point of `i` is `δ`, and so `i(E) = E`.

* `exists_emb_agree`: for each ordinal `Λ > δ` there is such an embedding `i` for which `i(N)` and `N`
  have the same elements in `V_Λ`, and `i ↾ (N ∩ V_Λ) ∈ i(N)`.
* `IsUltExt.reflect`: then `i(M)` and `M` have the same elements in `V_Λ`, and `i ↾ (M ∩ V_Λ)` is the
  restriction of an element of `i(M)`, for a limit ordinal `Λ > δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {δ Λ : V}

/-- Let `N` be a weak extender model for the supercompactness of `δ` and let `Λ > δ`. There is an
elementary embedding `i : V → P` with critical point `δ` and `i(δ) > Λ`, such that `i(N)` and `N` have
the same elements in `V_Λ` and `i ↾ (N ∩ V_Λ) ∈ i(N)`: the ultrapower embedding by a normal fine
ultrafilter on `P_δ(l)`, for a large `l`. -/
theorem exists_emb_agree (hN : IsWeakExtenderModel N δ) (hΛ : IsOrd Λ) (hδΛ : δ ∈ Λ) :
    ∃ (i : V → V) (P : V → Prop), IsEmbedding i P ∧ IsCritP i δ ∧ Λ ∈ i δ ∧
      (∀ x, x ∈ Vs Λ → (imCls i N x ↔ N x)) ∧ imCls i N (lam (sep (Vs Λ) N) i) := by
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact
  have hω := hδ.2.1
  have hδr : IsReg δ := hδ.isInacc.1
  -- a normal measure on `P_δ(l)` for a large cardinal `l`
  set X : V := Vs (succ Λ) with hXdef
  have hX : IsTrans X := isTrans_Vs hΛ.succ
  have hΛX : Λ ∈ X := (ord_mem_Vs_iff hΛ.succ hΛ).2 (mem_succ.2 (.inr rfl))
  have hδX : δ ∈ X := hX Λ hΛX δ hδΛ
  obtain ⟨l, hl, hlm⟩ := exists_hartogs X
  have hmem : ∀ {α}, IsOrd α → α ∈ X → α ∈ l := fun h1 h2 =>
    (hlm _).2 ⟨h1, leC_of_subset (hX _ h2)⟩
  have hδl := hmem hδ.1 hδX
  have hΛl := hmem hΛ hΛX
  obtain ⟨U, hU, hU1, hU2⟩ := hN.exists_measure l hl.1 hδl
  have hj := hU.lc_isEmbedding hω
  have himg := hU.imCls_image hω hI hU1
  have hcr := hU.lc_isCritP hω hδr (hl.1.1 δ hδl)
  have hlj := hU.lc_mem_map hω hδr.isCard hl.1
  have hback : ∀ x, imCls (jUlt U (Pk δ l)) N x → x ∈ Vs Λ → N x := fun x h1 h2 =>
    hU.mem_of_imCls hω hδr.isCard hl.1 hI hU1 hU2 hΛ (hl.1.1 Λ hΛl) (fun μ hμ h3 => hl.1.1 μ
      ((hlm μ).2 ⟨hμ, h3.trans (leC_of_subset (hX _ (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl)))))⟩)) h1 h2
  generalize hjdef : jUlt U (Pk δ l) = j at hj himg hcr hlj hback
  -- `j ↾ (N ∩ V_Λ)` belongs to `j(N)`
  set T : V := sep (Vs Λ) N with hTdef
  have hTm : ∀ x, x ∈ T ↔ x ∈ Vs Λ ∧ N x := fun x => mem_sep hI.definable
  have hTN : N T := hI.Vs_mem hΛ
  have hTt : IsTrans T := fun x hx y hy => (hTm y).2
    ⟨isTrans_Vs hΛ x ((hTm x).1 hx).1 y hy, hI.trans _ _ ((hTm x).1 hx).2 hy⟩
  have hTX : T ⊆ X := fun x hx =>
    hX _ (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))) x ((hTm x).1 hx).1
  obtain ⟨ζ, g, hζ, hg, hgb, -⟩ := hI.exists_enum hTN
  have hζl : ζ ⊆ l := hl.1.1 ζ ((hlm ζ).2 ⟨hζ, LeC.trans ⟨g, hgb.1⟩
    (leC_of_subset hTX)⟩)
  have hjT : imCls j N (lam T j) := imCls_lam hj hI himg hTt hg hgb hζ hζl
  have hP := isInnerModel_imCls hj hI
  exact ⟨j, _, hj, hcr, (hj.isOrd_iff.2 hδ.1).trans hΛl hlj, fun x hx => ⟨fun h => hback x h hx, fun h =>
    (hP.of_opair (hP.trans _ _ hjT ((mem_lam hj.def_j).2 ⟨x, (hTm x).2 ⟨hx, h⟩, rfl⟩))).1⟩, hjT⟩

/-- An elementary embedding with an inaccessible critical point `δ` fixes the elements of `V_δ`. -/
theorem _root_.SetModel.IsEmbedding.map_eq_of_mem_Vs {i : V → V} {P : V → Prop}
    (hi : IsEmbedding i P) (hκ : IsCritP i δ) (hδ : IsInacc δ) {x : V} (hx : x ∈ Vs δ) : i x = x := by
  have hO := hδ.1.1.1
  refine mem_induction (P := fun x => x ∈ Vs δ → i x = x)
    ((by prove_def : DP fun c : Fin 1 → V => c 0 ∈ Vs δ).imp (.eq (hi.dt (.var 0)) (.var 0)))
    (fun x ih hx => ?_) x hx
  refine hi.map_eq_of_sizeLt hκ (SizeLt.mono (leC_of_subset fun y hy => ?_)
    (hδ.sizeLt_Vs (hδ.1.1.2.2 _ ((mem_Vs hO).1 hx)))) fun y hy => ih y hy (isTrans_Vs hO x hx y hy)
  exact (mem_Vs (isOrd_rk x).succ).2 (mem_succ.2 (.inl (rk_mem hy)))

/-- The elements of `i(N ∩ V_α)` are the elements of `i(N)` in `V_{i(α)}`. -/
theorem _root_.SetModel.IsEmbedding.mem_map_sep_Vs {i : V → V} {P : V → Prop}
    (hi : IsEmbedding i P) (hN : IsInnerModel N) {α x : V} (hα : IsOrd α) :
    x ∈ i (sep (Vs α) N) ↔ imCls i N x ∧ x ∈ Vs (i α) := by
  have hm : ∀ α x, x ∈ sep (Vs α) N ↔ x ∈ Vs α ∧ N x := fun α x => mem_sep hN.definable
  constructor
  · intro h
    refine ⟨⟨α, hα, h⟩, ((hi.mem_map_Vs hα).1 ?_).2⟩
    exact hi.subset_iff.2 (fun z hz => ((hm α z).1 hz).1) x h
  · rintro ⟨⟨β, hβ, h1⟩, h2⟩
    rcases hα.mem_or_subset hβ with h3 | h3
    · have h4 : sep (Vs α) N = sep (Vs β) N ∩ Vs α := SetModel.ext fun z => by
        rw [mem_inter, hm, hm]
        exact ⟨fun h => ⟨⟨Vs_mono hα hβ (hβ.1 α h3) z h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
      rw [h4, hi.map_inter, mem_inter]
      exact ⟨h1, (hi.mem_map_Vs hα).2 ⟨hi.trans _ _ (hi.mem _) h1, h2⟩⟩
    · exact hi.subset_iff.2 (fun z hz => (hm α z).2 ⟨Vs_mono hβ hα h3 z ((hm β z).1 hz).1, ((hm β z).1 hz).2⟩) x h1

/-- The function `α ↦ V_α` on `Λ` goes to the function `α ↦ V_α ∩ P` on `i(Λ)`. -/
theorem _root_.SetModel.IsEmbedding.mem_app_map_Vs {i : V → V} {P : V → Prop}
    (hi : IsEmbedding i P) (hΛ : IsOrd Λ) {α x : V} (hα : α ∈ i Λ) :
    x ∈ app (i (lam Λ Vs)) α ↔ P x ∧ x ∈ Vs α := by
  have := hi.isZFC
  have hαP := hi.trans _ _ (hi.mem Λ) hα
  have hαO : IsOrd (⟨α, hαP⟩ : classSub P) :=
    (classEmb hi.trans).isOrd_iff.1 ((hi.isOrd_iff.2 hΛ).mem hα)
  have h1 := (hi.up_iff (P := fun A (c : Fin 2 → A) => ∀ α, α ∈ c 0 → app (c 1) α = Vs α) (by prove_up)
    ![Λ, lam Λ Vs]).2 (fun α hα => app_lam hα (by prove_def)) ⟨α, hαP⟩ (coe_mem_coe.1 hα)
  have h2 : app (i (lam Λ Vs)) α = (Vs (⟨α, hαP⟩ : classSub P) : classSub P) :=
    ((classEmb hi.trans).map_app (hi.toFun (lam Λ Vs)) ⟨α, hαP⟩).symm.trans (congrArg Subtype.val h1)
  rw [h2]
  constructor
  · intro h
    have h3 := hi.trans _ _ (Subtype.property _) h
    exact ⟨h3, ((classEmb hi.trans).mem_Vs_iff (x := ⟨x, h3⟩) hαO).2 (coe_mem_coe.1 h)⟩
  · rintro ⟨h3, h4⟩
    exact coe_mem_coe.2 (((classEmb hi.trans).mem_Vs_iff (x := ⟨x, h3⟩) hαO).1 h4)

/-- The length `η` of an `N`-extender `E ∈ V_δ` and the least ordinal `η̄` with `η ≤ j(η̄)` are less than
`δ`, for a limit ordinal `δ`. -/
theorem IsUltExt.length_mem {E η : V} {j : V → V} (hU : IsUltExt N E η j M) (hN : IsInnerModel N)
    (hδ : IsLim δ) (hE : E ∈ Vs δ) : η ∈ δ ∧ lenBase j η ∈ δ := by
  have hM := hU.isInnerModel hN
  have hη := hU.isOrd
  obtain ⟨hB, hBj, hsub⟩ := lc_fins_base hU.emb hN hM hη
  obtain ⟨hl, -, -⟩ := lc_lenBase hU.emb hN hM hη
  have hβ : succ (rk E) ∈ δ := hδ.2.2 _ ((mem_Vs hδ.1).1 hE)
  have hβO := (isOrd_rk E).succ
  have hT := isTrans_Vs hβO
  have hEβ := mem_Vs_succ_rk E
  have hEF : IsFn E (fins η) := by rw [hU.eq]; exact isFn_lam _ (lc_dt_derExt_body hU.emb hN _)
  have hop : ∀ s, s ∈ fins η → s ∈ Vs (succ (rk E)) ∧ app E s ∈ Vs (succ (rk E)) := fun s hs => by
    have h1 := hT _ hEβ _ (hEF.opair_app_mem hs)
    have h2 := hT _ h1 (upair s (app E s)) (by simp [opair])
    exact ⟨hT _ h2 _ (by simp), hT _ h2 _ (by simp)⟩
  have hsing : ∀ {X ξ : V}, X ∈ Vs (succ (rk E)) → IsOrd ξ → upair ξ ξ ∈ X → ξ ∈ succ (rk E) :=
    fun hX hξ h => (ord_mem_Vs_iff hβO hξ).1 (hT _ (hT _ hX _ h) _ (by simp))
  constructor
  · refine hη.mem_of_subset_of_mem hδ.1 (fun ξ hξ => ?_) hβ
    exact (ord_mem_Vs_iff hβO (hη.mem hξ)).1 (hT _ (hop _ (singleton_mem_fins hξ)).1 _ (by simp))
  · refine hl.mem_of_subset_of_mem hδ.1 (fun ξ hξ => ?_) hβ
    refine hsing (X := fins (lenBase j η)) (hT _ (hop ∅ (empty_mem_fins _)).2 _ ?_) (hl.mem hξ)
      (singleton_mem_fins hξ)
    rw [hU.eq]
    exact (lc_app_derExt hU.emb hN (empty_mem_fins _)).2 ⟨Subset.refl _, hB, hBj ▸ empty_mem_fins _⟩

theorem fins_mem_Vs_of_isLim (hδ : IsLim δ) {X : V} (hX : X ∈ Vs δ) : fins X ∈ Vs δ :=
  isTrans_mem_Vs hδ (fun _ hs => mem_power.2 (fins_subset hs)) (power_mem_Vs hδ hX)

theorem isFunc_mem_Vs_of_isLim (hδ : IsLim δ) {f X Y : V} (hf : IsFunc f X Y) (hX : X ∈ Vs δ)
    (hY : Y ∈ Vs δ) : f ∈ Vs δ := isTrans_mem_Vs hδ hf.1 (prod_mem_Vs hδ hX hY)

/-- Let `E ∈ V_δ` be an `N`-extender with the ultrapower embedding `j : N → M`, for an inaccessible
cardinal `δ`. Let `i : V → P` be an elementary embedding with critical point `δ` such that `i(N)` and `N`
have the same elements in `V_Λ`, for a limit ordinal `Λ > δ`, and such that `i(N)` contains the
restriction `h` of `i` to `N ∩ V_Λ`. Then `i(M)` and `M` have the same elements in `V_Λ`, and `i(M)` has an
element `H` with `H(x) = i(x)` for all `x ∈ M ∩ V_Λ`.

The class `i(M)` is the ultrapower of `i(N)` by `i(E) = E`, with an ultrapower embedding `j'`. The
elements of `M ∩ V_Λ` are the values `j(f)(s)` for functions `f ∈ N ∩ V_Λ` and finite sets `s ⊆ η`, those of
`i(M) ∩ V_Λ` are the values `j'(f)(s)` for the same `f` and `s`, and `j'(f)(s) = j(f)(s)`. If `x = j(f)(s)`,
then `i(f) = h ∘ f`, and so `i(x) = j'(i(f))(s) = j'(h)(j'(f)(s)) = j'(h)(x)`. Hence `H = j'(h)`. -/
theorem IsUltExt.reflect {E η : V} {i j : V → V} {P : V → Prop} (hU : IsUltExt N E η j M)
    (hN : IsInnerModel N) (hi : IsEmbedding i P) (hκ : IsCritP i δ) (hδ : IsInacc δ) (hE : E ∈ Vs δ)
    (hΛ : IsLim Λ) (hδΛ : δ ∈ Λ) (hag : ∀ x, x ∈ Vs Λ → (imCls i N x ↔ N x))
    (h0 : imCls i N (lam (sep (Vs Λ) N) i)) :
    (∀ x, x ∈ Vs Λ → (imCls i M x ↔ M x)) ∧
      ∃ H, imCls i M H ∧ ∀ x, x ∈ Vs Λ → M x → app H x = i x := by
  have hM := hU.isInnerModel hN
  have hδL := hδ.1.1
  have hjd : DT fun c : Fin 1 → V => j (c 0) := hU.emb.def_j
  have hid : DT fun c : Fin 1 → V => i (c 0) := hi.def_j
  have hNm : ∀ α x, x ∈ sep (Vs α) N ↔ x ∈ Vs α ∧ N x := fun α x => mem_sep hN.definable
  have hMm : ∀ α x, x ∈ sep (Vs α) M ↔ x ∈ Vs α ∧ M x := fun α x => mem_sep hM.definable
  obtain ⟨hη, hl⟩ := hU.length_mem hN hδL hE
  have hTδ := isTrans_Vs hδL.1
  set B := fins (lenBase j η) with hBdef
  set S := fins η with hSdef
  have hBδ : B ∈ Vs δ := fins_mem_Vs_of_isLim hδL ((ord_mem_Vs_iff hδL.1 (hδL.1.mem hl)).2 hl)
  have hSδ : S ∈ Vs δ := fins_mem_Vs_of_isLim hδL ((ord_mem_Vs_iff hδL.1 hU.isOrd).2 hη)
  have hfix : ∀ {x}, x ∈ Vs δ → i x = x := fun hx => hi.map_eq_of_mem_Vs hκ hδ hx
  -- a limit ordinal `Λ' > Λ` such that `h ∈ V_{Λ'}`
  set h := lam (sep (Vs Λ) N) i with hhdef
  obtain ⟨Λ', hΛ'r, hΛ'm⟩ := exists_isReg_mem _ (isOrd_rk (upair Λ h))
  have hΛ' : IsLim Λ' := hΛ'r.1
  have h1 := isTrans_Vs hΛ'.1 _ ((mem_Vs hΛ'.1).2 hΛ'm)
  have hhΛ' : h ∈ Vs Λ' := h1 h (by simp)
  have hΛΛ' : Λ ∈ Λ' := (ord_mem_Vs_iff hΛ'.1 hΛ.1).1 (h1 Λ (by simp))
  have hiΛ' := hi.lc_isOrd_map hΛ'.1
  have hVi : Vs Λ' ⊆ Vs (i Λ') := Vs_mono hΛ'.1 hiΛ' (hi.subset_map hΛ'.1)
  have hVΛ : Vs Λ ⊆ Vs Λ' := Vs_mono hΛ.1 hΛ'.1 (hΛ'.1.1 _ hΛΛ')
  have hBΛ : B ∈ Vs Λ := Vs_mono hδL.1 hΛ.1 (hΛ.1.1 _ hδΛ) _ hBδ
  -- the restriction `J` of `j` to `T = N ∩ V_{Λ'}`, and its image
  set T := sep (Vs Λ') N with hTdef
  set J := lam T j with hJdef
  have hJ : ∀ {x}, x ∈ T → app J x = j x := fun hx => app_lam hx hjd
  have hS : IsUltSet J T B S E := hU.isUltSet hN (fun x hx => ((hNm _ _).1 hx).2) fun a ha f hf hfa =>
    (hNm _ _).2 ⟨isFunc_mem_Vs_of_isLim hΛ' hfa (hVΛ _ hBΛ) ((hNm _ _).1 ha).1, hf⟩
  have hS' : IsUltSet (i J) (i T) B S E := by
    have h2 := (hi.isClassEmb_true.d1_iff isInnerModel_true hi.isInnerModel D1.isUltSet ![J, T, B, S, E]
      fun _ => trivial).2 hS
    change IsUltSet (i J) (i T) (i B) (i S) (i E) at h2
    rwa [hfix hBδ, hfix hSδ, hfix hE] at h2
  have hT' : ∀ x, x ∈ i T ↔ imCls i N x ∧ x ∈ Vs (i Λ') := fun x => hi.mem_map_sep_Vs hN hΛ'.1
  have hTT : ∀ x, x ∈ Vs Λ → (x ∈ T ↔ N x) ∧ (x ∈ i T ↔ N x) := fun x hx =>
    ⟨(hNm _ _).trans (and_iff_right (hVΛ x hx)), (hT' x).trans
      ((and_iff_left (hVi x (hVΛ x hx))).trans (hag x hx))⟩
  -- the sets `N ∩ V_α` for `α < Λ`
  have ha : ∀ α, α ∈ Λ → sep (Vs α) N ∈ Vs Λ ∧ N (sep (Vs α) N) ∧ IsTrans (sep (Vs α) N) := fun α hα => by
    have hαO := hΛ.1.mem hα
    exact ⟨isTrans_mem_Vs hΛ (fun x hx => ((hNm _ _).1 hx).1) (Vs_mem_Vs_of_mem hα), hN.Vs_mem hαO,
      fun x hx y hy => (hNm _ _).2 ⟨isTrans_Vs hαO x ((hNm _ _).1 hx).1 y hy,
        hN.trans _ _ ((hNm _ _).1 hx).2 hy⟩⟩
  have hfa : ∀ {α f}, α ∈ Λ → IsFunc f B (sep (Vs α) N) → f ∈ Vs Λ := fun hα hf =>
    isFunc_mem_Vs_of_isLim hΛ hf hBΛ (ha _ hα).1
  have heq : ∀ {α f s}, α ∈ Λ → N f → IsFunc f B (sep (Vs α) N) → s ∈ S →
      app (app (i J) f) s = app (j f) s := fun {α f s} hα hf hfa' hs => by
    obtain ⟨h2, h3, h4⟩ := ha α hα
    have h5 := hTT f (hfa hα hfa')
    rw [← hJ (h5.1.2 hf)]
    exact (hS.eq hS' ((hTT _ h2).1.2 h3) ((hTT _ h2).2.2 h3) h4 (fun g hg =>
      (hTT g (hfa hα hg)).1.trans (hTT g (hfa hα hg)).2.symm) f (h5.1.2 hf) hfa' s hs).symm
  have hlev : ∀ x, x ∈ Vs Λ → ∃ α, α ∈ Λ ∧ x ∈ Vs α := fun x hx =>
    ⟨succ (rk x), hΛ.2.2 _ ((mem_Vs hΛ.1).1 hx), mem_Vs_succ_rk x⟩
  have hMrep : ∀ {α x}, α ∈ Λ → x ∈ Vs α → M x → x ∈ j (sep (Vs α) N) := fun {α x} hα hx hxM => by
    have hαO := hΛ.1.mem hα
    rw [ld_emb_Vs hN hM hU.emb hαO]
    exact (hMm _ _).2 ⟨Vs_mono hαO ((hU.emb.isOrd_iff hN hM (hN.ord _ hαO)).2 hαO)
      (hU.emb.subset_map hN hM hαO) x hx, hxM⟩
  have hiJ : ∀ y, y ∈ i T → imCls i M (app (i J) y) := fun y hy =>
    ⟨succ (rk (repl T j)), (isOrd_rk _).succ, IsFunc.app_mem (hi.isFunc_iff.2
      ((isFn_lam _ hjd).isFunc fun x hx => by
        have h2 := (hJ hx).symm ▸ (mem_repl hjd).2 ⟨x, hx, rfl⟩
        exact (hMm _ _).2 ⟨isTrans_Vs (isOrd_rk _).succ _ (mem_Vs_succ_rk _) _ h2,
          (hJ hx).symm ▸ hU.emb.mem x ((hNm _ _).1 hx).2⟩)) hy⟩
  have hiM := isInnerModel_imCls hi hM
  constructor
  · refine fun x hx => ⟨fun hxM => ?_, fun hxM => ?_⟩
    rotate_left
    · obtain ⟨α, hα, hxα⟩ := hlev x hx
      obtain ⟨h5, h6, -⟩ := ha α hα
      have h7 := (hTT _ h5).1.2 h6
      obtain ⟨f, h8, h9, s, hs, h10⟩ := hS.rep _ h7 x (by rw [hJ h7]; exact hMrep hα hxα hxM)
      have hfN := ((hNm _ _).1 h8).2
      rw [h10, hJ h8, ← heq hα hfN h9 hs]
      exact hiM.trans _ _ (hiJ _ ((hTT _ h5).2.2 h6)) (hS'.mem _ ((hTT _ h5).2.2 h6) f
        ((hTT f (hfa hα h9)).2.2 hfN) h9 s hs)
    obtain ⟨α, hα, hxα⟩ := hlev x hx
    have hΛi : α ∈ i Λ := hi.subset_map hΛ.1 _ hα
    -- `x` is an element of `j'(N ∩ V_α)`
    have h2 : ∀ α, α ∈ Λ → ∀ y, y ∈ sep (Vs Λ) M → y ∈ app (lam Λ Vs) α →
        y ∈ app J (T ∩ app (lam Λ Vs) α) := fun α hα y hy hyα => by
      rw [app_lam hα (by prove_def)] at hyα ⊢
      have h3 : T ∩ Vs α = sep (Vs α) N := SetModel.ext fun z => by
        rw [mem_inter, hNm, hNm]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hVΛ _ (Vs_mono (hΛ.1.mem hα) hΛ.1 (hΛ.1.1 _ hα) z h.1),
          h.2⟩, h.1⟩⟩
      obtain ⟨h4, h5, -⟩ := ha α hα
      rw [h3, hJ ((hTT _ h4).1.2 h5)]
      exact hMrep hα hyα ((hMm _ _).1 hy).2
    have h3 := (hi.isClassEmb_true.d1_iff isInnerModel_true hi.isInnerModel
      (P := fun A (c : Fin 5 → A) => ∀ α, α ∈ c 0 → ∀ y, y ∈ c 1 → y ∈ app (c 2) α →
        y ∈ app (c 3) (c 4 ∩ app (c 2) α)) (by prove_s1) ![Λ, sep (Vs Λ) M, lam Λ Vs, J, T]
      fun _ => trivial).2 h2 α hΛi x ((hi.mem_map_sep_Vs hM hΛ.1).2
        ⟨hxM, Vs_mono hΛ.1 (hi.lc_isOrd_map hΛ.1) (hi.subset_map hΛ.1) x hx⟩)
        ((hi.mem_app_map_Vs hΛ.1 hΛi).2 ⟨imCls_subset hi hxM, hxα⟩)
    have h4 : i T ∩ app (i (lam Λ Vs)) α = sep (Vs α) N := SetModel.ext fun z => by
      rw [mem_inter, hi.mem_app_map_Vs hΛ.1 hΛi, hNm]
      constructor
      · rintro ⟨h5, -, h6⟩
        exact ⟨h6, (hTT z (Vs_mono (hΛ.1.mem hα) hΛ.1 (hΛ.1.1 _ hα) z h6)).2.1 h5⟩
      · rintro ⟨h5, h6⟩
        have h7 := (hTT z (Vs_mono (hΛ.1.mem hα) hΛ.1 (hΛ.1.1 _ hα) z h5)).2.2 h6
        exact ⟨h7, imCls_subset hi ((hT' z).1 h7).1, h5⟩
    change x ∈ app (i J) (i T ∩ app (i (lam Λ Vs)) α) at h3
    rw [h4] at h3
    obtain ⟨h5, h6, -⟩ := ha α hα
    obtain ⟨f, h7, h8, s, hs, rfl⟩ := hS'.rep _ ((hTT _ h5).2.2 h6) x h3
    have h9 := (hTT f (hfa hα h8)).2.1 h7
    have h10 := hS.mem _ ((hTT _ h5).1.2 h6) f ((hTT f (hfa hα h8)).1.2 h9) h8 s hs
    rw [heq hα h9 h8 hs]
    rw [hJ ((hTT _ h5).1.2 h6), hJ ((hTT f (hfa hα h8)).1.2 h9)] at h10
    exact hM.trans _ _ (hU.emb.mem _ h6) h10
  · have hhT : h ∈ i T := (hT' h).2 ⟨h0, hVi _ hhΛ'⟩
    refine ⟨app (i J) h, hiJ h hhT, fun x hx hxM => ?_⟩
    obtain ⟨α, hα, hxα⟩ := hlev x hx
    obtain ⟨h5, h6, -⟩ := ha α hα
    have h7 := (hTT _ h5).1.2 h6
    obtain ⟨f, h8, h9, s, hs, h10⟩ := hS.rep _ h7 x (by rw [hJ h7]; exact hMrep hα hxα hxM)
    have hfN := ((hNm _ _).1 h8).2
    have hfΛ := hfa hα h9
    have hif : IsFunc (i f) B (i (sep (Vs α) N)) := by
      have h11 := hi.isFunc_iff.2 h9
      rwa [hfix hBδ] at h11
    have h12 := hS'.comp h hhT f ((hTT f hfΛ).2.2 hfN) (i f) (hi.mem_iff.2 h8) hif.isFn (fun b hb => by
      have h13 := (hNm _ _).1 (h9.app_mem hb)
      have h14 : app h (app f b) = i (app f b) :=
        app_lam ((hNm _ _).2 ⟨Vs_mono (hΛ.1.mem hα) hΛ.1 (hΛ.1.1 _ hα) _ h13.1, h13.2⟩) hid
      rw [h14, hi.map_app, hfix (hTδ _ hBδ b hb)]) s hs
    rw [heq hα hfN h9 hs, ← hJ h8, ← h10] at h12
    rw [← h12]
    conv_rhs => rw [h10]
    rw [hi.map_app, hi.map_app, hfix (hTδ _ hSδ s hs)]

end Woodin2019
