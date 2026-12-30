module

public import SetModel.UniversallyBaire.HomogeneousRanks
public import Woodin2019.Section6.ExtenderTowers
public import Woodin2019.Section6.NormalFine

/-!
# Factor maps between the ultrapowers by complete measures

Let `N` be an inner model with the `δ`-cover and the `δ`-approximation property. Let `U` and `U'` be ultrafilters
that are closed under intersections of families of size `δ`, and let `p` be a function that projects `U'` to `U`.

* `IsCM.cr_isUF`, `IsCM.cr_isCompl`: the measures on `V_κ` of `SetModel.IsCM` are such ultrafilters for `δ < κ`.
* `cr_exists_factor`: the factor map `[f]_U ↦ [f ∘ p]_{U'}` is an elementary embedding of the ultrapowers.
* `cr_exists_isUltExt_uf`: the ultrapower by an ultrafilter is the ultrapower by an extender.
* `cr_factor_mem`: the restrictions of the factor map to ordinals belong to `N`, by Theorem 6.66(4).
* `cr_exists_factor_rel`: so `N` contains the relation that the factor map defines on ordinals.
* `cr_imCls_subset`, `cr_factor_mem_direct`: `j_U(N) ⊆ N`, by Theorem 6.22, and a proof of `cr_factor_mem` without
  extenders.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

section Measures

variable {κ Y D : V}

theorem _root_.SetModel.IsCM.cr_univ_mem (h : IsCM κ Y D) (hκ : IsLim κ) (hω : omega ∈ κ) : Y ∈ D := by
  have h1 := h.inter ∅ ∅ (ord_mem_Vs hκ (hκ.1.trans empty_mem_omega hω)) fun i hi => (notMem_empty i hi).elim
  exact h.up _ _ h1 (fun y hy => ((mem_sep).1 hy).1) (Subset.refl _)

theorem _root_.SetModel.IsCM.cr_isUF (h : IsCM κ Y D) (hκ : IsLim κ) (hω : omega ∈ κ) : IsUF D Y where
  subset := h.sub
  empty_notMem h0 := by
    obtain ⟨i, hi, -⟩ := h.union ∅ ∅ (ord_mem_Vs hκ (hκ.1.trans empty_mem_omega hω))
      (fun i hi => (notMem_empty i hi).elim) (h.up _ _ h0 (fun z hz => (notMem_empty z hz).elim)
        fun y hy => ((mem_sep).1 hy).1)
    exact notMem_empty i hi
  inter A B := h.inter_mem hκ hω
  mono := h.up
  ultra A hA := or_iff_not_imp_left.2 (h.compl_mem hκ hω hA)

/-- A family of `δ` sets of a measure on `V_κ`, `δ < κ`, has its intersection in the measure. -/
theorem _root_.SetModel.IsCM.cr_isCompl (h : IsCM κ Y D) (hκ : IsLim κ) (hω : omega ∈ κ) {δ : V} (hδ : δ ∈ κ)
    (hωδ : omega ⊆ δ) : IsCompl D Y (cardSucc δ) := by
  intro Z hZ hs
  by_cases h0 : ∃ A, A ∈ Z
  swap
  · refine h.up _ _ (h.cr_univ_mem hκ hω) (fun y hy => mem_interIn.2 ⟨hy, fun A hA => (h0 ⟨A, hA⟩).elim⟩)
      fun y hy => (mem_interIn.1 hy).1
  obtain ⟨α, hα, h1⟩ := hs
  obtain ⟨F, hF, hF'⟩ := exists_surj (h1.trans (((cardSucc_spec (leC_of_subset hωδ)).2 α).1 hα).2) h0
  refine h.up _ _ (h.inter δ F (ord_mem_Vs hκ hδ) fun i hi => hZ _ (hF.app_mem hi)) (fun y hy => ?_)
    fun y hy => (mem_interIn.1 hy).1
  obtain ⟨h2, h3⟩ := (mem_sep).1 hy
  refine mem_interIn.2 ⟨h2, fun A hA => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hF' A hA; exact h3 i hi

end Measures

section Factor

variable {U S U' S' : V} {p : V → V}

/-- **The factor map.** Let `p` project the ultrafilter `U'` on `S'` to the ultrafilter `U` on `S`. The map
`[f]_U ↦ [f ∘ p]_{U'}` is an elementary embedding of the ultrapower by `U` in the ultrapower by `U'`. -/
theorem cr_exists_factor (hU : IsCompleteUltrafilter U S) (hU' : IsCompleteUltrafilter U' S')
    (hp : DT fun c : Fin 1 → V => p (c 0)) (hpS : ∀ s, s ∈ S' → p s ∈ S)
    (hpU : ∀ Z, Z ⊆ S → (Z ∈ U ↔ sep S' (fun s => p s ∈ Z) ∈ U')) :
    ∃ π : V → V, IsClassEmb π (Ult U S) (Ult U' S') ∧
      (∀ f, IsFn f S → π (cl U S f) = cl U' S' (lam S' fun s => app f (p s))) ∧
        ∀ x, jUlt U' S' x = π (jUlt U S x) := by
  have hp' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => p (f c) := fun hf =>
    hp.subst (t := fun _ => _) fun _ => hf
  have hcl : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => cl U S (f c) := dt_cl hU
  have hcl' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => cl U' S' (f c) := dt_cl hU'
  -- a formula at `F_i` holds almost everywhere exactly if it does at `F_i ∘ p`
  have key : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (F : Fin n → V), (∀ i, IsFn (F i) S) →
      (RC (Ult U' S') φ (fun i => cl U' S' (lam S' fun s => app (F i) (p s))) ↔
        RC (Ult U S) φ fun i => cl U S (F i)) := fun φ F hF => by
    rw [los hU φ F hF, los hU' φ _ fun i => isFn_lam _ (by prove_def), AE, AE]
    have hd : DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i => app (F i) (c 0) :=
      (DP.of_formula φ).subst (t := fun i c => app (F i) (c 0)) fun i => by prove_def
    rw [hpU _ fun s hs => ((mem_sep hd).1 hs).1]
    have hd' : DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i =>
        app (lam S' fun s => app (F i) (p s)) (c 0) :=
      (DP.of_formula φ).subst (t := fun i c => app (lam S' fun s => app (F i) (p s)) (c 0))
        fun i => by prove_def
    refine iff_of_eq (congrArg (· ∈ U') (SetModel.ext fun s => ?_))
    rw [mem_sep hd', mem_sep (by prove_def), mem_sep hd]
    refine and_congr_right fun hs => ?_
    rw [and_iff_right (hpS s hs)]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    exact app_lam hs (by prove_def)
  obtain ⟨π, hπ, hπ'⟩ := lc_exists_dt (R := fun y u => ∃ f, IsFn f S ∧ y = cl U S f ∧
      u = cl U' S' (lam S' fun s => app f (p s))) (by prove_def) (by
    rintro y u v ⟨f, hf, rfl, rfl⟩ ⟨g, hg, h1, rfl⟩
    exact (key (.equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormula Empty 2) ![f, g]
      fun i => by fin_cases i <;> assumption).2 h1)
  have h1 : ∀ f, IsFn f S → π (cl U S f) = cl U' S' (lam S' fun s => app f (p s)) := fun f hf =>
    hπ' _ _ ⟨f, hf, rfl, rfl⟩
  refine ⟨π, ⟨hπ, ?_, fun φ c hc => ?_⟩, h1, fun x => ?_⟩
  · rintro x ⟨f, hf, rfl⟩
    rw [h1 f hf]; exact ⟨_, isFn_lam _ (by prove_def), rfl⟩
  · choose F hF hcF using hc
    rw [funext hcF]
    simp only [h1 _ (hF _)]
    exact key φ F hF
  · rw [jUlt, jUlt, h1 _ (isFn_constFn S x)]
    refine congrArg _ (IsFn.ext (isFn_constFn S' x) (isFn_lam _ (by prove_def)) fun s hs => ?_)
    rw [app_constFn hs, app_lam hs (by prove_def), app_constFn (hpS s hs)]

end Factor

section Extender

variable {U S : V}

/-- **The ultrapower by an ultrafilter as an ultrapower by an extender.** There is an ordinal `ξ` such that, for all
ordinals `η > ξ`, the ultrapower by `U` is the ultrapower by the extender of length `η` that `j_U` defines. For a
bijection `π` from an ordinal to `S`, the ordinal `ξ` is represented by `π⁻¹`, and
`[f]_U = j_U(F)({ξ})` for `F(a) = f(π(⋃ a))`. -/
theorem cr_exists_isUltExt_uf (hU : IsCompleteUltrafilter U S) : ∃ ξ, IsOrd ξ ∧ ∀ η, IsOrd η → ξ ∈ η →
    IsUltExt (fun _ => True) (derExt (fun _ => True) (jUlt U S) η) η (jUlt U S) (Ult U S) := by
  have hT := isInnerModel_true (V := V)
  have hj := isEmbedding_jUlt hU
  have hM := hj.lc_isInnerModel
  obtain ⟨α, π, hα, hπ, hran, -⟩ := exists_ordinal_enum S
  obtain ⟨ρ, hρ, hρ'⟩ := exists_fn (R := fun z ξ => ξ ∈ α ∧ app π ξ = z) S fun z hz => by
    obtain ⟨ξ, hξ, h⟩ := hπ.mem_ran_iff.1 (hran ▸ hz)
    exact ⟨ξ, hξ, h⟩
  have hξα : cl U S ρ ∈ jUlt U S α := (cl_mem_jUlt_iff hU hρ).2 (hU.ae_of_forall fun s hs => (hρ' s hs).1)
  refine ⟨cl U S ρ, (hj.isOrd_iff.2 hα).mem hξα, fun η hη hξη => ?_⟩
  refine ⟨hj.lc_isClassEmb, hM.definable, hj.trans, hη, ⟨η, hη, hj.lc_isClassEmb.subset_map hT hM hη⟩, rfl, ?_⟩
  rintro y ⟨f, hf, rfl⟩
  have h1 := (lc_lenBase hj.lc_isClassEmb hT hM hη).2.1
  have hae : AE U S fun s => app ρ s ∈ lenBase (jUlt U S) η := (cl_mem_jUlt_iff hU hρ).1 (h1 _ hξη)
  let F : V := lam (fins (lenBase (jUlt U S) η)) fun a => app f (app π (sUnion a))
  let g : V := lam S fun s => upair (app ρ s) (app ρ s)
  have hg : cl U S g = upair (cl U S ρ) (cl U S ρ) := by
    have := hM.zfc
    let e := classEmb hj.trans
    have h2 := (los_up hU (P := fun _ c => c 0 = upair (c 1) (c 1)) (by prove_up) ![g, ρ]
      fun i => by fin_cases i <;> [exact isFn_lam _ (by prove_def); exact hρ]).2
        (hU.ae_of_forall fun s hs => app_lam hs (by prove_def))
    exact (congrArg e h2).trans (e.map_upair _ _)
  refine ⟨F, upair (cl U S ρ) (cl U S ρ), trivial, isFn_lam _ (by prove_def), singleton_mem_fins hξη, ?_⟩
  rw [← hg]
  refine (lc_app_cl hU (isFn_constFn S F) (isFn_lam _ (by prove_def)) hf (hU.ae_mono hae fun s hs h => ?_)).symm
  rw [app_constFn hs, app_lam hs (by prove_def), app_lam (singleton_mem_fins h) (by prove_def), lc_sUnion_singleton,
    (hρ' s hs).2]

end Extender

section Inner

variable {N : V → Prop} {δ U S U' S' : V} {p : V → V} (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
  (hc : HasCover N δ) (ha : HasApprox N δ)

include hN hδ hω hc ha

/-- **The image of `N` in the ultrapower.** If `U` is closed under intersections of families of size `δ`, then
`j_U(N) ⊆ N`. For an embedding `j_U` that is not the identity this is Theorem 6.22. -/
theorem cr_imCls_subset (hU : IsUF U S) (hcU : IsCompl U S (cardSucc δ)) :
    ∀ x, imCls (jUlt U S) N x → N x := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  obtain ⟨hR, hω'⟩ := isReg_cardSucc hωδ
  have hδs := mem_cardSucc_self hδ.1.1 hωδ
  have hUc := hU.isCompleteUltrafilter hcU hω'
  have hj := isEmbedding_jUlt hUc
  by_cases h : ∃ x, jUlt U S x ≠ x
  · obtain ⟨x, hx⟩ := h
    obtain ⟨κ, hκ⟩ := text1_4_moved hj.lc_isClassEmb isInnerModel_true hj.lc_isInnerModel ⟨x, trivial, hx⟩
    have h1 : cardSucc δ ⊆ κ := (hκ.1.mem_or_subset hR.1.1).resolve_left fun h => hκ.2.2
      (lc_jUlt_fix hU hcU hω' hR.1.1 h)
    exact (theorem6_22 hN hδ hω hc ha hj hκ (h1 _ hδs) (isClosedSeq_ult hU hcU hω' hR.1.1 hδs)).1
  · push Not at h
    rintro x ⟨α, -, hx⟩
    rw [h] at hx
    exact ((mem_sep hN.definable).1 hx).2

omit hN hc ha in
/-- The embedding by an ultrafilter that is closed under intersections of families of size `δ` is the identity, or its
critical point is greater than `δ`. -/
theorem cr_exists_isCritP (hU : IsUF U S) (hcU : IsCompl U S (cardSucc δ)) (h : ∃ x, jUlt U S x ≠ x) :
    ∃ κ, IsCritP (jUlt U S) κ ∧ δ ∈ κ := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  obtain ⟨hR, hω'⟩ := isReg_cardSucc hωδ
  have hj := isEmbedding_jUlt (hU.isCompleteUltrafilter hcU hω')
  obtain ⟨x, hx⟩ := h
  obtain ⟨κ, hκ⟩ := text1_4_moved hj.lc_isClassEmb isInnerModel_true hj.lc_isInnerModel ⟨x, trivial, hx⟩
  exact ⟨κ, hκ, (hκ.1.mem_or_subset hR.1.1).resolve_left (fun h => hκ.2.2 (lc_jUlt_fix hU hcU hω' hR.1.1 h)) _
    (mem_cardSucc_self hδ.1.1 hωδ)⟩

omit hN hc ha in
/-- The extender of an ultrafilter that is closed under intersections of families of size `δ` is `δ`-closed. -/
theorem cr_isClosedExt (hU : IsUF U S) (hcU : IsCompl U S (cardSucc δ)) {E η : V}
    (hE : IsUltExt (fun _ => True) E η (jUlt U S) (Ult U S)) : IsClosedExt E η δ := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  obtain ⟨hR, hω'⟩ := isReg_cardSucc hωδ
  exact hE.isClosedExt_iff.2 fun f hf => isClosedSeq_ult hU hcU hω' hR.1.1 (mem_cardSucc_self hδ.1.1 hωδ) f hf.isFn
    fun α hα => (hE.isInnerModel isInnerModel_true).ord _ (hE.isOrd.mem (hf.app_mem hα))

/-- **The factor map belongs to `N`**, by Theorem 6.66(4). Let `p` project the ultrafilter `U'` on `S'` to the
ultrafilter `U` on `S`, where both are closed under intersections of families of size `δ`, and let `π` be the factor
map between the ultrapowers. Then `N` contains the restrictions of `π` to ordinals.

The ultrapowers are the ultrapowers by `δ`-closed extenders (`cr_exists_isUltExt_uf`). By Theorem 6.66(4), the extender
`H` of `π ↾ j_U(N)` belongs to `N`, and `N` computes the restrictions of `π` from `H`. This is (9.2) of the proof of
Theorem 6.67, for a cardinal `γ` above the given ordinal. If `j_U` is the identity, then its extender has no critical
point, `π` is `j_{U'}`, and the claim is Theorem 6.66(1). -/
theorem cr_factor_mem (hU : IsUF U S) (hcU : IsCompl U S (cardSucc δ)) (hU' : IsUF U' S')
    (hcU' : IsCompl U' S' (cardSucc δ)) {π : V → V} (hπ : IsClassEmb π (Ult U S) (Ult U' S'))
    (h2 : ∀ x, jUlt U' S' x = π (jUlt U S x)) {θ : V} (hθ : IsOrd θ) : N (lam θ π) := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  obtain ⟨hR, hω'⟩ := isReg_cardSucc hωδ
  have hUc := hU.isCompleteUltrafilter hcU hω'
  have hUc' := hU'.isCompleteUltrafilter hcU' hω'
  have hj := isEmbedding_jUlt hUc
  have hj' := isEmbedding_jUlt hUc'
  obtain ⟨ξ, hξ, hE⟩ := cr_exists_isUltExt_uf hUc
  obtain ⟨ξ', hξ', hE'⟩ := cr_exists_isUltExt_uf hUc'
  have hE := hE _ hξ.succ (mem_succ.2 (.inr rfl))
  have hF := hE' _ hξ'.succ (mem_succ.2 (.inr rfl))
  have hEc := cr_isClosedExt hδ hω hU hcU hE
  have hFc := cr_isClosedExt hδ hω hU' hcU' hF
  by_cases h : ∃ x, jUlt U S x ≠ x
  swap
  · -- the embedding `j_U` is the identity
    push Not at h
    have h3 : ∀ x, π x = jUlt U' S' x := fun x => by rw [h2, h]
    by_cases h' : ∃ x, jUlt U' S' x ≠ x
    · obtain ⟨κ, hκ, hδκ⟩ := cr_exists_isCritP hδ hω hU' hcU' h'
      have h4 := (theorem6_66_1 hN hδ hω hc ha hF hFc hκ hδκ).2 _ hθ.succ
      have h5 : lam θ π = lam θ fun x => app (lam (sep (Vs (succ θ)) N) (jUlt U' S')) x :=
        SetModel.ext fun z => by
          rw [mem_lam hπ.def_j, mem_lam (by prove_def)]
          refine exists_congr fun x => and_congr_right fun hx => ?_
          rw [app_lam ((mem_sep hN.definable).2 ⟨(ord_mem_Vs_iff hθ.succ (hθ.mem hx)).2 (mem_succ.2 (.inl hx)),
            hN.ord _ (hθ.mem hx)⟩) hj'.def_j, h3]
      rw [h5]
      exact hN.s1T_mem₄ (F := fun _ a b _ _ => lam b fun x => app a x) (by prove_s1) h4 (hN.ord _ hθ)
        (hN.ord _ hθ) (hN.ord _ hθ)
    · push Not at h'
      have h5 : lam θ π = lam θ fun x => x := SetModel.ext fun z => by
        rw [mem_lam hπ.def_j, mem_lam (by prove_def)]
        exact exists_congr fun x => and_congr_right fun _ => by rw [h3, h']
      rw [h5]
      exact hN.s1T_mem₄ (F := fun _ a _ _ _ => lam a fun x => x) (by prove_s1) (hN.ord _ hθ) (hN.ord _ hθ)
        (hN.ord _ hθ) (hN.ord _ hθ)
  -- the critical points of the two embeddings
  obtain ⟨κ, hκ, hδκ⟩ := cr_exists_isCritP hδ hω hU hcU h
  have hME := hE.isInnerModel isInnerModel_true
  have hMF := hF.isInnerModel isInnerModel_true
  have h' : ∃ x, jUlt U' S' x ≠ x := ⟨κ, fun h4 => by
    have hκj := hj.isOrd_iff.2 hκ.1
    have h5 : κ ∈ jUlt U S κ := (hκ.1.subset_iff hκj).1 (hE.emb.subset_map isInnerModel_true hME hκ.1)
      |>.resolve_right fun h => hκ.2.2 h.symm
    have h6 := hπ.subset_map hME hMF hκj _ h5
    rw [← h2, h4] at h6
    exact mem_irrefl κ h6⟩
  obtain ⟨κ', hκ', hδκ'⟩ := cr_exists_isCritP hδ hω hU' hcU' h'
  -- a strong limit cardinal above the lengths and above `π(θ)`
  have hπO : ∀ {β}, IsOrd β → IsOrd (π β) := fun hβ => (hπ.isOrd_iff hME hMF (hME.ord _ hβ)).2 hβ
  have hs : IsOrd (sUnion (repl (succ ξ) π)) := isOrd_sUnion fun β hβ => by
    obtain ⟨ζ, hζ, rfl⟩ := (mem_repl hπ.def_j).1 hβ
    exact hπO (hξ.succ.mem hζ)
  obtain ⟨γ, hγ, hγ1, -, -⟩ := exists_isStrongLimit (((hξ.succ.union hξ'.succ).union hs).union (hπO hθ)) hδ
  have hγO := hγ.1.1
  have hsub : ∀ ζ, IsOrd ζ → ζ ⊆ succ ξ ∪ succ ξ' ∪ sUnion (repl (succ ξ) π) ∪ π θ → ζ ∈ γ := fun ζ hζ h =>
    hζ.mem_of_subset_of_mem hγO h hγ1
  have hP := isInnerModel_imCls hj hN
  have hQ := isInnerModel_imCls hj' hN
  have h3 := isClassEmb_tower hN hδ hω hc ha hE hκ hδκ hF hπ h2
  -- the ultrapowers of Theorem 6.66(4), and the extender `H ∈ N` of `π`
  obtain ⟨jNE, NE, -, hNE, -⟩ := (isClassEmb_imCls hj hN).exists_isUltExt hN hP hγO
  obtain ⟨jNF, NF, -, hNF, -⟩ := (isClassEmb_imCls hj' hN).exists_isUltExt hN hQ hγO
  have hEγ : sUnion (repl (succ ξ) π) ∈ γ := hsub _ hs fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))
  have hFγ : succ ξ' ∈ γ := hsub _ hξ'.succ fun z hz => by simp [mem_union, hz]
  obtain ⟨πs, NH, -, hNH, -⟩ := h3.exists_isUltExt hP hQ hγO
  have hηγ : succ ξ ∈ γ := hsub _ hξ.succ fun z hz => by simp [mem_union, hz]
  obtain rfl : NE = imCls (jUlt U S) N := funext fun y =>
    propext ((theorem6_66_2 hN hδ hω hc ha hE hκ hδκ hγ hηγ hNE).1 y)
  obtain ⟨-, -, hH, -⟩ := theorem6_66_4 hN hδ hω hc ha hE hEc hκ hδκ hF hFc hκ' hδκ' hπ h2 hγ hFγ hEγ hNE hNF hNH
  -- `N` computes the restriction of `π` from `H`
  have hid : IsBij (lam θ fun x => x) θ θ := ⟨⟨(isFn_lam _).isFunc fun i hi => by rwa [app_lam hi],
    fun i j hi hj h => by rwa [app_lam hi, app_lam hj] at h⟩, fun w hw => ⟨w, hw, app_lam hw⟩⟩
  exact h3.lam_mem_of_derExt hN hP hQ (theorem6_66_1 hN hδ hω hc ha hE hEc hκ hδκ).1
    (theorem6_66_1 hN hδ hω hc ha hF hFc hκ' hδκ').1 hγO hH hθ
    (hγO.1 _ (hsub _ (hπO hθ) fun z hz => mem_union.2 (.inr hz)))
    (hP.s1T_mem₄ (F := fun _ a _ _ _ => lam a fun x => x) (by prove_s1) (hP.ord _ hθ) (hP.ord _ hθ)
      (hP.ord _ hθ) (hP.ord _ hθ)) hid

omit hc ha in
/-- The relation of the factor map on the ordinals of the ultrapowers, from a restriction of the factor map. -/
theorem cr_factor_rel_of_mem (hU : IsUF U S) (hcU : IsCompl U S (cardSucc δ)) (hU' : IsUF U' S')
    (hcU' : IsCompl U' S' (cardSucc δ)) (hp : DT fun c : Fin 1 → V => p (c 0)) {μ : V} (hμ : IsOrd μ) {π : V → V}
    (hπ : IsClassEmb π (Ult U S) (Ult U' S'))
    (h1 : ∀ f, IsFn f S → π (cl U S f) = cl U' S' (lam S' fun s => app f (p s)))
    (h3 : N (lam (jUlt U S μ) π)) :
    ∃ r, N r ∧ r ⊆ prod (jUlt U S μ) (jUlt U' S' μ) ∧ ∀ f f', IsFunc f S μ → IsFunc f' S' μ →
      (opair (cl U S f) (cl U' S' f') ∈ r ↔ sep S' (fun s => app f' s ∈ app f (p s)) ∈ U') := by
  have hp' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => p (f c) := fun hf =>
    hp.subst (t := fun _ => _) fun _ => hf
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  obtain ⟨hR, hω'⟩ := isReg_cardSucc hωδ
  have hUc := hU.isCompleteUltrafilter hcU hω'
  have hUc' := hU'.isCompleteUltrafilter hcU' hω'
  have hθ : IsOrd (jUlt U S μ) := (isEmbedding_jUlt hUc).isOrd_iff.2 hμ
  have hθ' : IsOrd (jUlt U' S' μ) := (isEmbedding_jUlt hUc').isOrd_iff.2 hμ
  refine ⟨sep (prod (jUlt U S μ) (jUlt U' S' μ)) fun z => ∃ x, x ∈ jUlt U S μ ∧ ∃ y, y ∈ jUlt U' S' μ ∧
      z = opair x y ∧ y ∈ app (lam (jUlt U S μ) π) x,
    hN.s1T_mem₄ (F := fun _ a b c _ => sep (prod a b) fun z => ∃ x, x ∈ a ∧ ∃ y, y ∈ b ∧ z = opair x y ∧
      y ∈ app c x) (by prove_s1)
      (hN.ord _ hθ) (hN.ord _ hθ') h3 h3, fun z hz => ((mem_sep).1 hz).1, fun f f' hf hf' => ?_⟩
  have h4 : cl U S f ∈ jUlt U S μ := (cl_mem_jUlt_iff hUc hf.isFn).2
    (hUc.ae_of_forall fun s hs => hf.app_mem hs)
  have h5 : cl U' S' f' ∈ jUlt U' S' μ := (cl_mem_jUlt_iff hUc' hf'.isFn).2
    (hUc'.ae_of_forall fun s hs => hf'.app_mem hs)
  have h6 : (opair (cl U S f) (cl U' S' f') ∈ prod (jUlt U S μ) (jUlt U' S' μ) ∧
      ∃ x, x ∈ jUlt U S μ ∧ ∃ y, y ∈ jUlt U' S' μ ∧ opair (cl U S f) (cl U' S' f') = opair x y ∧
        y ∈ app (lam (jUlt U S μ) π) x) ↔ cl U' S' f' ∈ app (lam (jUlt U S μ) π) (cl U S f) := by
    constructor
    · rintro ⟨-, x, -, y, -, h, h'⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h; exact h'
    · exact fun h => ⟨opair_mem_prod.2 ⟨h4, h5⟩, _, h4, _, h5, rfl, h⟩
  rw [mem_sep, h6, app_lam h4 hπ.def_j, h1 f hf.isFn,
    cl_mem_cl_iff hUc' (isFn_lam _ (by prove_def)) hf'.isFn, MemU, AE]
  refine iff_of_eq (congrArg (· ∈ U') (SetModel.ext fun s => ?_))
  rw [mem_sep, mem_sep]
  exact and_congr_right fun hs => by rw [app_lam hs (by prove_def)]

/-- **The relation of the factor map belongs to `N`.** Let `p` project the ultrafilter `U'` on `S'` to the ultrafilter
`U` on `S`, where both are closed under intersections of families of size `δ`. For every ordinal `μ` the relation
`f'(s) ∈ f(p(s))` for `U'`-almost all `s`, between functions `f : S → μ` and `f' : S' → μ`, is given by a relation
between the ordinals `[f]_U` and `[f']_{U'}` that belongs to `N`. This relation is `[f']_{U'} ∈ π([f]_U)` for the
factor map `π`. It is computed in `N` from the extender of Theorem 6.66(4) (`cr_factor_mem`). -/
theorem cr_exists_factor_rel (hU : IsUF U S) (hcU : IsCompl U S (cardSucc δ)) (hU' : IsUF U' S')
    (hcU' : IsCompl U' S' (cardSucc δ)) (hp : DT fun c : Fin 1 → V => p (c 0)) (hpS : ∀ s, s ∈ S' → p s ∈ S)
    (hpU : ∀ Z, Z ⊆ S → (Z ∈ U ↔ sep S' (fun s => p s ∈ Z) ∈ U')) {μ : V} (hμ : IsOrd μ) :
    ∃ r, N r ∧ r ⊆ prod (jUlt U S μ) (jUlt U' S' μ) ∧ ∀ f f', IsFunc f S μ → IsFunc f' S' μ →
      (opair (cl U S f) (cl U' S' f') ∈ r ↔ sep S' (fun s => app f' s ∈ app f (p s)) ∈ U') := by
  have hω' := (isReg_cardSucc (hδ.1.1.1 _ hω)).2
  have hUc := hU.isCompleteUltrafilter hcU hω'
  obtain ⟨π, hπ, h1, h2⟩ := cr_exists_factor hUc (hU'.isCompleteUltrafilter hcU' hω') hp hpS hpU
  exact cr_factor_rel_of_mem hN hδ hω hU hcU hU' hcU' hp hμ hπ h1
    (cr_factor_mem hN hδ hω hc ha hU hcU hU' hcU' hπ h2 ((isEmbedding_jUlt hUc).isOrd_iff.2 hμ))

/-- A proof of `cr_factor_mem` without extenders, by the `δ`-approximation property applied to the restrictions of
`π`: the argument of `theorem6_66_3_direct` for ultrafilters. -/
theorem cr_factor_mem_direct (hU : IsUF U S) (hcU : IsCompl U S (cardSucc δ)) (hU' : IsUF U' S')
    (hcU' : IsCompl U' S' (cardSucc δ)) {π : V → V} (hπ : IsClassEmb π (Ult U S) (Ult U' S'))
    (h2 : ∀ x, jUlt U' S' x = π (jUlt U S x)) {θ : V} (hθ : IsOrd θ) : N (lam θ π) := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  obtain ⟨hR, hω'⟩ := isReg_cardSucc hωδ
  have hδs := mem_cardSucc_self hδ.1.1 hωδ
  have hj := isEmbedding_jUlt (hU.isCompleteUltrafilter hcU hω')
  have hj' := isEmbedding_jUlt (hU'.isCompleteUltrafilter hcU' hω')
  have hP := isInnerModel_imCls hj hN
  have hfix : ∀ α, α ∈ cardSucc δ → jUlt U S α = α := fun α hα => lc_jUlt_fix hU hcU hω' hR.1.1 hα
  have hfix' : ∀ α, α ∈ cardSucc δ → jUlt U' S' α = α := fun α hα => lc_jUlt_fix hU' hcU' hω' hR.1.1 hα
  exact lam_mem_of_hasCover hN hδ hω ha hP (isInnerModel_imCls hj' hN)
    (cr_imCls_subset hN hδ hω hc ha hU hcU) (cr_imCls_subset hN hδ hω hc ha hU' hcU')
    (hπ.imCls_factor hj hj' hN h2)
    (fun α hα => by
      have hα' := hR.1.1.trans hα hδs
      rw [← hfix α hα', ← h2, hfix' α hα', hfix α hα'])
    (hasCover_imCls hN hc hj hδ.isCard (hfix δ hδs) (isClosedSeq_ult hU hcU hω' hR.1.1 hδs))
    (hP.ord _ hθ)

end Inner

end Woodin2019
