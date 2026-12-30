module

public import Woodin2019.Basic.StrongLimits
public import Woodin2019.Section6.ExtenderAbsoluteness
public import Woodin2019.Section6.ExtenderClosed

/-!
# Hamkins' theorem on embeddings and inner models

Theorem 6.22 of the notes, by the ultrapowers `j_E : V → M_E` of the extenders of strong limit length
that the embedding defines.

* `IsClassEmb.imCls_factor`: an elementary embedding `k` with `j = k ∘ i` maps `i(N)` elementarily in
  `j(N)`.
* `isClosedSeq_extUlt`: if `M` is closed under sequences of length `δ` and `γ` is a strong limit cardinal
  with `cof(γ) > δ`, then the extender of length `γ` given by `j : V → M` is `δ`-closed.
* `imCls_subset_of_isClosedSeq`, `derExt_mem_of_isClosedSeq`: the claims (3.1) and (1.1) of the notes.
* `theorem6_22`: Theorem 6.22.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M P : V → Prop} {i j k : V → V} {δ γ κ : V}

/-- Let `i : V → P` and `j : V → M` be elementary embeddings, and let `k : P → M` be an elementary
embedding with `j = k ∘ i`. Then `k` restricts to an elementary embedding of `i(N)` in `j(N)`. -/
theorem IsClassEmb.imCls_factor (hk : IsClassEmb k P M) (hi : IsEmbedding i P) (hj : IsEmbedding j M)
    (hN : IsInnerModel N) (h : ∀ x, j x = k (i x)) : IsClassEmb k (imCls i N) (imCls j N) := by
  have := hj.isZFC
  have := hi.isZFC
  obtain ⟨θ, p, hθ⟩ := exists_inCls hN.definable
  refine ⟨hk.def_j, fun x ⟨α, hα, hx⟩ => ⟨α, hα, ?_⟩, fun {n} φ c hc => ?_⟩
  · rw [h]
    exact (hk.mem_iff hi.isInnerModel hj.isInnerModel (hi.trans _ _ (hi.mem _) hx) (hi.mem _)).2 hx
  have h1 : UP.{u} fun A (d : Fin (1 + n) → A) =>
      RC (inCls θ A (d (Fin.castAdd n 0))) φ fun i => d (Fin.natAdd 1 i) :=
    UP.rC (N := fun A p x => inCls θ A p x) (UP.inCls θ (.var 0) (.var 1)) φ (.var _) fun i => .var _
  obtain ⟨ψ, hψ⟩ := h1
  have key : ∀ {l : V → V} {Q : V → Prop} (hl : IsEmbedding l Q) (d : Fin n → V), (∀ i, Q (d i)) →
      (RC (imCls l N) φ d ↔ RC Q ψ (Fin.append (fun _ => l p) d)) := fun {l Q} hl d hd => by
    have := hl.isZFC
    let d' : Fin n → classSub Q := fun i => ⟨d i, hd i⟩
    have h2 := (hψ ⟨classSub Q⟩ (Fin.append (fun _ => hl.toFun p) d'))
    simp only [Fin.append_left, Fin.append_right] at h2
    rw [rC_classSub] at h2
    have h4 : imCls l N = fun v => ∃ h : Q v, inCls θ ⟨classSub Q⟩ (hl.toFun p) ⟨v, h⟩ :=
      funext fun x => propext (imCls_iff hl hθ)
    rw [h4]
    refine h2.trans ((rC_iff ψ _).symm.trans (iff_of_eq (congrArg _ (funext fun i => ?_))))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; rfl
    · rw [Fin.append_right, Fin.append_right]
  have hcP : ∀ i, P (c i) := fun i => imCls_subset hi (hc i)
  rw [key hj _ fun i => hk.mem _ (hcP i), key hi _ hcP, ← hk.elem ψ _ fun i => ?_]
  · refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left, h]
    · rw [Fin.append_right, Fin.append_right]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hi.mem _
    · rw [Fin.append_right]; exact hcP i

section Ultrapower

variable (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hγ : IsStrongLimit γ) (hκγ : κ ∈ γ)
  {jE : V → V} {ME : V → Prop} (hU : IsUltExt (fun _ => True) (derExt (fun _ => True) j γ) γ jE ME)

include hj hκ hγ hκγ hU

/-- The ultrapower embedding by the extender of length `γ` given by `j` has the critical point of `j`, if
this is less than `γ`. -/
theorem isCritP_extUlt : IsCritP jE κ := by
  have hM := hj.isInnerModel
  have hE := hU.isInnerModel isInnerModel_true
  have hO := hγ.1.1
  obtain ⟨k, hk, hk1, hk2, -⟩ := lc_factor_map hj.isClassEmb_true isInnerModel_true hM hU
  refine ⟨hκ.1, fun α hα => ?_, fun h => hκ.2.2 ?_⟩
  · have hαO := hκ.1.mem hα
    refine (hk.inj hE hM (hU.emb.mem _ trivial) (hE.ord _ hαO)).1 ?_
    rw [← hk1 α trivial, hκ.2.1 α hα, hk2 α (hO.trans hα hκγ)]
  · rw [hk1 κ trivial, h, hk2 κ hκγ]

/-- If `M` is closed under sequences of length `δ` and `γ` is a strong limit cardinal with `cof(γ) > δ`,
then the extender of length `γ` given by `j : V → M` is `δ`-closed, and `M_E` is closed under sequences of
length `δ`. -/
theorem isClosedSeq_extUlt (hδ : IsCard δ) (hω : omega ∈ γ) (hδκ : δ ∈ κ) (hcof : δ ∈ cof γ)
    (hcl : IsClosedSeq M δ) : IsClosedSeq ME δ := by
  have hM := hj.isInnerModel
  have hE := hU.isInnerModel isInnerModel_true
  have hO := hγ.1.1
  obtain ⟨k, hk, hk1, hk2, -⟩ := lc_factor_map hj.isClassEmb_true isInnerModel_true hM hU
  refine hU.isClosedSeq (isCritP_extUlt hj hκ hγ hκγ hU) hδ (hκ.1.1 _ hδκ) (hU.isClosedExt_iff.2 fun f hf => ?_)
  obtain ⟨β, hβ, h1⟩ := bounded_of_sizeLt_cof (hγ.1.isLim hγ.2.1) (a := δ) ⟨δ, hcof, .refl δ⟩
    (F := app f) (by prove_def) fun ξ hξ => hf.app_mem hξ
  refine (hk.agree_Hc hE hM hγ hω hk2 (hγ.subset_prod_mem hω
    (ord_mem_Hc hγ.1 hγ.2.1 (hO.trans hδκ hκγ)) (ord_mem_Hc hγ.1 hγ.2.1 hβ)
      (hf.isFn.isFunc h1).1)).2 ?_
  exact hcl f hf.isFn fun ξ hξ => hM.ord _ (hO.mem (hf.app_mem hξ))

end Ultrapower

section Main

variable (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ)

include hN hδ hω hc ha

/-- **The claim (3.1) in the proof of Theorem 6.22.** If the critical point of `i : V → P` is greater than
`δ` and `P` is closed under sequences of length `δ`, then `i(N) ⊆ N`, by Lemma 6.12. -/
theorem imCls_subset_of_isClosedSeq (hi : IsEmbedding i P) (hκ : IsCritP i κ) (hδκ : δ ∈ κ)
    (hcl : IsClosedSeq P δ) : ∀ x, imCls i N x → N x := by
  have hiδ : i δ = δ := hκ.2.1 δ hδκ
  refine lemma6_12 hN hδ hω hc ha hi.isInnerModel hcl (isInnerModel_imCls hi hN)
    (fun x hx => imCls_subset hi hx) (hiδ ▸ hasCoverIn_imCls hi hN hc)
    (hiδ ▸ hasApproxIn_imCls hi hN ha) fun x hx ⟨α, _, h3⟩ => ?_
  rw [← hi.map_eq_of_mem_Hc (hδ.1.1.1 _ hω) hκ hδκ hx, hi.mem_iff] at h3
  exact ((mem_sep hN.definable).1 h3).2

/-- **The claim (1.1) in the proof of Theorem 6.22.** Let `γ > κ` be a strong limit cardinal with
`cof(γ) > δ`, and let `E` be the extender of length `γ` given by `j`. Then `j_E(N) ⊆ N`, the classes
`j_E(N)` and `j(N)` have the same elements in `H(γ)`, and `E ∩ N ∈ N`. -/
theorem derExt_mem_of_isClosedSeq (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ)
    (hcl : IsClosedSeq M δ) (hγ : IsStrongLimit γ) (hκγ : κ ∈ γ) (hcof : δ ∈ cof γ) :
    (∀ x, x ∈ Hc γ → imCls j N x → N x) ∧ N (derExt N j γ) := by
  have hT := isInnerModel_true (V := V)
  have hM := hj.isInnerModel
  have hO := hγ.1.1
  have hωγ := hO.trans (hκ.1.trans hω hδκ) hκγ
  -- the ultrapower embedding by the extender `E` of length `γ`
  obtain ⟨jE, ME, -, hU, hE, -⟩ := hj.isClassEmb_true.exists_isUltExt hT hM hO
  have hjE := hU.isEmbedding
  have hκE := isCritP_extUlt hj hκ hγ hκγ hU
  have hclE := isClosedSeq_extUlt hj hκ hγ hκγ hU hδ.isCard hωγ hδκ hcof hcl
  -- the claim (3.1)
  have h1 := imCls_subset_of_isClosedSeq hN hδ hω hc ha hjE hκE hδκ hclE
  obtain ⟨k, hk, hk1, hk2, -⟩ := lc_factor_map hj.isClassEmb_true hT hM hU
  have hjN := isInnerModel_imCls hj hN
  have hEN := isInnerModel_imCls hjE hN
  have hcE := isClassEmb_imCls hjE hN
  refine ⟨fun x hx h => h1 x (((hk.imCls_factor hjE hj hN fun x => hk1 x trivial).agree_Hc hEN hjN hγ hωγ
    hk2 hx).2 h), ?_⟩
  -- the `N`-extenders of length `γ` given by `j` and by `j_E` are equal
  have h2 : derExt N jE γ = derExt N j γ := by
    have hl := lc_lenBase_eq hj.isClassEmb_true hT hM hU
    refine IsFn.ext (x := fins γ) (isFn_lam _ (lc_dt_derExt_body hcE hN _))
      (isFn_lam _ (lc_dt_derExt_body (isClassEmb_imCls hj hN) hN _)) fun s hs => SetModel.ext fun Z => ?_
    rw [lc_app_derExt hcE hN hs, lc_app_derExt (isClassEmb_imCls hj hN) hN hs, hl]
    exact and_congr_right fun h3 => and_congr_right fun _ =>
      lc_mem_map_iff hj.isClassEmb_true hT hM hU hs trivial h3
  -- the claim (2.1) and the Universality Theorem
  rw [← h2]
  exact (derExt_mem_iff hcE hN hEN hδ ha hO hκE.2.1 (hκ.1.1 δ hδκ) hκγ).1 fun A hA _ =>
    hN.inter (h1 _ (hcE.mem A hA)) (FinSeq_mem hN (hN.ord _ hO))

/-- **Theorem 6.22** (`thm:6.22`, Hamkins). Let `δ` be an uncountable regular cardinal, and let `N` be
an inner model with the `δ`-cover and the `δ`-approximation property. Let `j : V → M` be an elementary
embedding with critical point greater than `δ`, such that `M` is closed under sequences of length `δ`.
Then `j(N) ⊆ N`, and `j ↾ (N ∩ V_α) ∈ N` for every ordinal `α`. -/
theorem theorem6_22 (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ)
    (hcl : IsClosedSeq M δ) :
    (∀ x, imCls j N x → N x) ∧ ∀ α, IsOrd α → N (lam (sep (Vs α) N) j) := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  have hsucc := cardSucc_spec (leC_of_subset hωδ)
  -- strong limit cardinals of cofinality greater than `δ`
  have hex : ∀ α, IsOrd α → ∃ γ, IsStrongLimit γ ∧ α ∈ γ ∧ κ ∈ γ ∧ δ ∈ cof γ ∧
      ∀ β, β ∈ γ → SizeLt (Vs β) γ := fun α hα => by
    obtain ⟨γ, h1, h2, h3, h4⟩ := exists_isStrongLimit (hα.union hκ.1) hsucc.1.1
    exact ⟨γ, h1, (hα.mem_of_subset_of_mem h1.1.1 (fun x hx => mem_union.2 (.inl hx)) h2),
      (hκ.1.mem_of_subset_of_mem h1.1.1 (fun x hx => mem_union.2 (.inr hx)) h2),
      h3 _ (mem_cardSucc_self hδ.1.1 hωδ), h4⟩
  have h1 : ∀ x, imCls j N x → N x := fun x hx => by
    obtain ⟨γ, hγ, h2, hκγ, hcof, h3⟩ := hex _ (isOrd_rk x).succ
    refine (derExt_mem_of_isClosedSeq hN hδ hω hc ha hj hκ hδκ hcl hγ hκγ hcof).1 x ?_ hx
    exact (mem_Hc hγ.1).2 ⟨Vs (succ (rk x)), isTrans_Vs (isOrd_rk x).succ, h3 _ h2,
      (mem_Vs (isOrd_rk x).succ).2 (mem_succ.2 (.inr rfl))⟩
  refine ⟨h1, fun α hα => ?_⟩
  obtain ⟨θ, g, hθ, hg, hb, -⟩ := hN.exists_enum (hN.Vs_mem hα)
  obtain ⟨γ, hγ, h2, hκγ, hcof, -⟩ := hex _ (hj.isOrd_iff.2 hθ)
  exact lam_mem_of_enum hj hN hγ.1.1 (derExt_mem_of_isClosedSeq hN hδ hω hc ha hj hκ hδκ hcl hγ hκγ hcof).2
    hθ (hγ.1.1.1 _ h2) hg hb (h1 _ ((isClassEmb_imCls hj hN).mem g hg))

end Main

end Woodin2019
