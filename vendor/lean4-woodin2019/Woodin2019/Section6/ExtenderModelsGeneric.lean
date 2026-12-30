module

public import Woodin2019.Section6.ExtenderModels
public import Woodin2019.Section6.PairComponents
public import Woodin2019.Section6.ExtenderSpace
public import Woodin2019.Section6.Genericity
public import Woodin2019.Section6.ProductAbsolute
public import Woodin2019.Section6.ExtenderClosed
public import Woodin2019.Section6.WeakExtenderCover
public import Woodin2019.Section6.CorrectnessWoodin

/-!
# Extenders that are not generic over their ultrapowers

Let `δ` be supercompact, `E ∈ V_δ` an extender and `N = Ult₀(V, E)`. This file proves Lemma 6.55: `N` is a
weak extender model for the supercompactness of `δ`, but if `κ_E = ι_E` and `N` is closed under sequences of
length `κ_E`, then `E` is not set generic over `N`.

* `fn_mem_of_isClosedSeq`: an inner model closed under `κ`-sequences contains the functions on sets of size at
  most `κ` with values in it.
* `IsUltExt.exists_ult_eq`: the ultrapower embedding by `E` of an inner model that contains `N` and `E` agrees
  with `j_E` on the ordinals.
* `IsUltExt.mem_of_extender_mem`: `V = N[E]`.
* `IsUltExt.exists_isCardIn_not_isCard`: arbitrarily large cardinals of `N` are not cardinals.
* `IsForcingExt.isCard_of_isBeth`: a forcing extension by a small forcing notion preserves large cardinals `λ`
  with `|V_λ| = λ`.
* `not_hasGenericity`: an inner model with the `δ`-cover property that has no generic extension with a given
  element of `V_δ` does not have the `δ`-genericity property.
* `lemma6_55_1`, `lemma6_55_2`, `lemma6_55_3`: the statements of the notes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M W : V → Prop} {j : V → V} {δ E η κ : V}

/-- An inner model that is closed under sequences of length `κ` contains every function on a set of size at
most `κ` with arguments and values in the inner model. -/
theorem fn_mem_of_isClosedSeq (hN : IsInnerModel N) (hcl : IsClosedSeq N κ) {x f : V} (hx : x ≼ᶜ κ)
    (hxN : ∀ z, z ∈ x → N z) (hf : IsFn f x) (hfN : ∀ z, z ∈ x → N (app f z)) : N f := by
  by_cases h0 : ∃ a, a ∈ x
  · obtain ⟨e, he, hs⟩ := exists_surj hx h0
    have h1 : N e := hcl e he.isFn fun α hα => hxN _ (he.app_mem hα)
    have h2 : N (lam κ fun ξ => app f (app e ξ)) := hcl _ (isFn_lam _ (by prove_def)) fun α hα => by
      rw [app_lam hα (by prove_def)]
      exact hfN _ (he.app_mem hα)
    have h3 : f = repl (dom e) fun ξ => opair (app e ξ) (app (lam κ fun ξ => app f (app e ξ)) ξ) := by
      refine SetModel.ext fun w => ?_
      rw [mem_repl (by prove_def), he.isFn.dom_eq]
      constructor
      · intro hw
        obtain ⟨a, ha, rfl⟩ := hf.mem_iff.1 hw
        obtain ⟨ξ, hξ, rfl⟩ := hs a ha
        exact ⟨ξ, hξ, by rw [app_lam hξ (by prove_def)]⟩
      · rintro ⟨ξ, hξ, rfl⟩
        rw [app_lam hξ (by prove_def)]
        exact hf.opair_app_mem (he.app_mem hξ)
    rw [h3]
    exact hN.s1T_mem₄ (F := fun _ a b _ _ => repl (dom a) fun ξ => opair (app a ξ) (app b ξ)) (by prove_s1)
      h1 h2 h2 h2
  · have h1 : f = ∅ := eq_empty_iff.2 fun w hw => by
      obtain ⟨a, ha, -⟩ := hf.mem_iff.1 hw
      exact h0 ⟨a, ha⟩
    exact h1 ▸ hN.empty

/-- If `κ_E = ι_E`, then every ordinal is `j_E(f)(s)` for an ordinal `θ`, a function `f : B → θ` on a set `B`
of size at most `κ_E`, and a finite set `s ⊆ η`. The set `B` consists of finite sets of ordinals. -/
theorem IsUltExt.exists_rep_short (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ)
    (hι : κ = extSpace j M) {γ : V} (hγ : IsOrd γ) :
    ∃ l θ f s, IsOrd l ∧ fins l ≼ᶜ κ ∧ IsOrd θ ∧ IsFunc f (fins l) θ ∧ s ∈ fins η ∧ γ = app (j f) s := by
  have hT := isInnerModel_true (V := V)
  have hM := hU.isInnerModel hT
  have hκc : IsCard κ := hι ▸ hU.extSpace_spec.1
  have hω : omega ⊆ κ := hκ.1.1 _ (text1_4_crit hU.emb hT hM hκ).2
  have hjO : IsOrd (j κ) := (hU.emb.isOrd_iff hT hM trivial).2 hκ.1
  have hsize : ∀ {l}, l ⊆ κ → fins l ≼ᶜ κ := fun hl => by
    have h1 := isReg_cardSucc (γ := κ) hω
    obtain ⟨α, hα, h3⟩ := fins_sizeLt (h1.1.smallCard h1.2) (⟨κ, mem_cardSucc_self hκ.1 hω, .refl _⟩ :
      SizeLt κ (cardSucc κ))
    exact (leC_of_subset (fins_mono hl)).trans (h3.trans ((cardSucc_spec (leC_of_subset hω)).2 α |>.1 hα).2)
  -- an extender of length `μ ≤ η` with the same ultrapower and measures on `[κ]^{<ω}`
  obtain ⟨F, μ, hF, hl, hμ⟩ : ∃ F μ, IsUltExt (fun _ => True) F μ j M ∧ lenBase j μ ⊆ κ ∧ μ ⊆ η := by
    rcases (hjO.mem_or_subset hU.isOrd).symm.imp_right (hU.isOrd.1 _) with h1 | h1
    · exact ⟨E, η, hU, lst_subset hκ.1 h1 (by have := hU.emb.def_j; prove_def), Subset.refl _⟩
    · have hrep := (hU.crit_eq_extSpace_iff hκ hκc).1 hι
      refine ⟨_, j κ, ⟨hU.emb, hU.def_M, hU.trans, hjO, ⟨κ, hκ.1, Subset.refl _⟩, rfl, fun y hy => ?_⟩,
        lst_subset hκ.1 (Subset.refl _) (by have := hU.emb.def_j; prove_def), h1⟩
      obtain ⟨f, s, hs, rfl⟩ := hrep y hy
      obtain ⟨g, t, h2, h3, h4, h5⟩ := (lc_seedHull_iff hU.emb hT hM hjO).2 ⟨f, s, trivial, hs, rfl⟩
      exact ⟨g, t, h2, h3, h4, h5⟩
  have h1 : γ ∈ j (succ γ) := hU.emb.subset_map hT hM hγ.succ _ (mem_succ.2 (.inr rfl))
  obtain ⟨f, s, -, hf, hs, h2⟩ := hF.exists_rep_mem hT trivial h1
  exact ⟨lenBase j μ, succ γ, f, s, (lc_lenBase hF.emb hT hM hF.isOrd).1, hsize hl, hγ.succ, hf,
    fins_mono hμ s hs, h2⟩

/-- Suppose that `κ_E = ι_E` and that an inner model `K` is closed under sequences of length `κ_E`. Let `W ⊇ K` be
an inner model that contains `E`. Then `E` is a `W`-extender, and its ultrapower embedding
`k_E : W → Ult₀(W, E)` agrees with `j_E : V → Ult₀(V, E)` on the ordinals. For `K = Ult₀(V, E)` and `W = K[E]`
this is the first step in the proof of Claim (1.1) of Lemma 6.55.

The factor map `σ : Ult₀(W, E) → j_E(W)` sends `k_E(f)(s)` to `j_E(f)(s)`. Every ordinal is `j_E(f)(s)` for a
function `f` from a set of size `κ_E` to the ordinals, and `f ∈ K`. So `σ` is an order isomorphism of the ordinals. -/
theorem IsUltExt.exists_ult_eq {K : V → Prop} (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ)
    (hι : κ = extSpace j M) (hK : IsInnerModel K) (hcl : IsClosedSeq K κ) (hW : IsInnerModel W)
    (hKW : ∀ x, K x → W x) (hE : W E) :
    ∃ k M', IsUltExt W E η k M' ∧ ∀ α, IsOrd α → k α = j α := by
  have hT := isInnerModel_true (V := V)
  have hM := hU.isInnerModel hT
  have hi := hU.emb.isEmbedding hM
  have hj := isClassEmb_imCls hi hW
  have hI := isInnerModel_imCls hi hW
  -- `E` is a `W`-extender
  have hE' : derExt W j η = E := by
    rw [hU.eq]
    refine (isFn_lam _ (lc_dt_derExt_body hj hW _)).ext (isFn_lam _ (lc_dt_derExt_body hU.emb hT _)) fun s hs =>
      SetModel.ext fun Z => ?_
    change Z ∈ app (derExt W j η) s ↔ Z ∈ app (derExt (fun _ => True) j η) s
    rw [lc_app_derExt hj hW hs, lc_app_derExt hU.emb hT hs]
    refine ⟨fun h => ⟨h.1, trivial, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
    have h1 : Z ∈ app E s := by rw [hU.eq, lc_app_derExt hU.emb hT hs]; exact h
    have h2 : W (app E s) := hW.s1T_mem₄ (F := fun _ E s _ _ => app E s) (by prove_s1) hE
      (hW.trans _ _ (hW.fins (hW.ord _ hU.isOrd)) hs) hE hE
    exact hW.trans _ _ h2 h1
  obtain ⟨k, M', σ, h1, hM', hσ, hjσ, hση⟩ := hj.exists_isUltExt hW hI hU.isOrd
  have hσf : ∀ {s}, s ∈ fins η → σ s = s := fun hs => hσ.map_fins hM' hI (hM'.ord _ hU.isOrd) hση hs
  -- the factor map fixes the ordinals
  have hσO : ∀ γ, IsOrd γ → σ γ = γ := fun γ hγ => by
    refine IsOrd.induction (P := fun γ => σ γ = γ) (fun γ hγ ih => ?_) hγ (by have := hσ.def_j; prove_def)
    obtain ⟨l, θ, f, s, hl, hlκ, hθ, hf, hs, h2⟩ := hU.exists_rep_short hκ hι hγ
    have hB : K (fins l) := hK.fins (hK.ord _ hl)
    have hfW : W f := hKW _ (fn_mem_of_isClosedSeq hK hcl hlκ (fun z hz => hK.trans _ _ hB hz) hf.isFn
      fun z hz => hK.ord _ (hθ.mem (hf.app_mem hz)))
    have hsM : M' s := hM'.trans _ _ (hM'.fins (hM'.ord _ hU.isOrd)) hs
    have h3 : γ = σ (app (k f) s) := by
      rw [hσ.map_app hM' hI (h1.emb.mem _ hfW) hsM, ← hjσ f hfW, hσf hs, h2]
    have hyM : M' (app (k f) s) := hM'.s1T_mem₄ (F := fun _ a b _ _ => app a b) (by prove_s1)
      (h1.emb.mem _ hfW) hsM hsM hsM
    set y := app (k f) s
    have hy : IsOrd y := (hσ.isOrd_iff hM' hI hyM).1 (h3 ▸ hγ)
    rcases (hy.mem_or_subset hγ) with h4 | h4
    · exact (mem_irrefl y (by have h5 := ih y h4; rw [← h3] at h5; rwa [h5] at h4)).elim
    · have h5 : y ⊆ γ := h3 ▸ hσ.subset_map hM' hI hy
      have h6 : γ = y := Subset.antisymm h4 h5
      exact (congrArg σ h6).trans h3.symm
  refine ⟨k, M', hE' ▸ h1, fun α hα => ?_⟩
  rw [hjσ α (hW.ord _ hα), hσO _ ((h1.emb.isOrd_iff hW hM' (hW.ord _ hα)).2 hα)]

/-- Claim (1.1) in the proof of Lemma 6.55: suppose that `κ_E = ι_E` and that an inner model `K` is closed under
sequences of length `κ_E`. An inner model `W` that contains `E` and includes `M = Ult₀(V, E)` and `K` contains
every set. For `K = M` this says that `V = M[E]`.

Let `k_E : W → Ult₀(W, E)` be the ultrapower embedding. It is a class of `W`, and it agrees with `j_E` on the
ordinals. So for a set `A` of ordinals, `A = {α | k_E(α) ∈ j_E(A)}` belongs to `W`. -/
theorem IsUltExt.mem_of_extender_mem {K : V → Prop} (hU : IsUltExt (fun _ => True) E η j M)
    (hκ : IsCritP j κ) (hι : κ = extSpace j M) (hK : IsInnerModel K) (hcl : IsClosedSeq K κ)
    (hW : IsInnerModel W) (hMW : ∀ x, M x → W x) (hKW : ∀ x, K x → W x) (hE : W E) (x : V) : W x := by
  have hT := isInnerModel_true (V := V)
  have hM := hU.isInnerModel hT
  obtain ⟨k, M', hk, hkj⟩ := hU.exists_ult_eq hκ hι hK hcl hW hKW hE
  obtain ⟨θ, R, e, hθ, -, -, hR, he, ⟨α, hα, rfl⟩, -⟩ := hT.exists_code (x := x) trivial
  have hkd := hk.emb.def_j
  have hJ : W (lam θ k) := (hk.cr_mem hW hE (hW.ord _ hθ) hθ.1).2
  set J := lam θ k
  have hJ' : ∀ α, α ∈ θ → app J α = j α := fun α hα => by
    rw [app_lam hα hkd, hkj α (hθ.mem hα)]
  have h1 : R = sep (prod θ θ) fun w => opair (app J (pfst w)) (app J (psnd w)) ∈ j R :=
    SetModel.ext fun w => by
      rw [mem_sep]
      have h2 : w ∈ prod θ θ → (opair (app J (pfst w)) (app J (psnd w)) ∈ j R ↔ w ∈ R) := fun hw => by
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hw
        rw [pfst_opair, psnd_opair, hJ' a ha, hJ' b hb, ← hU.emb.map_s1T₄ hT hM
          (F := fun _ a b _ _ => opair a b) (by prove_s1) (a := a) (b := b) (c := a) (d := a) trivial
            trivial trivial trivial]
        exact (hU.emb.isEmbedding hM).mem_iff
      exact ⟨fun h => ⟨hR w h, (h2 (hR w h)).2 h⟩, fun h => (h2 h.1).1 h.2⟩
  refine hW.coll_mem (hW.ord _ hθ) ?_ he hα
  rw [h1]
  exact hW.s1T_mem₄ (F := fun _ θ J R _ => sep (prod θ θ) fun w =>
    opair (app J (pfst w)) (app J (psnd w)) ∈ R) (by prove_s1) (hW.ord _ hθ) hJ
      (hMW _ (hU.emb.mem _ trivial)) hJ

/-- Let `j : V → M` be the ultrapower embedding by an extender. Then arbitrarily large cardinals of `M` are
not cardinals. Let `λ` be a cardinal of cofinality `κ`, the critical point of `j`, with `|V_λ| = λ` and
`E ∈ V_λ`. Then `γ = sup j[λ] < j(λ)`. The map `A ↦ j(A) ∩ V_γ` is an injection of the subsets of `V_λ` in
`V_{γ+1} ∩ M`, which has size less than `j(λ)` in `M`. The set `j(λ)` consists of the values `j(f)(s)` for
`f : [η̄]^{<ω} → λ`, and so it injects into the set of the subsets of `V_λ`. -/
theorem IsUltExt.exists_isCardIn_not_isCard (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ)
    {ρ : V} (hρ : IsOrd ρ) : ∃ l, IsBeth l ∧ ρ ∈ j l ∧ IsCardIn M (j l) ∧ ¬ IsCard (j l) := by
  have hT := isInnerModel_true (V := V)
  have hM := hU.isInnerModel hT
  have hi := hU.emb.isEmbedding hM
  have := hM.zfc
  have hjd := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => hU.emb.lc_dt hf
  have hκr : IsReg κ := by
    have h := (text1_4_crit hU.emb hT hM hκ).1
    exact ⟨h.1, fun α hα f hf => h.2 α hα f trivial hf⟩
  have hB := lc_lenBase hU.emb hT hM hU.isOrd
  have hbase := lc_fins_base hU.emb hT hM hU.isOrd
  -- the cardinal `λ`
  set ζ := (ρ ∪ η) ∪ lenBase j η with hζ
  have hζO : IsOrd ζ := (hρ.union hU.isOrd).union hB.1
  set l := bthL ζ κ with hl
  have h0κ : ∅ ∈ κ := hκr.1.1.trans empty_mem_omega (text1_4_crit hU.emb hT hM hκ).2
  have hlb : IsBeth l := isBeth_bthL hζO h0κ
  have hlL := hlb.1
  have hζl : ζ ∈ l := mem_bthL.2 ⟨∅, h0κ, (bthS_spec hζO ∅).1.2.1⟩
  have hsubl : ∀ {α}, IsOrd α → α ⊆ ζ → α ∈ l := fun hα h => hα.mem_of_subset_of_mem hlL.1 h hζl
  have hρl : ρ ∈ l := hsubl hρ fun x hx => mem_union.2 (.inl (mem_union.2 (.inl hx)))
  have hηl : η ∈ l := hsubl hU.isOrd fun x hx => mem_union.2 (.inl (mem_union.2 (.inr hx)))
  have hBl : lenBase j η ∈ l := hsubl hB.1 fun x hx => mem_union.2 (.inr hx)
  have hjl : IsOrd (j l) := hi.isOrd_iff.2 hlL.1
  -- a bound `γ < j(λ)` for `j[λ]`
  obtain ⟨γ, hγ, hγ'⟩ : ∃ γ, γ ∈ j l ∧ ∀ α, α ∈ l → j α ∈ γ := by
    let F : V := lam κ (bthS ζ)
    have hF : IsFunc F κ l := (isFn_lam _ (by prove_def)).isFunc fun α hα => by
      rw [app_lam hα (by prove_def)]; exact bthS_mem_bthL hζO hκr.1 hα
    have h1 := hi.isFunc_iff.2 hF
    have h2 : κ ∈ j κ := hi.lc_crit_mem hκ
    refine ⟨app (j F) κ, h1.app_mem h2, fun α hα => ?_⟩
    obtain ⟨ξ, hξ, h3⟩ := mem_bthL.1 hα
    have h4 := (hU.emb.d1_iff hT hM (P := fun A (c : Fin 2 → A) => ∀ a, a ∈ c 0 → ∀ b, b ∈ a →
      app (c 1) b ⊆ app (c 1) a) (by prove_s1) ![κ, F] fun _ => trivial).2 fun a ha b hb => by
        have ha : a ∈ κ := ha
        change app (lam κ (bthS ζ)) b ⊆ app (lam κ (bthS ζ)) a
        rw [app_lam ha (by prove_def), app_lam (hκr.1.1.trans hb ha) (by prove_def)]
        exact (bthS_spec hζO a).1.1.1.1.1 _ ((bthS_spec hζO a).1.2.2 b hb)
    have h5 : app (j F) ξ ⊆ app (j F) κ := h4 κ h2 ξ hξ
    refine h5 _ ?_
    have h6 : app (j F) ξ = j (app F ξ) := by
      rw [hi.map_app, hκ.2.1 ξ hξ]
    rw [h6, app_lam hξ (by prove_def)]
    exact hi.mem_iff.2 h3
  have hγO := hjl.mem hγ
  -- `j(λ)` is a cardinal of `M` with `|V_{j(λ)}| = j(λ)` in `M`
  have hbM : IsBeth (hi.toFun l) := (hi.up_iff (P := fun _ c => IsBeth (c 0)) (by unfold IsBeth; prove_up)
    ![l]).2 hlb
  refine ⟨l, hlb, ?_, (isCardIn_iff hM.trans (hi.toFun l)).2 hbM.isCard, fun hcard => ?_⟩
  · exact hi.subset_map hlL.1 _ hρl
  -- the size of `V_{γ+1} ∩ M` is less than `j(λ)`
  have hjlL : IsLim (j l) := hcard.isLim (Subset.trans (hlL.1.1 _ hlb.2.1) (hi.subset_map hlL.1))
  have hY : SizeLt (sep (Vs (succ γ)) M) (j l) := by
    let Y : classSub M := ⟨_, hM.Vs_mem hγO.succ⟩
    have h1 : Y ∈ Vs (hi.toFun l) := (hM.emb.mem_Vs_iff hbM.1.1).1 (isTrans_mem_Vs hjlL
      (fun z hz => ((mem_sep hM.definable).1 hz).1) (Vs_mem_Vs_of_mem (hjlL.2.2 _ hγ)))
    exact ((sizeLtIn_iff hM.trans Y (hi.toFun l)).2 (hbM.sizeLt_of_mem h1)).sizeLt
  refine hcard.sizeLt_iff.1 hY ?_
  -- codes in `V_λ` for the elements of `j(λ)`
  let c : V → V := fun A => app (j (dom A)) (sUnion (ran A))
  have hc : DT fun d : Fin 1 → V => c (d 0) := by prove_def
  have hcode : ∀ y, y ∈ j l → ∃ A, A ⊆ Vs l ∧ y = c A := fun y hy => by
    obtain ⟨f, s, -, hf, hs, rfl⟩ := hU.exists_rep_mem hT trivial hy
    have h1 : dom (prod f (upair s s)) = f := SetModel.ext fun w => by
      rw [mem_dom]
      exact ⟨fun ⟨v, hv⟩ => (opair_mem_prod.1 hv).1, fun hw => ⟨s, opair_mem_prod.2 ⟨hw, by simp⟩⟩⟩
    have h2 : ran (prod f (upair s s)) = upair s s := SetModel.ext fun w => by
      rw [mem_ran]
      refine ⟨fun ⟨v, hv⟩ => (opair_mem_prod.1 hv).2, fun hw => ?_⟩
      exact ⟨_, opair_mem_prod.2 ⟨hf.opair_app_mem (empty_mem_fins (lenBase j η)), hw⟩⟩
    have hBV : fins (lenBase j η) ∈ Vs l := fins_mem_Vs_of_isLim hlL (ord_mem_Vs hlL hBl)
    refine ⟨prod f (upair s s), fun w hw => ?_, ?_⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hw
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hf.1 a ha)
      have h3 : b = s := by simpa using hb
      have h4 := isTrans_Vs hlL.1
      exact opair_mem_Vs hlL (opair_mem_Vs hlL (h4 _ hBV x hx) (ord_mem_Vs hlL hy)) (h3 ▸
        h4 _ (fins_mem_Vs_of_isLim hlL (ord_mem_Vs hlL hηl)) s hs)
    · simp only [c]
      rw [h1, h2, lc_sUnion_singleton]
  obtain ⟨h, hh, hh'⟩ := exists_fn (R := fun y A => A ⊆ Vs l ∧ y = c A) (j l) hcode
  refine leC_of (F := fun y => j (app h y) ∩ Vs γ) (fun y hy => ?_) fun y z hy hz hyz => ?_
  · have h1 : M (j (app h y) ∩ sep (Vs γ) M) := hM.inter (hi.mem _) (hM.Vs_mem hγO)
    have h2 : j (app h y) ∩ sep (Vs γ) M = j (app h y) ∩ Vs γ := SetModel.ext fun z => by
      rw [mem_inter, mem_inter, mem_sep hM.definable]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hM.trans _ _ (hi.mem _) h.1⟩⟩
    refine (mem_sep hM.definable).2 ⟨?_, h2 ▸ h1⟩
    rw [Vs_succ hγO]
    exact mem_power.2 fun z hz => (mem_inter.1 hz).2
  · have hjV : ∀ a, a ∈ Vs l → j a ∈ Vs γ := fun a ha => by
      have h1 := hlL.2.2 _ ((mem_Vs hlL.1).1 ha)
      have h2 := hi.mem_iff.2 (mem_Vs_succ_rk a)
      exact Vs_mono (hγO.mem (hγ' _ h1)) hγO (hγO.1 _ (hγ' _ h1)) _
        ((hi.mem_map_Vs (isOrd_rk a).succ).1 h2).2
    have h1 : ∀ a, a ∈ Vs l → (a ∈ app h y ↔ a ∈ app h z) := fun a ha => by
      have h2 : j a ∈ j (app h y) ∩ Vs γ ↔ j a ∈ j (app h z) ∩ Vs γ := by rw [hyz]
      rw [mem_inter, mem_inter, hi.mem_iff, hi.mem_iff] at h2
      simpa [hjV a ha] using h2
    have h2 : app h y = app h z := SetModel.ext fun a =>
      ⟨fun ha => (h1 a ((hh' y hy).1 a ha)).1 ha, fun ha => (h1 a ((hh' z hz).1 a ha)).2 ha⟩
    rw [(hh' y hy).2, (hh' z hz).2, h2]

/-- Let `V = N[g]` for a forcing notion `P ∈ V_l`, where `l` is a cardinal of `N` with `|V_l| = l` in `N`.
Then `l` is a cardinal. The regular cardinals of `N` between the size of `P` and `l` remain regular. -/
theorem IsForcingExt.isCard_of_isBeth {P R g : V} (h : IsForcingExt N P R g) (hN : IsInnerModel N)
    {l : classSub N} (hl : haveI := hN.zfc; IsBeth l) (hP : P ∈ Vs (l : V)) : IsCard (l : V) := by
  have := hN.zfc
  have hlO : IsOrd (l : V) := hN.emb.isOrd_iff.2 hl.1.1
  refine ⟨hlO, fun α hα h1 => ?_⟩
  let a : classSub N := ⟨α, hN.trans _ _ l.2 hα⟩
  let p : classSub N := ⟨P, h.mem_P⟩
  have ha : a ∈ Vs l := ord_mem_Vs hl.1 (coe_mem_coe.1 hα)
  have hp : p ∈ Vs l := (hN.emb.mem_Vs_iff hl.1.1).1 hP
  have hβ : succ (rk (upair a p)) ∈ l := hl.1.2.2 _ ((mem_Vs hl.1.1).1 (by
    have h2 := opair_mem_Vs hl.1 ha hp
    exact isTrans_Vs hl.1.1 _ h2 _ (by simp [opair])))
  obtain ⟨ν, hν, h2, h3⟩ := hl.exists_smallCard (Vs_mem_Vs_of_mem hβ)
  have hT := isTrans_Vs (isOrd_rk (upair a p)).succ
  have h4 : ∀ x : classSub N, x ∈ upair a p → SizeLt x ν := fun x hx =>
    .mono (leC_of_subset (hT _ (hT _ (mem_Vs_succ_rk _) x hx))) h2
  have hνr : IsReg (ν : V) := h.isReg_of_cc hN ((isRegIn_iff hN.trans ν).2 hν.1)
    (by have := hN.emb.mem_iff.2 hν.2.1; rwa [hN.emb.map_omega] at this)
    ((isCCIn_iff hN.trans p ⟨R, h.mem_R⟩ ν).2 fun A hA => SmallCard.subset hA.1 (h4 p (by simp)))
  have h5 : SizeLt (a : V) ν := ((sizeLtIn_iff hN.trans a ν).2 (h4 a (by simp))).sizeLt
  exact hνr.isCard.sizeLt_iff.1 h5 ((leC_of_subset (hN.emb.subset_iff.2 h3)).trans h1)

/-- The extender `E` is not set generic over `M = Ult₀(V, E)`, if `κ_E = ι_E` and `M` is closed under
sequences of length `κ_E`: otherwise `V = M[E]` would be a generic extension `M[g]`, and all large
cardinals `λ` of `M` with `|V_λ| = λ` in `M` would be cardinals. -/
theorem IsUltExt.not_generic (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ)
    (hι : κ = extSpace j M) (hcl : IsClosedSeq M κ) {P R g : V} (hP : M P) (hR : M R)
    (hPR : IsPoset P R) (hg : IsGenericOver M P R g) : ¬ extCls M g E := fun hE => by
  have hT := isInnerModel_true (V := V)
  have hM := hU.isInnerModel hT
  have hi := hU.emb.isEmbedding hM
  have := hM.zfc
  have hG : GenData M P R g := ⟨hM, hP, hR, hPR, hg⟩
  have hF : IsForcingExt M P R g := ⟨hP, hR, hPR, hg, fun x =>
    hU.mem_of_extender_mem hκ hι hM hcl hG.isInnerModel (fun _ => hG.extCls_of_mem)
      (fun _ => hG.extCls_of_mem) hE x⟩
  obtain ⟨l, hl, h1, -, h2⟩ := hU.exists_isCardIn_not_isCard hκ (isOrd_rk P)
  have hbM : IsBeth (hi.toFun l) := (hi.up_iff (P := fun _ c => IsBeth (c 0)) (by unfold IsBeth; prove_up)
    ![l]).2 hl
  exact h2 (hF.isCard_of_isBeth hM hbM ((mem_Vs (hi.isOrd_iff.2 hl.1.1)).2 h1))

/-- The universe is an extension of itself by the forcing notion with one condition. -/
theorem isForcingExt_true :
    IsForcingExt (fun _ : V => True) (upair ∅ ∅) (prod (upair ∅ ∅) (upair ∅ ∅)) (upair ∅ ∅) := by
  have h1 : ∀ {p q : V}, p ∈ upair (∅ : V) ∅ → q ∈ upair (∅ : V) ∅ →
      Le (upair ∅ ∅) (prod (upair ∅ ∅) (upair ∅ ∅)) p q := fun hp hq =>
    ⟨hp, hq, opair_mem_prod.2 ⟨hp, hq⟩⟩
  have h0 : (∅ : V) ∈ upair (∅ : V) ∅ := by simp
  refine ⟨trivial, trivial, ⟨⟨∅, h0⟩, fun p hp => h1 hp hp, fun p q r h h' => h1 h.1 h'.2.1⟩,
    ⟨Subset.refl _, fun p q _ h => h.2.1, fun p q hp hq => ⟨∅, h0, h1 h0 hp, h1 h0 hq⟩,
      fun D _ hD h => ?_⟩, fun x => ⟨chk x, trivial, (ev_chk _ x).symm⟩⟩
  obtain ⟨d, hd, -⟩ := h ∅ h0
  exact ⟨d, hD d hd, hd⟩

/-- **Lemma 6.55, (2)** (`lem:6.55(2)`). Suppose that `δ` is supercompact and that `E ∈ V_δ` is an extender,
and let `N = Ult₀(V, E)`. Then `N` is a weak extender model for the supercompactness of `δ`.

This is Lemma 6.59 for a trivial forcing notion, and also Lemma 6.60 for `N = V`. It is the class of examples
that Remark 6.54 (`rem:6.54`) refers to. -/
theorem lemma6_55_2 (hδ : IsSupercompact δ) (hE : E ∈ Vs δ) (hU : IsUltExt (fun _ => True) E η j N) :
    IsWeakExtenderModel N δ := by
  have hT := isInnerModel_true (V := V)
  have := hT.zfc
  have hl := hδ.isInacc.1.1
  have h0 : succ (∅ : V) ∈ Vs δ := ord_mem_Vs hl (hl.2.2 _ (empty_mem_lim hl))
  refine lemma6_59 hT isForcingExt_true ?_ trivial ?_ hE hU
  · rwa [show upair (∅ : V) ∅ = succ ∅ from SetModel.ext fun z => by simp [mem_succ] ]
  · let f : classSub (fun _ : V => True) ≃[L] V := equivOfMem (Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩) fun x y => coe_mem_coe
    exact (UP.isSupercompact.map_iff f.toElementaryEmbedding ![⟨δ, trivial⟩]).1 hδ

/-- **Lemma 6.55, (1)** (`lem:6.55(1)`). Suppose that `δ` is supercompact and that `E ∈ V_δ` is an extender,
and let `N = Ult₀(V, E)`. Then `N` has the `δ`-cover property and the `δ`-approximation property. This
follows from (2) by Theorem 6.26. -/
theorem lemma6_55_1 (hδ : IsSupercompact δ) (hE : E ∈ Vs δ) (hU : IsUltExt (fun _ => True) E η j N) :
    HasCover N δ ∧ HasApprox N δ :=
  (theorem6_26 (lemma6_55_2 hδ hE hU)).symm

/-- If `E ∈ V_δ` is not set generic over the inner model `N`, and `N` has the `δ`-cover property, then `N`
does not have the `δ`-genericity property. The set `E` is coded by a relation on an ordinal below `δ`. -/
theorem not_hasGenericity (hN : IsInnerModel N) (hδ : IsInacc δ) (hc : HasCover N δ)
    (hE : E ∈ Vs δ) (h : ∀ P R g, N P → N R → IsPoset P R → IsGenericOver N P R g → ¬ extCls N g E) :
    ¬ HasGenericity N δ := fun hG => by
  have hs := hδ.smallCard
  have hl := hδ.1.1
  obtain ⟨θ, R, e, hθ, -, -, hR, he, ⟨α, hα, rfl⟩, hθδ⟩ := (isInnerModel_true (V := V)).exists_code
    (x := E) trivial
  have h1 : θ ∈ δ := by
    have h2 : upair (app e α) (app e α) ∈ Vs δ := isTrans_mem_Vs hl (fun z hz => by
      have h3 : z = app e α := by simpa using hz
      exact h3 ▸ mem_Vs_succ_rk _) (Vs_mem_Vs_of_mem (hl.2.2 _ ((mem_Vs hl.1).1 hE)))
    refine hθδ δ hδ.1.isCard (.mono (leC_of_subset (tc_subset (isTrans_Vs (isOrd_rk _).succ)
      (isTrans_Vs (isOrd_rk _).succ _ (mem_Vs_succ_rk _)))) (hδ.sizeLt_Vs (hl.2.2 _ ((mem_Vs hl.1).1 h2))))
  have h2 : SizeLt θ δ := ⟨θ, h1, .refl _⟩
  obtain ⟨P, R', g, hP, hR', hPR, -, hg, τ, hτ, h3⟩ := (lemma6_52 hN hδ.1 hδ.2.1).1 ⟨hc, hG⟩ R
    (fun w hw => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hR w hw)
      exact hN.opair (hN.ord _ (hθ.mem ha)) (hN.ord _ (hθ.mem hb)))
    (SmallCard.subset hR (hs.2.2 _ _ h2 h2))
  have := hN.zfc
  have hG' : GenData N P R' g := ⟨hN, hP, hR', hPR, hg⟩
  exact h P R' g hP hR' hPR hg (hG'.isInnerModel.coll_mem (hG'.isInnerModel.ord _ hθ) ⟨τ, hτ, h3⟩ he hα)

/-- **Lemma 6.55, (3)** (`lem:6.55(3)`). Suppose that `δ` is supercompact and that `E ∈ V_δ` is an extender,
and let `N = Ult₀(V, E)`. If `κ_E = ι_E` and `N` is closed under sequences of length `κ_E`, then `E` is not
set generic over `N`, and `N` does not have the `δ`-genericity property.

The proof is that of the notes. First `V = N[E]`: an inner model that contains `N` and `E` contains every set
(`IsUltExt.mem_of_extender_mem`), because its ultrapower embedding by `E` agrees with `j_E` on the ordinals
(`IsUltExt.exists_ult_eq`). Then arbitrarily large cardinals of `N` are not cardinals of `V`. The notes state
the second fact without proof. The proof here
(`IsUltExt.exists_isCardIn_not_isCard`) counts the subsets of `V_λ` in the ultrapower, for the cardinals `λ`
of cofinality `κ_E` with `|V_λ| = λ`.

The cardinal `ι_E` is that of `extSpace`, whose definition corrects the formula that the notes print. With
the printed formula, `κ_E = ι_E` fails for every extender (`IsUltExt.crit_mem_extSpace_printed`). -/
theorem lemma6_55_3 (hδ : IsSupercompact δ) (hE : E ∈ Vs δ) (hU : IsUltExt (fun _ => True) E η j N)
    (hκ : IsCritP j κ) (hι : κ = extSpace j N) (hcl : IsClosedSeq N κ) :
    (¬ ∃ P R g, N P ∧ N R ∧ IsPoset P R ∧ IsGenericOver N P R g ∧ ∃ τ, N τ ∧ E = ev g τ) ∧
      ¬ HasGenericity N δ := by
  have h : ∀ P R g, N P → N R → IsPoset P R → IsGenericOver N P R g → ¬ extCls N g E :=
    fun P R g hP hR hPR hg => hU.not_generic hκ hι hcl hP hR hPR hg
  exact ⟨fun ⟨P, R, g, hP, hR, hPR, hg, h1⟩ => h P R g hP hR hPR hg h1,
    not_hasGenericity (hU.isInnerModel isInnerModel_true) hδ.isInacc (lemma6_55_1 hδ hE hU).1 hE h⟩

end Woodin2019
