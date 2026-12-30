module

public import Woodin2019.Section6.IteratedUltrapowerClass
public import Woodin2019.Section6.Definability

/-!
# The `ω`-th iterate as an ultrapower by an extender

Let `U` be a normal measure on `κ`, let `M_n`, for `n ≤ ω`, be the iterates of `(V, U)`, and let
`j : V → M_ω` be the iterated ultrapower embedding.

* `IsMeasUlt.unique`: the ultrapower by a measure is unique, so `M_1 = Ult₀(V, U)` and `i 0 1 = j_U`
  (`IsIteration.eq_ult`).
* `IsIteration.isUltExt`: `M_ω = Ult₀(V, E)` for the extender `E` of length `j(κ)` derived from `j`.
* `IsIteration.map_κ_mem`, `IsIteration.derExt_mem_Vs`: if `κ < δ` and `δ` is strongly inaccessible, then
  `j(κ) < δ` and `E ∈ V_δ`.
* `IsIteration.isWeakExtenderModel`: if `δ` is supercompact, then `M_ω` is a weak extender model for the
  supercompactness of `δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

/-- The ultrapower of an inner model by a measure is unique. -/
theorem IsMeasUlt.unique {V : Type u} [L.Structure V] [IsZFC V] {N M M' : V → Prop} {j j' : V → V}
    {U κ : V} (h : IsMeasUlt N U κ j M) (h' : IsMeasUlt N U κ j' M') (hN : IsInnerModel N) :
    (∀ x, N x → j x = j' x) ∧ ∀ y, M y ↔ M' y := by
  have hM := h.isInnerModel hN
  have hM' := h'.isInnerModel hN
  have hκ : N κ := hN.ord _ h.crit.1
  have hj := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h.emb.lc_dt hf
  have hj' := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h'.emb.lc_dt hf
  have hNd := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => hN.dp hf
  -- the theorem of Łoś
  have hF : S1T fun A (c : Fin 4 → A) => sep (c 0) fun ξ => app (c 1) ξ ∈ app (c 2) ξ := by prove_s1
  have los : ∀ {j : V → V} {M : V → Prop}, IsMeasUlt N U κ j M → ∀ f g, N f → N g →
      (app (j f) κ ∈ app (j g) κ ↔ sep κ (fun ξ => app f ξ ∈ app g ξ) ∈ U) := fun {j M} h f g hf hg => by
    have hM := h.isInnerModel hN
    rw [h.mem_iff _ (hN.s1T_mem₄ (F := fun _ a f g _ => sep a fun ξ => app f ξ ∈ app g ξ) hF hκ hf hg hg)
      (fun z hz => ((mem_sep (by prove_def)).1 hz).1), h.emb.map_s1T₄ hN hM (F := fun _ a f g _ => sep a fun ξ => app f ξ ∈ app g ξ) hF hκ hf
        hg hg, mem_sep (by prove_def), and_iff_right (h.crit_mem hN)]
  have key : ∀ y f, N f → app (j f) κ = y → app (j' f) κ = y := by
    refine mem_induction (P := fun y => ∀ f, N f → app (j f) κ = y → app (j' f) κ = y) (by prove_def)
      fun y ih f hf hy => ?_
    subst hy
    have h1 : M (app (j f) κ) := hM.app (h.emb.mem f hf) (hM.ord _ h.crit.1)
    have h1' : M' (app (j' f) κ) := hM'.app (h'.emb.mem f hf) (hM'.ord _ h.crit.1)
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨g, hg, -, rfl⟩ := h'.exists_rep z (hM'.trans _ _ h1' hz)
      have h2 := (los h g f hg hf).2 ((los h' g f hg hf).1 hz)
      rwa [ih _ h2 g hg rfl]
    · obtain ⟨g, hg, -, rfl⟩ := h.exists_rep z (hM.trans _ _ h1 hz)
      rw [← ih _ hz g hg rfl]
      exact (los h' g f hg hf).2 ((los h g f hg hf).1 hz)
  refine ⟨fun x hx => ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have hG : S1T fun A (c : Fin 4 → A) => lam (c 0) fun _ => c 1 := by prove_s1
    have h1 : N (lam κ fun _ => x) := hN.s1T_mem₄ (F := fun _ a b _ _ => lam a fun _ => b) hG hκ hx hx hx
    have h2 := key _ _ h1 rfl
    rw [h.emb.map_s1T₄ hN hM (F := fun _ a b _ _ => lam a fun _ => b) hG hκ hx hx hx,
      h'.emb.map_s1T₄ hN hM' (F := fun _ a b _ _ => lam a fun _ => b) hG hκ hx hx hx,
      app_lam (h.crit_mem hN) (by prove_def), app_lam (h'.crit_mem hN) (by prove_def)] at h2
    exact h2.symm
  · obtain ⟨f, hf, -, rfl⟩ := h.exists_rep y hy
    rw [← key _ f hf rfl]
    exact hM'.app (h'.emb.mem f hf) (hM'.ord _ h.crit.1)
  · obtain ⟨f, hf, -, rfl⟩ := h'.exists_rep y hy
    rw [key _ f hf rfl]
    exact hM.app (h.emb.mem f hf) (hM.ord _ h.crit.1)

/-- Two increasing finite sequences of ordinals with the same range are equal. -/
theorem eq_of_ran_eq {V : Type u} [L.Structure V] [IsZFC V] {κ m n s t : V} (hκ : IsOrd κ)
    (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) (hs : s ∈ incS κ m) (ht : t ∈ incS κ n)
    (h : ran s = ran t) : s = t := by
  obtain ⟨hs1, hs2, hs3⟩ := mem_incS.1 hs
  obtain ⟨ht1, ht2, ht3⟩ := mem_incS.1 ht
  have hfs : IsFunc s m κ := by
    obtain ⟨k, -, hk⟩ := mem_FinSeq.1 hs1
    exact (hk.dom_eq.symm.trans hs2) ▸ hk
  have hft : IsFunc t n κ := by
    obtain ⟨k, -, hk⟩ := mem_FinSeq.1 ht1
    exact (hk.dom_eq.symm.trans ht2) ▸ hk
  have hmO := isOrd_of_mem_omega hm
  have hnO := isOrd_of_mem_omega hn
  -- one direction, for the common strong induction
  have step : ∀ {s t m n : V}, IsOrd m → IsOrd n → IsFunc s m κ → IsFunc t n κ →
      (∀ i, i ∈ m → ∀ l, l ∈ i → app s l ∈ app s i) → ran s = ran t → ∀ k, k ∈ m →
        (∀ l, l ∈ k → l ∈ n ∧ app s l = app t l) → ∃ l, l ∈ n ∧ app s k = app t l ∧ k ⊆ l := by
    intro s t m n hmO hnO hfs hft hs3 h k hk ih
    have h1 : app s k ∈ ran t := h ▸ mem_ran.2 ⟨k, hfs.isFn.opair_app_mem hk⟩
    obtain ⟨l, hl⟩ := mem_ran.1 h1
    obtain ⟨l', hl', h2⟩ := hft.isFn.mem_iff.1 hl
    obtain ⟨rfl, h3⟩ := opair_inj.1 h2
    refine ⟨l, hl', h3, ((hnO.mem hl').mem_or_subset (hmO.mem hk)).resolve_left fun h4 => ?_⟩
    have h5 := hs3 k hk l h4
    rw [(ih l h4).2, ← h3] at h5
    exact mem_irrefl _ h5
  have key : ∀ k, (k ∈ m → k ∈ n ∧ app s k = app t k) ∧ (k ∈ n → k ∈ m ∧ app s k = app t k) := by
    refine mem_induction (P := fun k => (k ∈ m → k ∈ n ∧ app s k = app t k) ∧
      (k ∈ n → k ∈ m ∧ app s k = app t k)) (by prove_def) fun k ih => ?_
    have h1 : k ∈ m → k ∈ n := fun hk => by
      obtain ⟨l, hl, -, h2⟩ := step hmO hnO hfs hft hs3 h k hk fun l hl => (ih l hl).1 (hmO.trans hl hk)
      exact (hmO.mem hk).mem_of_subset_of_mem hnO h2 hl
    have h2 : k ∈ n → k ∈ m := fun hk => by
      obtain ⟨l, hl, -, h2⟩ := step hnO hmO hft hfs ht3 h.symm k hk fun l hl => by
        obtain ⟨h3, h4⟩ := (ih l hl).2 (hnO.trans hl hk)
        exact ⟨h3, h4.symm⟩
      exact (hnO.mem hk).mem_of_subset_of_mem hmO h2 hl
    have h3 : k ∈ m → app s k = app t k := fun hk => by
      obtain ⟨l, hl, h4, h5⟩ := step hmO hnO hfs hft hs3 h k hk fun l hl => (ih l hl).1 (hmO.trans hl hk)
      obtain ⟨l', hl', h6, h7⟩ := step hnO hmO hft hfs ht3 h.symm k (h1 hk) fun l hl => by
        obtain ⟨h3, h4⟩ := (ih l hl).2 (hnO.trans hl (h1 hk))
        exact ⟨h3, h4.symm⟩
      rcases (((hmO.mem hk).subset_iff (hnO.mem hl)).1 h5).symm with rfl | h8
      · exact h4
      · have h9 := ht3 l hl k h8
        rw [← h4, h6] at h9
        rcases ((hmO.mem hk).subset_iff (hmO.mem hl')).1 h7 |>.symm with rfl | h10
        · exact (mem_irrefl _ h9).elim
        · have h11 := hs3 l' hl' k h10
          exact (mem_irrefl _ ((hκ.mem (hfs.app_mem hl')).trans h9 h11)).elim
    exact ⟨fun hk => ⟨h1 hk, h3 hk⟩, fun hk => ⟨h2 hk, h3 (h2 hk)⟩⟩
  have hmn : m = n := SetModel.ext fun k => ⟨fun hk => ((key k).1 hk).1, fun hk => ((key k).2 hk).1⟩
  subst hmn
  exact hfs.isFn.ext hft.isFn fun k hk => ((key k).1 hk).2

namespace IsIteration

variable {V : Type u} [L.Structure V] [IsZFC V] {U κ δ x y : V} {M : V → V → Prop} {i : V → V → V → V}
  (h : IsIteration (fun _ => True) U κ M i)

include h

/-- The first iterate is the ultrapower `Ult₀(V, U)`, and `i 0 1` is the ultrapower embedding `j_U`. -/
theorem eq_ult (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsNormalUF U κ) :
    i ∅ (succ ∅) = jUlt U κ ∧ M (succ ∅) = Ult U κ := by
  obtain ⟨h1, h2⟩ := (h.ult_zero isInnerModel_true).unique (isMeasUlt_ult hκ hω hU) isInnerModel_true
  exact ⟨funext fun x => h1 x trivial, funext fun y => propext (h2 y)⟩

theorem lenBase_eq : lenBase (i ∅ omega) (i ∅ omega κ) = κ := by
  have hT := isInnerModel_true (V := V)
  have hE := h.emb_zero omega_mem_succ
  have hM := h.isInnerModel hT omega_mem_succ
  have hj := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => hE.lc_dt hf
  obtain ⟨h1, h2, h3⟩ := lc_lenBase hE hT hM (h.isOrd_crit hT omega_mem_succ)
  refine Subset.antisymm (lst_subset h.isOrd (Subset.refl _) (by prove_def)) ?_
  exact (h1.mem_or_subset h.isOrd).elim (fun h4 => (mem_irrefl _ (h2 _ ((hE.mem_iff hT hM trivial
    trivial).2 h4))).elim) id

/-- `M_ω` is the ultrapower of `V` by the extender of length `j(κ)` derived from `j : V → M_ω`. An element
`j(f)(⟨κ_0, …, κ_{m-1}⟩)` is `j(F)({κ_0, …, κ_{m-1}})`, where `F(a)` is the value of `f` at the increasing
enumeration of `a`. -/
theorem isUltExt : IsUltExt (fun _ => True) (derExt (fun _ => True) (i ∅ omega) (i ∅ omega κ))
    (i ∅ omega κ) (i ∅ omega) (M omega) := by
  have hT := isInnerModel_true (V := V)
  have hω := omega_mem_succ (V := V)
  have hE := h.emb_zero hω
  have hM := h.isInnerModel hT hω
  refine ⟨hE, h.dp (.const _) (.var 0), h.trans _ hω, h.isOrd_crit hT hω, ⟨κ, h.isOrd, Subset.refl _⟩, rfl,
    fun y hy => ?_⟩
  obtain ⟨m, f, hm, -, -, hf, rfl⟩ := h.exists_rep hT hω hy
  -- the value of `f` at the increasing enumeration
  set F := lam (fins κ) fun a => sUnion (repl (sep (FinSeq κ) fun t => t ∈ incS κ (dom t) ∧ ran t = a) (app f))
    with hF
  have hFf : IsFn F (fins κ) := isFn_lam _ (by prove_def)
  have key : ∀ t, t ∈ FinSeq κ → t ∈ incS κ (dom t) → app F (ran t) = app f t := fun t ht hi => by
    have h1 : ran t ∈ fins κ := ran_mem_fins_of_mem_FinSeq ht
    have h2 : repl (sep (FinSeq κ) fun t' => t' ∈ incS κ (dom t') ∧ ran t' = ran t) (app f) =
        upair (app f t) (app f t) := SetModel.ext fun w => by
      rw [mem_repl (by prove_def), mem_upair]
      constructor
      · rintro ⟨t', ht', rfl⟩
        obtain ⟨h3, h4, h5⟩ := (mem_sep (by prove_def)).1 ht'
        obtain ⟨k, hk, h6⟩ := mem_FinSeq.1 h3
        obtain ⟨k', hk', h7⟩ := mem_FinSeq.1 ht
        rw [eq_of_ran_eq h.isOrd (h6.dom_eq ▸ hk) (h7.dom_eq ▸ hk') h4 hi h5]
        exact .inl rfl
      · exact fun h3 => ⟨t, (mem_sep (by prove_def)).2 ⟨ht, hi, rfl⟩, h3.elim id id⟩
    rw [hF, app_lam h1 (by prove_def), h2, lc_sUnion_singleton]
  have key' := (hE.d1_iff hT hM (P := fun A (c : Fin 3 → A) => ∀ t, t ∈ FinSeq (c 0) →
    t ∈ incS (c 0) (dom t) → app (c 1) (ran t) = app (c 2) t) (by prove_s1) ![κ, F, f] fun _ => trivial).2 key
  have ht := h.rst_mem_FinSeq hT hω hm (mem_succ_of_mem_omega hm)
  have h1 := h.rst_mem_incS hT hω hm (mem_succ_of_mem_omega hm) ((h.ult_zero hT).self_mem hT)
  refine ⟨F, ran (rst (critS i κ) m), trivial, ?_, ran_mem_fins_of_mem_FinSeq ht, ?_⟩
  · rwa [h.lenBase_eq]
  · refine (key' _ ht ?_).symm
    rwa [(h.rst_mem hT hm).2.2.1]

/-- If `κ < δ` and `δ` is strongly inaccessible, then `j(κ) < δ`. -/
theorem map_κ_mem (hδ : IsInacc δ) (hκδ : κ ∈ δ) : i ∅ omega κ ∈ δ := by
  have hT := isInnerModel_true (V := V)
  have hω := omega_mem_succ (V := V)
  have hωκ := h.omega_mem hT
  have hdV := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h.dt_itV hf
  have h1 : IsReg (cardSucc κ) := (isReg_cardSucc (h.isOrd.1 _ hωκ)).1
  have hβ : IsLim (cardSucc κ) := h1.1
  have hβδ : cardSucc κ ∈ δ :=
    IsStrongLimit.cardSucc_mem ⟨hδ.1.isCard, hδ.1.1.1.1 _ hδ.2.1, hδ.2.2⟩ hκδ (h.isOrd.1 _ hωκ)
  have hκβ : κ ∈ cardSucc κ := mem_cardSucc_self h.isOrd (h.isOrd.1 _ hωκ)
  -- the index of `j(κ)`
  set q := opair ∅ (lam (FinSeq κ) fun _ => κ) with hq
  have hqi : IsIdx κ q := isIdx_opair.2 ⟨empty_mem_omega, isFn_lam _ (by prove_def)⟩
  have hκV := ord_mem_Vs hβ hκβ
  have hqβ : q ∈ Vs (cardSucc κ) := by
    refine opair_mem_Vs hβ (ord_mem_Vs hβ (hβ.1.trans (h.isOrd.trans empty_mem_omega hωκ) hκβ)) ?_
    refine isFunc_mem_Vs_of_isLim hβ (Y := upair κ κ) ((isFn_lam _ (by prove_def)).isFunc fun s hs => ?_)
      (FinSeq_mem_Vs hβ (hβ.1.trans hωκ hκβ) hκV) (upair_mem_Vs hβ hκV hκV)
    rw [app_lam hs (by prove_def)]
    simp
  have hjO := h.isOrd_crit hT hω
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun z p => p ∈ Vs (cardSucc κ) ∧ z = itV i κ p) (i ∅ omega κ)
    fun z hz => by
      rw [← h.itV_const κ] at hz
      obtain ⟨p, -, -, h3, h4⟩ := h.exists_idx_mem hT hβ hκβ hqi trivial hqβ hz
      exact ⟨p, h3, h4⟩
  have h3 : SizeLt (i ∅ omega κ) δ := SizeLt.mono (leC_of (F := app g) (fun z hz => (hg z hz).1)
    fun y z hy hz hyz => by rw [(hg y hy).2, (hg z hz).2, hyz]) (hδ.sizeLt_Vs hβδ)
  exact (hjO.mem_or_subset hδ.1.1.1).resolve_right fun h4 =>
    hδ.1.isCard.sizeLt_iff.1 h3 (leC_of_subset h4)

/-- If `κ < δ` and `δ` is strongly inaccessible, then the extender derived from `j` belongs to `V_δ`. -/
theorem derExt_mem_Vs (hδ : IsInacc δ) (hκδ : κ ∈ δ) :
    derExt (fun _ => True) (i ∅ omega) (i ∅ omega κ) ∈ Vs δ := by
  have hl := hδ.1.1
  have h1 := ord_mem_Vs hl (h.map_κ_mem hδ hκδ)
  have h2 := fins_mem_Vs_of_isLim hl (ord_mem_Vs hl hκδ)
  have hT := isInnerModel_true (V := V)
  have hE := h.emb_zero (omega_mem_succ (V := V))
  refine isFunc_mem_Vs_of_isLim hl (Y := power (power (fins κ))) ((isFn_lam _
    (lc_dt_derExt_body hE hT _)).isFunc fun s hs => ?_) (fins_mem_Vs_of_isLim hl h1)
      (power_mem_Vs hl (power_mem_Vs hl h2))
  change app (derExt (fun _ => True) (i ∅ omega) (i ∅ omega κ)) s ∈ _
  refine mem_power.2 fun Z hZ => mem_power.2 ?_
  have h3 := ((lc_app_derExt hE hT hs).1 hZ).1
  rwa [h.lenBase_eq] at h3

/-- If `δ` is supercompact and `κ < δ`, then the `ω`-th iterate `M_ω` is a weak extender model for the
supercompactness of `δ`. -/
theorem isWeakExtenderModel (hδ : IsSupercompact δ) (hκδ : κ ∈ δ) : IsWeakExtenderModel (M omega) δ :=
  lemma6_55_2 hδ (h.derExt_mem_Vs hδ.isInacc hκδ) h.isUltExt

end IsIteration

end Woodin2019
