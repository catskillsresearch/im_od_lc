module

public import Woodin2019.Section6.PrikryGeneric

/-!
# The Prikry extension of the `ω`-th iterate

Let `M_n`, for `n ≤ ω`, be the iterates of `(V, U)`, and let `M_ω[c]` be the generic extension of `M_ω` by the
critical sequence `c = ⟨κ_n : n < ω⟩`.

* `IsIteration.priCls`: the class `M_ω[c]`; it is the least inner model that contains `M_ω` and `c`
  (`IsIteration.priCls_least`).
* `IsIteration.isClosedSeq`: `M_ω[c]` is closed under sequences of length `κ`.
* `IsIteration.imCls_priCls`: `j_U(M_ω[c]) = M_ω[c]`. So `j_U` is an elementary embedding of `M_ω[c]` in
  itself (`IsIteration.isClassEmb_priCls`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.evStep (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => evStep (f A c) (g A c) (h A c) := by
  classical
  unfold SetModel.evStep
  exact UT.ite (by prove_up) (by prove_up) (UT.ite (by prove_up) (by prove_up) (by prove_up))

@[defnu] protected theorem UT.ev (hf : UT f) (hg : UT g) : UT fun A c => ev (f A c) (g A c) := by
  unfold SetModel.ev; prove_up

end Uniform

/-- An inner model that contains `g` and a function `τ` contains the function `α ↦ ev g (τ α)`. -/
theorem lam_ev_mem {V : Type u} [L.Structure V] [IsZFC V] {W : V → Prop} (hW : IsInnerModel W) {g f τ x : V}
    (hg : W g) (hτ : W τ) (hx : W x) (hf : IsFn f x) (h : ∀ α, α ∈ x → app f α = ev g (app τ α)) : W f := by
  have := hW.zfc
  obtain ⟨g', rfl⟩ : ∃ g' : classSub W, (g' : V) = g := ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨τ', rfl⟩ : ∃ τ' : classSub W, (τ' : V) = τ := ⟨⟨τ, hτ⟩, rfl⟩
  obtain ⟨x', rfl⟩ : ∃ x' : classSub W, (x' : V) = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : classSub W, f' = lam x' fun α => ev g' (app τ' α) := ⟨_, rfl⟩
  have h1 : IsFn f' x' := hf' ▸ isFn_lam _ (by prove_def)
  have h2 : IsFn (f' : V) x' := hW.emb.isFn_iff.2 h1
  have h3 : f = (f' : V) := hf.ext h2 fun α hα => by
    obtain ⟨α', rfl⟩ : ∃ α' : classSub W, (α' : V) = α := ⟨⟨α, hW.trans _ _ x'.2 hα⟩, rfl⟩
    have h4 : app f' α' = ev g' (app τ' α') := by
      rw [hf']
      exact app_lam (coe_mem_coe.1 hα) (by prove_def)
    have h5 := congrArg hW.emb h4
    rw [hW.emb.map_app, hW.emb.map_ev, hW.emb.map_app] at h5
    rw [h α' hα]
    exact h5.symm
  rw [h3]
  exact f'.2

/-- An inner model contains the value of each of its names. -/
theorem _root_.Woodin2019.IsInnerModel.ev_mem {V : Type u} [L.Structure V] [IsZFC V] {W : V → Prop}
    (hW : IsInnerModel W) {g τ : V} (hg : W g) (hτ : W τ) : W (ev g τ) := by
  have := hW.zfc
  have h1 := hW.emb.map_ev (⟨g, hg⟩ : classSub W) ⟨τ, hτ⟩
  exact h1 ▸ (ev (⟨g, hg⟩ : classSub W) ⟨τ, hτ⟩).2

namespace IsIteration

variable {V : Type u} [L.Structure V] [IsZFC V] {U κ δ x y : V} {M : V → V → Prop} {i : V → V → V → V}
  {W : V → Prop}

/-- The generic extension `M_ω[⟨κ_n : n < ω⟩]` of the last iterate by the critical sequence. -/
def priCls (_h : IsIteration (fun _ => True) U κ M i) : V → Prop :=
  extCls (M omega) (priG (i ∅ omega U) (i ∅ omega κ) (critS i κ))

variable (h : IsIteration (fun _ => True) U κ M i)

theorem isInnerModel_priCls : IsInnerModel h.priCls :=
  have := (h.isInnerModel isInnerModel_true omega_mem_succ).zfc
  h.genData.isInnerModel

theorem priCls_of_mem (hx : M omega x) : h.priCls x :=
  have := (h.isInnerModel isInnerModel_true omega_mem_succ).zfc
  h.genData.extCls_of_mem hx

include h in
theorem isFn_critS : IsFn (critS i κ) omega := isFn_lam _ (h.dt (.const _) (.var 0) (.const _))

/-- The critical sequence belongs to `M_ω[⟨κ_n : n < ω⟩]`: it is the union of the first coordinates of the
conditions in the generic filter. -/
theorem priCls_critS : h.priCls (critS i κ) := by
  have hT := isInnerModel_true (V := V)
  have hω := omega_mem_succ (V := V)
  have := (h.isInnerModel hT hω).zfc
  have hW := h.isInnerModel_priCls
  have hG : h.priCls (priG (i ∅ omega U) (i ∅ omega κ) (critS i κ)) := h.genData.extCls_filter
  have hMω := h.isInnerModel hT hω
  -- a condition whose sequence has length greater than `n`
  have key : ∀ n, n ∈ (omega : V) → ∃ p, p ∈ priG (i ∅ omega U) (i ∅ omega κ) (critS i κ) ∧
      n ∈ dom (pfst p) := fun n hn => by
    have hm := succ_mem_omega hn
    have hm' := mem_succ_of_mem_omega hm
    have hMm := h.isInnerModel hT hm'
    have hEm := h.emb _ hω _ hm'
    obtain ⟨-, h1, h2, h3⟩ := h.rst_mem hT hm
    set t := rst (critS i κ) (succ n) with ht
    have hκm := hMm.ord _ (h.isOrd_crit hT hm')
    have hFM : M (succ n) (FinSeq (i ∅ (succ n) κ)) := hMm.s1T_mem₄ (F := fun _ a _ _ _ => FinSeq a)
      (by prove_s1) hκm hκm hκm hκm
    have htM := hMm.trans _ _ hFM h1
    have hUm := (h.emb_zero hm').mem U trivial
    have hF : S1T fun A (c : Fin 4 → A) => sep (c 0) fun ξ => ∀ k, k ∈ dom (c 1) → app (c 1) k ∈ ξ := by
      prove_s1
    have hBM : M (succ n) (sep (i ∅ (succ n) κ) fun ξ => ∀ k, k ∈ dom t → app t k ∈ ξ) := hMm.s1T_mem₄
      (F := fun _ a s _ _ => sep a fun ξ => ∀ k, k ∈ dom s → app s k ∈ ξ) hF hκm htM htM htM
    have hu := h.ult _ hm
    -- the set of the ordinals above `κ_n` belongs to the measure
    have h4 : sep (i ∅ (succ n) κ) (fun ξ => ∀ k, k ∈ dom t → app t k ∈ ξ) ∈ i ∅ (succ n) U := by
      refine (hu.mem_iff _ hBM fun z hz => ((mem_sep (by prove_def)).1 hz).1).2 ?_
      rw [hu.emb.map_s1T₄ hMm (hu.isInnerModel hMm) (F := fun _ a s _ _ => sep a fun ξ =>
        ∀ k, k ∈ dom s → app s k ∈ ξ) hF hκm htM htM htM, hu.map_FinSeq hMm h1, mem_sep (by prove_def)]
      exact ⟨hu.crit_mem hMm, fun k hk => by
        rw [h2] at hk
        rw [h3 k hk]
        exact h.crit_lt hT hm' hk⟩
    have h5 := (hEm.mem_iff hMm (h.isInnerModel hT hω) hBM hUm).2 h4
    rw [h.comp _ hω _ hm' ∅ (empty_mem_succ hm') U ((h.zero U).2 trivial),
      hEm.map_s1T₄ hMm (h.isInnerModel hT hω) (F := fun _ a s _ _ => sep a fun ξ =>
        ∀ k, k ∈ dom s → app s k ∈ ξ) hF hκm htM htM htM, h.map_FinSeq hT hω hm' hm h1,
      h.comp _ hω _ hm' ∅ (empty_mem_succ hm') κ ((h.zero κ).2 trivial)] at h5
    have h6 := h.rst_mem_incS hT hω hm hm' ((h.ult_zero hT).self_mem hT)
    refine ⟨opair t _, opair_mem_priG.2 ⟨opair_mem_priP.2 ⟨by rwa [h2], h5, fun ξ hξ =>
      ((mem_sep (by prove_def)).1 hξ).2⟩, rst_subset, fun l hl hl' => ?_⟩, ?_⟩
    · rw [h2] at hl'
      rw [h.app_critS hl]
      refine (mem_sep (by prove_def)).2 ⟨h.crit_lt hT hω hl, fun k hk => ?_⟩
      rw [h2] at hk
      rw [h3 k hk]
      refine h.crit_lt hT (mem_succ_of_mem_omega hl) ?_
      have hlO := isOrd_of_mem_omega hl
      exact ((hlO.mem_or_subset (isOrd_of_mem_omega hm)).resolve_left hl') _ hk
    · rw [pfst_opair, h2]
      exact mem_succ.2 (.inr rfl)
  have h1 : critS i κ = sUnion (repl (priG (i ∅ omega U) (i ∅ omega κ) (critS i κ)) pfst) := by
    refine SetModel.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := h.isFn_critS.mem_iff.1 hw
      obtain ⟨p, hp, hnp⟩ := key n hn
      obtain ⟨s, A, rfl⟩ := exists_of_mem_priP ((mem_sep (by prove_def)).1 hp).1
      obtain ⟨h2, h3, -⟩ := opair_mem_priG.1 hp
      rw [pfst_opair] at hnp
      have h4 := isFn_of_mem_incS (opair_mem_priP.1 h2).1
      refine mem_sUnion.2 ⟨s, (mem_repl (by prove_def)).2 ⟨_, hp, (pfst_opair _ _).symm⟩, ?_⟩
      rw [app_eq_of_subset h4 h.isFn_critS h3 hnp]
      exact h4.opair_app_mem hnp
    · obtain ⟨s, hs, hw⟩ := mem_sUnion.1 hw
      obtain ⟨p, hp, rfl⟩ := (mem_repl (by prove_def)).1 hs
      exact ((mem_sep (by prove_def)).1 hp).2.1 _ hw
  rw [h1]
  exact hW.s1T_mem₄ (F := fun _ a _ _ _ => sUnion (repl a pfst)) (by prove_s1) hG hG hG hG

/-- Every inner model that contains `M_ω` and the critical sequence contains `M_ω[⟨κ_n : n < ω⟩]`. -/
theorem priCls_least (hW : IsInnerModel W) (hMW : ∀ x, M omega x → W x) (hc : W (critS i κ))
    (hx : h.priCls x) : W x := by
  have hT := isInnerModel_true (V := V)
  have hω := omega_mem_succ (V := V)
  have := (h.isInnerModel hT hω).zfc
  have hUM := hMW _ ((h.emb_zero hω).mem U trivial)
  have hκM := hMW _ ((h.emb_zero hω).mem κ trivial)
  exact GenData.extCls_least hW hMW (hW.s1T_mem₄ (F := fun _ u k c _ => priG u k c) (by prove_s1)
    hUM hκM hc hc) hx

include h in
/-- A sequence of length `κ` of elements of `M_ω` belongs to every inner model that contains `M_ω` and the
critical sequence. Let `p_α = (m_α, f_α)` be an index of the term with number `α`. The function
`j(⟨p_α : α < κ⟩)` belongs to `M_ω`, and its value at `α < κ` is `j(p_α) = (m_α, j(f_α))`. The term is
`j(f_α)(⟨κ_0, …, κ_{m_α - 1}⟩)`. -/
theorem seq_mem (hW : IsInnerModel W) (hMW : ∀ x, M omega x → W x) (hc : W (critS i κ)) {f : V}
    (hf : IsFn f κ) (hfM : ∀ α, α ∈ κ → M omega (app f α)) : W f := by
  have hT := isInnerModel_true (V := V)
  have hω := omega_mem_succ (V := V)
  have hE := h.emb_zero hω
  have hM := h.isInnerModel hT hω
  have hdV := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h.dt_itV hf
  obtain ⟨P, hP, hP'⟩ := exists_fn (R := fun α p => IsIdx κ p ∧ app f α = itV i κ p) κ fun α hα => by
    obtain ⟨p, -, h1, h2⟩ := h.exists_idx hT (hfM α hα)
    exact ⟨p, h1, h2⟩
  have hfix : ∀ {α}, α ∈ κ → i ∅ omega α = α := fun hα =>
    h.map_eq hT hω (empty_mem_succ hω) empty_mem_omega (by rwa [h.map_zero (h.κ_mem hT)])
  have h1 : f = lam κ fun α => app (psnd (app (i ∅ omega P) α))
      (rst (critS i κ) (pfst (app (i ∅ omega P) α))) := by
    refine hf.ext (isFn_lam _ (by prove_def)) fun α hα => ?_
    obtain ⟨h2, h3⟩ := hP' α hα
    obtain ⟨m, g, hm, -, h4⟩ := h2.exists
    have h5 : app (i ∅ omega P) α = opair m (i ∅ omega g) := by
      have h6 := hE.map_app hT hM (f := P) (x := α) trivial trivial
      rw [hfix hα, h4, hE.map_s1T₄ hT hM (F := fun _ a b _ _ => opair a b) (by prove_s1) (a := m) (b := g)
        (c := g) (d := g) trivial trivial trivial trivial,
        hfix (h.isOrd.trans hm (h.omega_mem hT))] at h6
      exact h6.symm
    rw [app_lam hα (by prove_def), h3, h4, h5, itV, pfst_opair, psnd_opair, pfst_opair, psnd_opair]
  rw [h1]
  exact hW.s1T_mem₄ (F := fun _ k P c _ => lam k fun α => app (psnd (app P α)) (rst c (pfst (app P α))))
    (by prove_s1) (hW.ord _ h.isOrd) (hMW _ (hE.mem P trivial)) hc hc

/-- **Remark 6.56, (2)** (`rem:6.56(2)`). The model `M_ω[⟨κ_n : n < ω⟩]` is closed under sequences of length
`κ`. The notes state this without proof. A sequence of values of names is computed from a sequence of names
in `M_ω`, and `IsIteration.seq_mem` applies to it. -/
theorem isClosedSeq : IsClosedSeq h.priCls κ := fun f hf hfW => by
  have hW := h.isInnerModel_priCls
  have := (h.isInnerModel isInnerModel_true (omega_mem_succ (V := V))).zfc
  have hd := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h.dp (.const (omega : V)) hf
  obtain ⟨τ, hτ, hτ'⟩ := exists_fn (R := fun α τ => M omega τ ∧
    app f α = ev (priG (i ∅ omega U) (i ∅ omega κ) (critS i κ)) τ) κ hfW
  have h1 := h.seq_mem hW (fun _ => h.priCls_of_mem) h.priCls_critS hτ fun α hα => (hτ' α hα).1
  exact lam_ev_mem hW h.genData.extCls_filter h1 (hW.ord _ h.isOrd) hf fun α hα => (hτ' α hα).2

include h in
/-- `j_U(⟨κ_n : n < ω⟩) = ⟨κ_{n+1} : n < ω⟩`. -/
theorem map_critS : i ∅ (succ ∅) (critS i κ) = lam omega fun n => app (critS i κ) (succ n) := by
  have hT := isInnerModel_true (V := V)
  have h1 : succ (∅ : V) ∈ succ (omega : V) := mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have hE := h.emb_zero h1
  have hM := h.isInnerModel hT h1
  have hfix : ∀ {n}, n ∈ (omega : V) → i ∅ (succ ∅) n = n := fun hn =>
    h.map_eq hT h1 (empty_mem_succ h1) empty_mem_omega (by
      rw [h.map_zero (h.κ_mem hT)]; exact h.isOrd.trans hn (h.omega_mem hT))
  have h2 : IsFn (i ∅ (succ ∅) (critS i κ)) (i ∅ (succ ∅) omega) := (hE.d1_iff hT hM
    (P := fun A (c : Fin 2 → A) => IsFn (c 0) (c 1)) (by prove_s1) ![critS i κ, omega] fun _ => trivial).2
      h.isFn_critS
  have h0 : i ∅ (succ ∅) omega = omega := h.map_eq hT h1 (empty_mem_succ h1) empty_mem_omega (by
    rw [h.map_zero (h.κ_mem hT)]; exact h.omega_mem hT)
  rw [h0] at h2
  refine h2.ext (isFn_lam _ (by prove_def)) fun n hn => ?_
  have h3 := hE.map_app hT hM (f := critS i κ) (x := n) trivial trivial
  rw [hfix hn, h.app_critS hn, h.map_crit hn] at h3
  rw [← h3, app_lam hn (by prove_def), h.app_critS (succ_mem_omega hn)]

/-- `j_U(M_ω[⟨κ_n : n < ω⟩]) = M_ω[⟨κ_n : n < ω⟩]`. -/
theorem imCls_priCls : imCls (i ∅ (succ ∅)) h.priCls y ↔ h.priCls y := by
  have hT := isInnerModel_true (V := V)
  have h1 : succ (∅ : V) ∈ succ (omega : V) := mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have hE := h.emb_zero h1
  have hM := h.isInnerModel hT h1
  have hi := hE.isEmbedding hM
  have := hM.zfc
  have hW := h.isInnerModel_priCls
  have hWd := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => hW.dp hf
  have hMd := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h.dp (.const (omega : V)) hf
  have hcW := h.priCls_critS
  have hjc : h.priCls (i ∅ (succ ∅) (critS i κ)) := by
    rw [h.map_critS]
    exact hW.s1T_mem₄ (F := fun _ w c _ _ => lam w fun n => app c (succ n)) (by prove_s1) hW.omega hcW hcW hcW
  constructor
  · rintro ⟨α, hα, hy⟩
    set G := priG (i ∅ omega U) (i ∅ omega κ) (critS i κ) with hG
    -- a bound for the names of the elements of `V_α ∩ M_ω[c]`
    obtain ⟨t, ht, ht'⟩ := exists_fn (R := fun z τ => M omega τ ∧ z = ev G τ) (sep (Vs α) h.priCls)
      fun z hz => ((mem_sep (by prove_def)).1 hz).2
    have h2 : ∀ z, z ∈ sep (Vs α) h.priCls → ∃ τ, τ ∈ sep (Vs (rk (ran t))) (M omega) ∧ z = ev G τ :=
      fun z hz => ⟨app t z, (mem_sep (by prove_def)).2 ⟨subset_Vs_rk _ _ (mem_ran.2 ⟨z, ht.opair_app_mem hz⟩),
        (ht' z hz).1⟩, (ht' z hz).2⟩
    have h3 := (hi.up_iff (P := fun _ c => ∀ z, z ∈ c 0 → ∃ τ, τ ∈ c 1 ∧ z = ev (c 2) τ) (by prove_up)
      ![sep (Vs α) h.priCls, sep (Vs (rk (ran t))) (M omega), G]).2 h2
    have hyM : M (succ ∅) y := hM.trans _ _ (hi.mem _) hy
    obtain ⟨τ, hτ, h4⟩ := h3 ⟨y, hyM⟩ (coe_mem_coe.1 hy)
    have h5 := congrArg hM.emb h4
    rw [hM.emb.map_ev] at h5
    have h6 : y = ev (i ∅ (succ ∅) G) τ := h5
    rw [h6]
    refine hW.ev_mem ?_ (h.priCls_of_mem (h.imCls_eq.1 ⟨_, isOrd_rk _, coe_mem_coe.2 hτ⟩))
    rw [hG, hE.map_s1T₄ hT hM (F := fun _ u k c _ => priG u k c) (by prove_s1) (a := i ∅ omega U)
      (b := i ∅ omega κ) (c := critS i κ) (d := κ) trivial trivial trivial trivial, h.map_lim, h.map_lim]
    have hω := omega_mem_succ (V := V)
    have hUM := h.priCls_of_mem ((h.emb_zero hω).mem U trivial)
    have hκM := h.priCls_of_mem ((h.emb_zero hω).mem κ trivial)
    exact hW.s1T_mem₄ (F := fun _ u k c _ => priG u k c) (by prove_s1) hUM hκM hjc hjc
  · intro hy
    have hK := isInnerModel_imCls hi hW
    refine h.priCls_least hK (fun x hx => ?_) ?_ hy
    · obtain ⟨α, hα, h2⟩ := h.imCls_eq.2 hx
      refine ⟨α, hα, (hE.subset_iff hT hM trivial trivial).2 (fun z hz => ?_) _ h2⟩
      obtain ⟨h3, h4⟩ := (mem_sep (by prove_def)).1 hz
      exact (mem_sep (by prove_def)).2 ⟨h3, h.priCls_of_mem h4⟩
    · -- the critical sequence is computed from its image
      have h2 : imCls (i ∅ (succ ∅)) h.priCls (i ∅ (succ ∅) (critS i κ)) :=
        (isClassEmb_imCls hi hW).mem _ hcW
      have h3 : critS i κ = upair (opair ∅ κ) (opair ∅ κ) ∪
          repl (i ∅ (succ ∅) (critS i κ)) fun w => opair (succ (pfst w)) (psnd w) := by
        have h4 : IsFn (i ∅ (succ ∅) (critS i κ)) omega := by
          rw [h.map_critS]; exact isFn_lam _ (by prove_def)
        have h5 : ∀ n, n ∈ (omega : V) → app (i ∅ (succ ∅) (critS i κ)) n = app (critS i κ) (succ n) :=
          fun n hn => by rw [h.map_critS, app_lam hn (by prove_def)]
        have h6 : app (critS i κ) ∅ = κ := by
          rw [h.app_critS empty_mem_omega, h.map_zero (h.κ_mem hT)]
        refine SetModel.ext fun w => ?_
        rw [mem_union, mem_repl (by prove_def), mem_upair, or_self, h.isFn_critS.mem_iff]
        constructor
        · rintro ⟨n, hn, rfl⟩
          rcases omega_cases hn with rfl | ⟨m, hm, rfl⟩
          · exact .inl (by rw [h6])
          · refine .inr ⟨_, h4.opair_app_mem hm, ?_⟩
            rw [pfst_opair, psnd_opair, h5 m hm]
        · rintro (rfl | ⟨v, hv, rfl⟩)
          · exact ⟨∅, empty_mem_omega, by rw [h6]⟩
          · obtain ⟨m, hm, rfl⟩ := h4.mem_iff.1 hv
            exact ⟨succ m, succ_mem_omega hm, by rw [pfst_opair, psnd_opair, h5 m hm]⟩
      rw [h3]
      exact hK.s1T_mem₄ (F := fun _ k a _ _ => upair (opair ∅ k) (opair ∅ k) ∪
        repl a fun w => opair (succ (pfst w)) (psnd w)) (by prove_s1) (hK.ord _ h.isOrd) h2 h2 h2

include h in
/-- The ultrapower embedding `j_U` is an elementary embedding of `M_ω` in itself. -/
theorem isClassEmb_omega : IsClassEmb (i ∅ (succ ∅)) (M omega) (M omega) := by
  have hT := isInnerModel_true (V := V)
  have h1 : succ (∅ : V) ∈ succ (omega : V) := mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have h2 := isClassEmb_imCls ((h.emb_zero h1).isEmbedding (h.isInnerModel hT h1))
    (h.isInnerModel hT omega_mem_succ)
  rwa [show imCls (i ∅ (succ ∅)) (M omega) = M omega from funext fun y => propext h.imCls_eq] at h2

/-- The ultrapower embedding `j_U` is an elementary embedding of `M_ω[⟨κ_n : n < ω⟩]` in itself. -/
theorem isClassEmb_priCls : IsClassEmb (i ∅ (succ ∅)) h.priCls h.priCls := by
  have hT := isInnerModel_true (V := V)
  have h1 : succ (∅ : V) ∈ succ (omega : V) := mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have h2 := isClassEmb_imCls ((h.emb_zero h1).isEmbedding (h.isInnerModel hT h1)) h.isInnerModel_priCls
  rwa [show imCls (i ∅ (succ ∅)) h.priCls = h.priCls from funext fun y => propext h.imCls_priCls] at h2

end IsIteration

end Woodin2019
