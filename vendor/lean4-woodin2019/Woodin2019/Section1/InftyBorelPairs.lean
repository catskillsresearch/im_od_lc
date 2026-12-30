module

public import Woodin2019.Section1.InftyBorelGeneric

/-!
# Pairs of reals and codes in inner models (Section 1.6)

* `vjn x y`: the real `n ↦ pr(x(n), y(n))`, where `pr` is the pairing function of `ω`. `vj0 z` and
  `vj1 z` are the reals of the first and of the second coordinates of the values of `z`.
* `isBC_scC`, `mem_scC`: if `w` is a code in an inner model `M` and `x ∈ M` is a real, then `M` has a
  code of the section `{y | vjn x y ∈ A_w}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Pairs of reals -/

/-- The real `n ↦ pr(x(n), y(n))` that codes the pair `(x, y)`. -/
noncomputable def vjn (x y : V) : V := lam omega fun n => pr (app x n) (app y n)

/-- The first coordinates of the values of the finite or infinite sequence `z`. -/
noncomputable def vj0 (z : V) : V := lam (dom z) fun n => prl (app z n)

/-- The second coordinates of the values of the finite or infinite sequence `z`. -/
noncomputable def vj1 (z : V) : V := lam (dom z) fun n => prr (app z n)

section Def

variable {f g : (Fin n → V) → V} {f' g' : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.vjn (hf : DT f) (hg : DT g) : DT fun c => vjn (f c) (g c) := by
  unfold Woodin2019.vjn; prove_def

@[defnu] protected theorem UT.vjn (hf : UT f') (hg : UT g') :
    UT fun A c => vjn (f' A c) (g' A c) := by
  unfold Woodin2019.vjn; prove_up

@[defn] protected theorem DT.vj0 (hf : DT f) : DT fun c => vj0 (f c) := by
  unfold Woodin2019.vj0; prove_def

@[defnu] protected theorem UT.vj0 (hf : UT f') : UT fun A c => vj0 (f' A c) := by
  unfold Woodin2019.vj0; prove_up

@[defn] protected theorem DT.vj1 (hf : DT f) : DT fun c => vj1 (f c) := by
  unfold Woodin2019.vj1; prove_def

@[defnu] protected theorem UT.vj1 (hf : UT f') : UT fun A c => vj1 (f' A c) := by
  unfold Woodin2019.vj1; prove_up

end Def

section Pairs

variable {x y z s n : V}

theorem vjn_mem (hx : x ∈ Rl V) (hy : y ∈ Rl V) : vjn x y ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by
    rw [app_lam hn]; exact pr_mem ((mem_Rl.1 hx).app_mem hn) ((mem_Rl.1 hy).app_mem hn))

theorem app_vjn (hn : n ∈ (omega : V)) : app (vjn x y) n = pr (app x n) (app y n) := app_lam hn

theorem vj0_mem (hz : z ∈ Rl V) : vj0 z ∈ Rl V := by
  rw [vj0, (mem_Rl.1 hz).dom_eq]
  exact mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact prl_mem _)

theorem vj1_mem (hz : z ∈ Rl V) : vj1 z ∈ Rl V := by
  rw [vj1, (mem_Rl.1 hz).dom_eq]
  exact mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact prr_mem _)

theorem vj0_vjn (hx : x ∈ Rl V) (hy : y ∈ Rl V) : vj0 (vjn x y) = x := by
  have hx' := mem_Rl.1 hx
  have hy' := mem_Rl.1 hy
  refine (mem_Rl.1 (vj0_mem (vjn_mem hx hy))).ext hx' fun n hn => ?_
  rw [vj0, (mem_Rl.1 (vjn_mem hx hy)).dom_eq, app_lam hn, vjn, app_lam hn,
    prl_pr (hx'.app_mem hn) (hy'.app_mem hn)]

theorem vj1_vjn (hx : x ∈ Rl V) (hy : y ∈ Rl V) : vj1 (vjn x y) = y := by
  have hx' := mem_Rl.1 hx
  have hy' := mem_Rl.1 hy
  refine (mem_Rl.1 (vj1_mem (vjn_mem hx hy))).ext hy' fun n hn => ?_
  rw [vj1, (mem_Rl.1 (vjn_mem hx hy)).dom_eq, app_lam hn, vjn, app_lam hn,
    prr_pr (hx'.app_mem hn) (hy'.app_mem hn)]

theorem vj0_mem_FinSeq (hs : s ∈ FinSeq (omega : V)) : vj0 s ∈ FinSeq (omega : V) := by
  obtain ⟨l, hl, hs⟩ := mem_FinSeq.1 hs
  rw [vj0, hs.dom_eq]
  exact mem_FinSeq.2 ⟨l, hl, (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact prl_mem _⟩

theorem vj1_mem_FinSeq (hs : s ∈ FinSeq (omega : V)) : vj1 s ∈ FinSeq (omega : V) := by
  obtain ⟨l, hl, hs⟩ := mem_FinSeq.1 hs
  rw [vj1, hs.dom_eq]
  exact mem_FinSeq.2 ⟨l, hl, (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact prr_mem _⟩

/-- A finite sequence is contained in a real exactly if the values agree. -/
theorem ib_subset_iff (hs : s ∈ FinSeq (omega : V)) (hx : x ∈ Rl V) :
    s ⊆ x ↔ ∀ n, n ∈ dom s → app s n = app x n := by
  obtain ⟨l, hl, hs⟩ := mem_FinSeq.1 hs
  have hx := mem_Rl.1 hx
  rw [hs.dom_eq]
  constructor
  · intro h n hn
    exact (hx.opair_mem_iff (mem_omega_subset hl _ hn)).1 (h _ (hs.opair_app_mem hn))
  · intro h p hp
    obtain ⟨n, j, hn, -, rfl⟩ := mem_prod.1 (hs.1 p hp)
    rw [(hs.opair_mem_iff hn).1 hp, h n hn]
    exact hx.opair_app_mem (mem_omega_subset hl _ hn)

/-- The finite sequence `s` is contained in `vjn x y` exactly if its values are pairs, the first
coordinates give an initial segment of `x`, and the second coordinates one of `y`. -/
theorem subset_vjn (hs : s ∈ FinSeq (omega : V)) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    s ⊆ vjn x y ↔ (∀ n, n ∈ dom s → pr (prl (app s n)) (prr (app s n)) = app s n) ∧
      vj0 s ⊆ x ∧ vj1 s ⊆ y := by
  rw [ib_subset_iff hs (vjn_mem hx hy), ib_subset_iff (vj0_mem_FinSeq hs) hx,
    ib_subset_iff (vj1_mem_FinSeq hs) hy, vj0, vj1, (isFn_lam _).dom_eq,
    (isFn_lam _).dom_eq]
  obtain ⟨l, hl, hsl⟩ := mem_FinSeq.1 hs
  have hn' : ∀ n, n ∈ dom s → n ∈ (omega : V) := fun n hn =>
    mem_omega_subset hl _ (hsl.dom_eq ▸ hn)
  have hx' := mem_Rl.1 hx
  have hy' := mem_Rl.1 hy
  constructor
  · intro h
    have h1 : ∀ n, n ∈ dom s → app s n = pr (app x n) (app y n) := fun n hn => by
      rw [h n hn, vjn, app_lam (hn' n hn)]
    have h2 : ∀ n, n ∈ dom s → prl (app s n) = app x n ∧ prr (app s n) = app y n := fun n hn => by
      have h3 := hx'.app_mem (hn' n hn)
      have h4 := hy'.app_mem (hn' n hn)
      rw [h1 n hn, prl_pr h3 h4, prr_pr h3 h4]; exact ⟨rfl, rfl⟩
    exact ⟨fun n hn => by rw [(h2 n hn).1, (h2 n hn).2, h1 n hn],
      fun n hn => by rw [app_lam hn, (h2 n hn).1], fun n hn => by rw [app_lam hn, (h2 n hn).2]⟩
  · rintro ⟨h1, h2, h3⟩ n hn
    have h2 := h2 n hn
    have h3 := h3 n hn
    rw [app_lam hn] at h2 h3
    rw [vjn, app_lam (hn' n hn), ← h2, ← h3, h1 n hn]

end Pairs

/-! ### The product with a second factor -/

section Two

variable {x y s t w p : V}

theorem ib_mem_two {i : V} : i ∈ (num 2 : V) ↔ i = num 0 ∨ i = num 1 := by
  change i ∈ succ (succ (∅ : V)) ↔ i = ∅ ∨ i = succ ∅
  rw [mem_succ, mem_succ]
  constructor
  · rintro ((h | h) | h)
    exacts [(notMem_empty _ h).elim, .inl h, .inr h]
  · rintro (h | h)
    exacts [.inl (.inr h), .inr h]

theorem ib_sq₂ {M : V} (hx : x ∈ M) (hy : y ∈ M) : IsFunc (sq ![x, y]) (num 2) M ∧
    app (sq ![x, y]) (num 0) = x ∧ app (sq ![x, y]) (num 1) = y := by
  have h : ∀ i, (![x, y] : Fin 2 → V) i ∈ M := fun i => by fin_cases i <;> [exact hx; exact hy]
  exact ⟨isFunc_sq h, app_sq h 0, app_sq h 1⟩

/-- The points of `(ω^ω)²` are the pairs. -/
theorem mem_rlPow_two : p ∈ RlPow (num 2 : V) ↔
    ∃ x y : V, x ∈ Rl V ∧ y ∈ Rl V ∧ p = sq ![x, y] := by
  rw [RlPow, mem_funcs]
  constructor
  · intro h
    have h0 := h.app_mem (ib_mem_two.2 (.inl rfl))
    have h1 := h.app_mem (ib_mem_two.2 (.inr rfl))
    refine ⟨_, _, h0, h1, h.ext (ib_sq₂ h0 h1).1 fun i hi => ?_⟩
    rcases ib_mem_two.1 hi with rfl | rfl
    · exact (ib_sq₂ h0 h1).2.1.symm
    · exact (ib_sq₂ h0 h1).2.2.symm
  · rintro ⟨x, y, hx, hy, rfl⟩; exact (ib_sq₂ hx hy).1

theorem boxAt_two (hs : s ∈ FinSeq (omega : V)) (ht : t ∈ FinSeq (omega : V)) (hx : x ∈ Rl V)
    (hy : y ∈ Rl V) : BoxAt (num 2) (sq ![s, t]) (sq ![x, y]) ↔ s ⊆ x ∧ t ⊆ y := by
  have h1 := (ib_sq₂ hs ht).2
  have h2 := (ib_sq₂ hx hy).2
  constructor
  · intro h
    have h3 := h _ (ib_mem_two.2 (.inl rfl))
    have h4 := h _ (ib_mem_two.2 (.inr rfl))
    rw [h1.1, h2.1] at h3
    rw [h1.2, h2.2] at h4
    exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩ i hi
    rcases ib_mem_two.1 hi with rfl | rfl
    · rwa [h1.1, h2.1]
    · rwa [h1.2, h2.2]

/-- The atoms that are true at the point `(x, y)`. -/
noncomputable def atR2 (x y : V) : V :=
  sep (funcs (num 2) (FinSeq omega)) fun s => BoxAt (num 2) s (sq ![x, y])

theorem mem_bSetk_two (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    sq ![x, y] ∈ bSetk (num 2) w ↔ TrC (atR2 x y) w := by
  rw [mem_bSetk, and_iff_right (mem_rlPow_two.2 ⟨x, y, hx, hy, rfl⟩), atR2]

theorem mem_bSet_iff (hx : x ∈ Rl V) : x ∈ bSet w ↔ TrC (atR x) w := by
  rw [mem_bSet, and_iff_right hx, atR]

theorem trC_cAt_two (hs : s ∈ FinSeq (omega : V)) (ht : t ∈ FinSeq (omega : V)) (hx : x ∈ Rl V)
    (hy : y ∈ Rl V) : TrC (atR2 x y) (cAt (sq ![s, t])) ↔ s ⊆ x ∧ t ⊆ y := by
  rw [trC_cAt, atR2, mem_sep, mem_funcs, and_iff_right (ib_sq₂ hs ht).1, boxAt_two hs ht hx hy]

open Classical in
/-- The code of the set of the `(x, y) ∈ (ω^ω)²` with `s ⊆ vjn x y`. -/
noncomputable def twA (s : V) : V :=
  if ∀ n, n ∈ dom s → pr (prl (app s n)) (prr (app s n)) = app s n then
    cAt (sq ![vj0 s, vj1 s]) else cNg (cAt (sq ![∅, ∅]))

/-- The code of `{(x, y) | vjn x y ∈ A_w}`. -/
noncomputable def twC (w : V) : V := subC (lam (FinSeq omega) twA) w

/-- The code of `A_w × ω^ω`. -/
noncomputable def cyC (w : V) : V := subC (lam (FinSeq omega) fun s => cAt (sq ![s, ∅])) w

open Classical in
/-- The code of the set of the `y ∈ ω^ω` with `s ⊆ vjn x y`. -/
noncomputable def scA (x s : V) : V :=
  if ∀ n, n ∈ dom s → pr (app x n) (prr (app s n)) = app s n then cAt (vj1 s) else falC

/-- The code of the section `{y | vjn x y ∈ A_w}`. -/
noncomputable def scC (x w : V) : V := subC (lam (FinSeq omega) (scA x)) w

section Def

open Classical

variable {f g : (Fin n → V) → V}

@[defn] protected theorem DT.twA (hf : DT f) : DT fun c => twA (f c) := by
  unfold Woodin2019.twA
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

@[defn] protected theorem DT.twC (hf : DT f) : DT fun c => twC (f c) := by
  unfold Woodin2019.twC; prove_def

@[defn] protected theorem DT.cyC (hf : DT f) : DT fun c => cyC (f c) := by
  unfold Woodin2019.cyC; prove_def

@[defn] protected theorem DT.scA (hf : DT f) (hg : DT g) : DT fun c => scA (f c) (g c) := by
  unfold Woodin2019.scA
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

@[defn] protected theorem DT.scC (hf : DT f) (hg : DT g) : DT fun c => scC (f c) (g c) := by
  unfold Woodin2019.scC; prove_def

end Def

theorem isBCk_twC (hw : IsBC w) : IsBCk (num 2) (twC w) := isCodeOn_subC (fun s hs => by
  rw [app_lam hs, twA]
  split_ifs
  · exact isCodeOn_cAt.2 (mem_funcs.2 (ib_sq₂ (vj0_mem_FinSeq hs) (vj1_mem_FinSeq hs)).1)
  · exact isCodeOn_cNg.2 (isCodeOn_cAt.2 (mem_funcs.2
      (ib_sq₂ (empty_mem_FinSeq _) (empty_mem_FinSeq _)).1))) hw

theorem mem_twC (hw : IsBC w) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    sq ![x, y] ∈ bSetk (num 2) (twC w) ↔ vjn x y ∈ bSet w := by
  rw [mem_bSetk_two hx hy, mem_bSet_iff (vjn_mem hx hy), twC, trC_subC hw]
  refine iff_of_eq (congrArg (fun E => TrC E w) (SetModel.ext fun s => ?_))
  rw [mem_sep, mem_atR]
  refine and_congr_right fun hs => ?_
  rw [app_lam hs, twA, subset_vjn hs hx hy]
  split_ifs with h
  · rw [trC_cAt_two (vj0_mem_FinSeq hs) (vj1_mem_FinSeq hs) hx hy, and_iff_right h]
  · rw [trC_cNg, trC_cAt_two (empty_mem_FinSeq _) (empty_mem_FinSeq _) hx hy]
    exact iff_of_false (fun h => h ⟨fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩) fun h' => h h'.1

theorem isBCk_cyC (hw : IsBC w) : IsBCk (num 2) (cyC w) := isCodeOn_subC (fun s hs => by
  rw [app_lam hs]; exact isCodeOn_cAt.2 (mem_funcs.2 (ib_sq₂ hs (empty_mem_FinSeq _)).1)) hw

theorem mem_cyC (hw : IsBC w) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    sq ![x, y] ∈ bSetk (num 2) (cyC w) ↔ x ∈ bSet w := by
  rw [mem_bSetk_two hx hy, mem_bSet_iff hx, cyC, trC_subC hw]
  refine iff_of_eq (congrArg (fun E => TrC E w) (SetModel.ext fun s => ?_))
  rw [mem_sep, mem_atR]
  refine and_congr_right fun hs => ?_
  rw [app_lam hs, trC_cAt_two hs (empty_mem_FinSeq _) hx hy]
  exact and_iff_left fun _ h => (notMem_empty _ h).elim

theorem isBC_scC (hw : IsBC w) : IsBC (scC x w) := isCodeOn_subC (fun s hs => by
  rw [app_lam hs, scA]
  split_ifs
  · exact isCodeOn_cAt.2 (vj1_mem_FinSeq hs)
  · exact isCodeOn_cNg.2 (isCodeOn_cAt.2 (empty_mem_FinSeq _))) hw

theorem mem_scC (hw : IsBC w) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    y ∈ bSet (scC x w) ↔ vjn x y ∈ bSet w := by
  rw [mem_bSet_iff hy, mem_bSet_iff (vjn_mem hx hy), scC, trC_subC hw]
  refine iff_of_eq (congrArg (fun E => TrC E w) (SetModel.ext fun s => ?_))
  rw [mem_sep, mem_atR]
  refine and_congr_right fun hs => ?_
  have h1 : s ⊆ vjn x y ↔ (∀ n, n ∈ dom s → pr (app x n) (prr (app s n)) = app s n) ∧
      vj1 s ⊆ y := by
    obtain ⟨l, hl, hsl⟩ := mem_FinSeq.1 hs
    rw [subset_vjn hs hx hy, ib_subset_iff (vj0_mem_FinSeq hs) hx, vj0, (isFn_lam _).dom_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun n hn => by rw [← h2 n hn, app_lam hn, h1 n hn], h3⟩
    · rintro ⟨h1, h2⟩
      have h3 : ∀ n, n ∈ dom s → prl (app s n) = app x n := fun n hn => by
        rw [← h1 n hn, prl_pr ((mem_Rl.1 hx).app_mem (mem_omega_subset hl _ (hsl.dom_eq ▸ hn)))
          (prr_mem _)]
      exact ⟨fun n hn => by rw [h3 n hn, h1 n hn], fun n hn => by rw [app_lam hn, h3 n hn], h2⟩
  rw [app_lam hs, scA, h1]
  split_ifs with h
  · rw [trC_cAt, mem_atR, and_iff_right h, and_iff_right (vj1_mem_FinSeq hs)]
  · exact iff_of_false not_trC_falC fun h' => h h'.1

end Two

/-! ### Absoluteness -/

section Absolute

open Classical

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem map_vj0 (s : W) : e (vj0 s) = vj0 (e s) := by
  rw [vj0, e.map_lam (F' := fun n => prl (app (e s) n)) fun n _ => by rw [e.map_prl, e.map_app],
    e.map_dom]; rfl

theorem map_vj1 (s : W) : e (vj1 s) = vj1 (e s) := by
  rw [vj1, e.map_lam (F' := fun n => prr (app (e s) n)) fun n _ => by rw [e.map_prr, e.map_app],
    e.map_dom]; rfl

theorem map_falC : e falC = falC := by rw [falC, map_cNg, map_cAt, e.map_empty]; rfl

theorem map_twA (s : W) : e (twA s) = twA (e s) := by
  rw [twA, twA, apply_ite e, map_cNg, map_cAt, map_cAt, ib_map_sq₂, ib_map_sq₂, map_vj0, map_vj1,
    e.map_empty]
  refine if_congr ?_ rfl rfl
  rw [← e.map_dom, e.forall_mem]
  exact forall₂_congr fun n _ => by
    rw [← e.map_app, ← e.map_prl, ← e.map_prr, ← e.map_pr, e.eq_iff]

theorem map_scA (x s : W) : e (scA x s) = scA (e x) (e s) := by
  rw [scA, scA, apply_ite e, map_falC, map_cAt, map_vj1]
  refine if_congr ?_ rfl rfl
  rw [← e.map_dom, e.forall_mem]
  exact forall₂_congr fun n _ => by
    rw [← e.map_app, ← e.map_app, ← e.map_prr, ← e.map_pr, e.eq_iff]

theorem map_twC (w : W) : e (twC w) = twC (e w) := by
  rw [twC, map_subC, e.map_lam (F' := twA) fun s _ => map_twA e s, e.map_FinSeq, e.map_omega]; rfl

theorem map_cyC (w : W) : e (cyC w) = cyC (e w) := by
  rw [cyC, map_subC, e.map_lam (F' := fun s => cAt (sq ![s, ∅])) fun s _ => by
    rw [map_cAt, ib_map_sq₂, e.map_empty], e.map_FinSeq, e.map_omega]; rfl

theorem map_scC (x w : W) : e (scC x w) = scC (e x) (e w) := by
  rw [scC, map_subC, e.map_lam (F' := scA (e x)) fun s _ => map_scA e x s, e.map_FinSeq,
    e.map_omega]; rfl

end Absolute

end Woodin2019
