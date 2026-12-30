module

public import Woodin2019.Section1.DeterminacyTuring
public import SetModel.Determinacy.ConeMeasure
public import SetModel.Suslin.PointedTrees

/-!
# The Turing degrees as a notion of degree

* `LdRec F f`: the function `f` on the natural numbers belongs to the set `F`. For a set `F` that is
  closed in the sense of `IsRecClosed y F`, the rules `LdRec.comp`, `LdRec.pr`, `LdRec.natRec`
  and others give the functions that are computable with the oracle `y`.
* `isDegree_TRed`: Turing reducibility is a notion of degree, so that Martin's cone theorem
  `SetModel.IsDegree.cone` applies: the two parts of a real are reducible to the real, and a play that
  follows a strategy `σ` is reducible to the moves of the other player, if `σ` is.
* `tlow_leC`: the set of the reals that are Turing reducible to a real is countable. The enumeration
  `tvT d` is given by the codes of the computations.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

@[defn] theorem DP.isRecClosed {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsRecClosed (f c) (g c) := by
  unfold IsRecClosed; prove_def

@[defn] theorem DP.tRed {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => TRed (f c) (g c) := by unfold TRed; prove_def

@[defn] theorem DT.tdeg {f : (Fin n → V) → V} (hf : DT f) : DT fun c => tdeg (f c) := by
  unfold Woodin2019.tdeg; prove_def

@[defn] theorem DT.TDegs : DT fun _ : Fin n → V => TDegs V := by unfold Woodin2019.TDegs; prove_def

@[defn] theorem DP.tLe {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => TLe (f c) (g c) := by unfold TLe; prove_def

@[defn] theorem DP.turingDet : DP fun _ : Fin n → V => TuringDet V := by unfold TuringDet; prove_def

@[defn] theorem DT.tlow {f : (Fin n → V) → V} (hf : DT f) : DT fun c => tlow (f c) := by
  unfold Woodin2019.tlow; prove_def

/-! ### Recursion on the natural numbers -/

theorem ld_natRec_mem {a : V} {H : V → V → V} (hH : DT fun c : Fin 2 → V => H (c 0) (c 1))
    (ha : a ∈ (omega : V)) (h : ∀ i r, i ∈ (omega : V) → r ∈ (omega : V) → H i r ∈ (omega : V)) {k : V}
    (hk : k ∈ (omega : V)) : natRec a H k ∈ (omega : V) := by
  refine omega_induction (P := fun k => natRec a H k ∈ (omega : V)) ?_ ?_ (fun k hk ih => ?_) hk
  · refine DP.mem (DT.natRec (DT.const a) ?_ (DT.var 0)) (by prove_def)
    exact hH.subst (t := ![_, _]) fun i => by fin_cases i <;> exact DT.var _
  · rw [natRec_empty hH]; exact ha
  · rw [natRec_succ hH hk]; exact h _ _ hk ih

theorem ld_natRec_congr {a : V} {H H' : V → V → V} (hH : DT fun c : Fin 2 → V => H (c 0) (c 1))
    (hH' : DT fun c : Fin 2 → V => H' (c 0) (c 1)) (ha : a ∈ (omega : V))
    (h : ∀ i r, i ∈ (omega : V) → r ∈ (omega : V) → H i r ∈ (omega : V))
    (he : ∀ i r, i ∈ (omega : V) → r ∈ (omega : V) → H i r = H' i r) {k : V}
    (hk : k ∈ (omega : V)) : natRec a H k = natRec a H' k := by
  refine omega_induction (P := fun k => natRec a H k = natRec a H' k) ?_ ?_ (fun k hk ih => ?_) hk
  · refine DP.eq (DT.natRec (DT.const a) ?_ (DT.var 0)) (DT.natRec (DT.const a) ?_ (DT.var 0))
    · exact hH.subst (t := ![_, _]) fun i => by fin_cases i <;> exact DT.var _
    · exact hH'.subst (t := ![_, _]) fun i => by fin_cases i <;> exact DT.var _
  · rw [natRec_empty hH, natRec_empty hH']
  · rw [natRec_succ hH hk, natRec_succ hH' hk, ← ih, he _ _ hk (ld_natRec_mem hH ha h hk)]

/-! ### The calculus of the recursive functions -/

/-- The definable function `f`, restricted to the natural numbers, belongs to `F`. -/
def LdRec (F : V) (f : V → V) : Prop := (DT fun c : Fin 1 → V => f (c 0)) ∧ lam omega f ∈ F

namespace LdRec

variable {y F : V} {f g h : V → V}

theorem dt (h : LdRec F f) {m : ℕ} {t : (Fin m → V) → V} (ht : DT t) : DT fun c => f (t c) :=
  h.1.subst (t := fun _ => t) fun _ => ht

theorem congr (h : LdRec F f) (hg : DT fun c : Fin 1 → V => g (c 0))
    (h' : ∀ k, k ∈ (omega : V) → f k = g k) : LdRec F g :=
  ⟨hg, lam_congr h' h.1 hg ▸ h.2⟩

section

variable (hF : F ⊆ Rl V)

include hF

theorem mem (h : LdRec F f) {k : V} (hk : k ∈ (omega : V)) : f k ∈ (omega : V) := by
  have h1 := (mem_Rl.1 (hF _ h.2)).app_mem hk
  rwa [app_lam hk h.1] at h1

end

section

variable (hF : F ⊆ Rl V) (hy : IsRecClosed y F)

include hF hy

omit hy in
theorem of_mem {x : V} (h : x ∈ F) : LdRec F (app x) := by
  refine ⟨by prove_def, ?_⟩
  have h1 : lam omega (app x) = x := (isFn_lam _).ext (mem_Rl.1 (hF _ h)).isFn fun k hk => app_lam hk
  exact h1.symm ▸ h

theorem oracle : LdRec F (app y) := of_mem hF hy.1.1

omit hF in
theorem id : LdRec F fun k => k := ⟨DT.var 0, hy.1.2.1⟩

theorem comp (h : LdRec F f) (h' : LdRec F g) : LdRec F fun k => f (g k) := by
  refine ⟨h.dt (h'.dt (DT.var 0)), ?_⟩
  have h1 := hy.2.1 _ h.2 _ h'.2
  have h2 : lam omega (fun k => app (lam omega f) (app (lam omega g) k)) = lam omega fun k => f (g k) :=
    lam_congr (fun k hk => by rw [app_lam hk h'.1, app_lam (h'.mem hF hk) h.1]) (by prove_def)
      (h.dt (h'.dt (DT.var 0)))
  exact h2 ▸ h1

theorem succ (h : LdRec F f) : LdRec F fun k => SetModel.succ (f k) :=
  comp (f := SetModel.succ) hF hy ⟨by prove_def, hy.1.2.2.2.1⟩ h

theorem prl (h : LdRec F f) : LdRec F fun k => SetModel.prl (f k) :=
  comp (f := SetModel.prl) hF hy ⟨by prove_def, hy.1.2.2.2.2.1⟩ h

theorem prr (h : LdRec F f) : LdRec F fun k => SetModel.prr (f k) :=
  comp (f := SetModel.prr) hF hy ⟨by prove_def, hy.1.2.2.2.2.2⟩ h

omit hF in
theorem pr (h : LdRec F f) (h' : LdRec F g) : LdRec F fun k => SetModel.pr (f k) (g k) := by
  refine ⟨DT.pr (h.dt (DT.var 0)) (h'.dt (DT.var 0)), ?_⟩
  have h1 := hy.2.2.1 _ h.2 _ h'.2
  have h2 : lam omega (fun k => SetModel.pr (app (lam omega f) k) (app (lam omega g) k)) =
      lam omega fun k => SetModel.pr (f k) (g k) :=
    lam_congr (fun k hk => by rw [app_lam hk h.1, app_lam hk h'.1]) (by prove_def)
      (DT.pr (h.dt (DT.var 0)) (h'.dt (DT.var 0)))
  exact h2 ▸ h1

/-- The constant functions. -/
theorem const {c : V} (hc : c ∈ (omega : V)) : LdRec F fun _ => c := by
  refine ⟨DT.const c, ?_⟩
  refine omega_induction (P := fun c => lam omega (fun _ => c) ∈ F) (by prove_def) hy.1.2.2.1
    (fun c hc ih => ?_) hc
  exact (succ (f := fun _ => c) hF hy ⟨DT.const c, ih⟩).2

/-- Primitive recursion. The function `H` is given on the codes of the triples `(k, i, r)`. -/
theorem natRec {a m : V → V} {H : V → V → V → V} (ha : LdRec F a) (hm : LdRec F m) (hg : LdRec F g)
    (hH : ∀ k i r, k ∈ (omega : V) → i ∈ (omega : V) → r ∈ (omega : V) →
      g (SetModel.pr k (SetModel.pr i r)) = H k i r)
    (hHd : DT fun c : Fin 3 → V => H (c 0) (c 1) (c 2) := by prove_def) :
    LdRec F fun k => SetModel.natRec (a k) (H k) (m k) := by
  have hHd' : ∀ k, DT fun c : Fin 2 → V => H k (c 0) (c 1) := fun k =>
    hHd.subst (t := ![fun _ => k, fun c => c 0, fun c => c 1]) fun i => by
      fin_cases i
      exacts [DT.const _, DT.var _, DT.var _]
  have hd : DT fun c : Fin 1 → V => SetModel.natRec (a (c 0)) (H (c 0)) (m (c 0)) := by
    refine DT.natRec (H := fun c => H (c 0)) (ha.dt (DT.var 0)) ?_ (hm.dt (DT.var 0))
    exact hHd.subst (t := ![_, _, _]) fun i => by
      fin_cases i
      exacts [DT.var _, DT.var _, DT.var _]
  have h1 : LdRec F _ := comp hF hy ⟨by prove_def, hy.2.2.2.1 _ ha.2 _ hg.2⟩ (pr hy (id hy) hm)
  refine h1.congr hd fun k hk => ?_
  have hmk := hm.mem hF hk
  have hgk : ∀ i r, i ∈ (omega : V) → r ∈ (omega : V) →
      app (lam omega g) (SetModel.pr k (SetModel.pr i r)) = H k i r := fun i r hi hr => by
    rw [app_lam (pr_mem hk (pr_mem hi hr)) hg.1, hH k i r hk hi hr]
  rw [prl_pr hk hmk, prr_pr hk hmk, app_lam hk ha.1]
  exact ld_natRec_congr (by prove_def) (hHd' k) (ha.mem hF hk)
    (fun i r hi hr => by rw [hgk i r hi hr, ← hH k i r hk hi hr]; exact hg.mem hF (pr_mem hk (pr_mem hi hr)))
    hgk hmk

open Classical in
/-- Definition by cases. -/
theorem ite (hp : LdRec F h) (hf : LdRec F f) (hg : LdRec F g) :
    LdRec F fun k => if h k = ∅ then f k else g k := by
  refine (natRec (H := fun k _ _ => g k) hF hy hf hp (comp hF hy hg (prl hF hy (id hy)))
    (fun k i r hk hi hr => by rw [prl_pr hk (pr_mem hi hr)]) (hg.dt (DT.var 0))).congr
    (.ite (DP.eq (hp.dt (DT.var 0)) (by prove_def)) (hf.dt (DT.var 0)) (hg.dt (DT.var 0)))
    fun k hk => ?_
  rcases omega_cases (hp.mem hF hk) with h1 | ⟨i, hi, h1⟩
  · rw [h1, ite_eq_left rfl, natRec_empty (by prove_def)]
  · rw [h1, ite_eq_right (succ_ne_empty _), natRec_succ (H := fun _ _ => g k) (by prove_def) hi]

theorem dbl (h : LdRec F f) : LdRec F fun k => SetModel.dbl (f k) := by
  refine comp (f := SetModel.dbl) hF hy ?_ h
  exact (natRec (H := fun _ _ r => SetModel.succ (SetModel.succ r)) hF hy
    (const hF hy empty_mem_omega) (id hy) (succ hF hy (succ hF hy (prr hF hy (prr hF hy (id hy)))))
    fun k i r hk hi hr => by rw [prr_pr hk (pr_mem hi hr), prr_pr hi hr]).congr (by prove_def)
    fun k _ => rfl

open Classical in
/-- The code of the pair of the parity and the half of a number. -/
theorem exists_half : ∃ q : V → V, LdRec F q ∧ ∀ k, k ∈ (omega : V) →
    q (SetModel.dbl k) = SetModel.pr ∅ k ∧
      q (SetModel.succ (SetModel.dbl k)) = SetModel.pr (SetModel.succ ∅) k := by
  let H : V → V → V := fun _ t => if SetModel.prl t = ∅ then SetModel.pr (SetModel.succ ∅) (SetModel.prr t)
    else SetModel.pr ∅ (SetModel.succ (SetModel.prr t))
  have hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def
  have h1 := succ_mem_omega (empty_mem_omega (V := V))
  have hR : LdRec F fun t => SetModel.prr (SetModel.prr t) := prr hF hy (prr hF hy (id hy))
  have h2 : LdRec F fun k => SetModel.natRec (SetModel.pr ∅ ∅) (fun i r => H i r) k := by
    refine natRec (H := fun _ => H) hF hy (const hF hy (pr_mem empty_mem_omega empty_mem_omega)) (id hy)
      (ite hF hy (prl hF hy hR) (pr hy (const hF hy h1) (prr hF hy hR))
        (pr hy (const hF hy empty_mem_omega) (succ hF hy (prr hF hy hR)))) (fun k i r hk hi hr => ?_) ?_
    · rw [prr_pr hk (pr_mem hi hr), prr_pr hi hr]
    · prove_def
  refine ⟨_, h2, fun k hk => ?_⟩
  have h3 : ∀ k, k ∈ (omega : V) → SetModel.natRec (SetModel.pr ∅ ∅) H (SetModel.dbl k) = SetModel.pr ∅ k →
      SetModel.natRec (SetModel.pr ∅ ∅) H (SetModel.succ (SetModel.dbl k)) =
        SetModel.pr (SetModel.succ ∅) k := fun k hk h3 => by
    rw [natRec_succ hH (dbl_mem hk), h3]
    change (if _ then _ else _) = _
    rw [prl_pr empty_mem_omega hk, prr_pr empty_mem_omega hk, ite_eq_left rfl]
  have h4 : SetModel.natRec (SetModel.pr ∅ ∅) H (SetModel.dbl k) = SetModel.pr ∅ k := by
    refine omega_induction (P := fun k => SetModel.natRec (SetModel.pr ∅ ∅) H (SetModel.dbl k) =
      SetModel.pr ∅ k) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [dbl_empty, natRec_empty hH]
    · rw [dbl_succ hk, natRec_succ hH (succ_mem_omega (dbl_mem hk)), h3 k hk ih]
      change (if _ then _ else _) = _
      rw [prl_pr h1 hk, prr_pr h1 hk, ite_eq_right (succ_ne_empty _)]
  exact ⟨h4, h3 k hk h4⟩

/-- A real belongs to `F` if its two parts do. -/
theorem mem_of_evn_odd {w : V} (hw : w ∈ Rl V) (h : evn w ∈ F) (h' : odd w ∈ F) : w ∈ F := by
  classical
  obtain ⟨q, hq, hq'⟩ := exists_half hF hy
  have h1 : LdRec F (app w) := by
    refine (ite hF hy (prl hF hy hq) (comp hF hy (of_mem hF h) (prr hF hy hq))
      (comp hF hy (of_mem hF h') (prr hF hy hq))).congr (by prove_def) fun n hn => ?_
    have h1 := succ_mem_omega (empty_mem_omega (V := V))
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hn
    · rw [(hq' k hk).1, prl_pr empty_mem_omega hk, prr_pr empty_mem_omega hk, ite_eq_left rfl, app_evn hk]
    · rw [(hq' k hk).2, prl_pr h1 hk, prr_pr h1 hk, ite_eq_right (succ_ne_empty _), app_odd hk]
  have h2 : lam omega (app w) = w := (isFn_lam _).ext (mem_Rl.1 hw).isFn fun k hk => app_lam hk
  exact h2 ▸ h1.2

end

end LdRec

/-! ### Turing reducibility is a notion of degree -/

theorem TRed.refl {x : V} (hx : x ∈ Rl V) : TRed x x := ⟨hx, hx, fun _ _ h => h.1.1⟩

theorem TRed.trans {x y z : V} (h : TRed x y) (h' : TRed y z) : TRed x z :=
  ⟨h.1, h'.2.1, fun F hF hz => h.2.2 F hF ⟨⟨h'.2.2 F hF hz, hz.1.2⟩, hz.2⟩⟩

/-- A real that is computable from a real in `F` belongs to `F`. -/
theorem TRed.mem {x y z F : V} (h : TRed x y) (hF : F ⊆ Rl V) (hz : IsRecClosed z F) (hy : y ∈ F) :
    x ∈ F := h.2.2 F hF ⟨⟨hy, hz.1.2⟩, hz.2⟩

/-- A strategy in a game on `ω`, as a function of the codes of the positions. -/
theorem ld_exists_code_strategy {σ : V} (hσ : IsFunc σ (FinSeq omega) (omega : V)) :
    ∃ r, r ∈ Rl V ∧ ∀ w, w ∈ Rl V → ∀ m, m ∈ (omega : V) → app r (encn w m) = app σ (rst w m) := by
  let P : V → V → Prop := fun e a => a ∈ (omega : V) ∧ ∃ w, w ∈ Rl V ∧ ∃ m, m ∈ (omega : V) ∧
    e = encn w m ∧ a = app σ (rst w m)
  have h1 : ∀ w, w ∈ Rl V → ∀ m, m ∈ (omega : V) → lst (P (encn w m)) = app σ (rst w m) :=
    fun w hw m hm => by
      have h2 := hσ.app_mem ((mem_Rl.1 hw).rst_mem_FinSeq hm)
      obtain ⟨-, ⟨-, w', hw', m', hm', h3, h4⟩, -⟩ := lst_spec (P := P (encn w m))
        (isOrd_of_mem_omega h2) ⟨h2, w, hw, m, hm, rfl, rfl⟩
      obtain ⟨rfl, h5⟩ := encn_inj hw hw' hm hm' h3
      rw [h4, h5]
  refine ⟨lam omega fun e => lst (P e), mem_Rl.2 ((isFn_lam _).isFunc fun e he => ?_),
    fun w hw m hm => by rw [app_lam (encn_mem hw hm), h1 w hw m hm]⟩
  rw [app_lam he]
  by_cases h2 : ∃ a, P e a
  · obtain ⟨a, h2⟩ := h2
    exact (lst_spec (P := P e) (isOrd_of_mem_omega h2.1) h2).2.1.1
  · rcases lst_eq_iff.1 (rfl : lst (P e) = lst (P e)) with h3 | ⟨-, h3⟩
    · exact (h2 ⟨_, h3.2.1⟩).elim
    · rw [h3]; exact empty_mem_omega

theorem isDegree_TRed : IsDegree (TRed : V → V → Prop) where
  trans _ _ _ h h' := h.trans h'
  even w hw := ⟨evn_mem hw, hw, fun F hF hw' =>
    (LdRec.comp hF hw' (LdRec.oracle hF hw') (LdRec.dbl hF hw' (LdRec.id hw'))).2⟩
  odd' w hw := ⟨odd_mem hw, hw, fun F hF hw' => (LdRec.comp hF hw' (LdRec.oracle hF hw')
    (LdRec.succ hF hw' (LdRec.dbl hF hw' (LdRec.id hw')))).2⟩
  first σ hσ := by
    obtain ⟨r, hr, h1⟩ := ld_exists_code_strategy hσ
    refine ⟨r, hr, fun w hw hf hrw => ⟨hw, odd_mem hw, fun F hF hy => ?_⟩⟩
    have hR := LdRec.of_mem hF (hrw.mem hF hy hy.1.1)
    have hO := LdRec.oracle hF hy
    have hI := LdRec.id hy
    -- the codes of the positions of even length
    have h2 : LdRec F fun k => encn w (dbl k) := by
      have hE := LdRec.prr hF hy (LdRec.prr hF hy hI)
      refine (LdRec.natRec (H := fun _ i e => pr (pr e (app r e)) (app (odd w) i)) hF hy
        (LdRec.const hF hy empty_mem_omega) hI
        (LdRec.pr hy (LdRec.pr hy hE (LdRec.comp hF hy hR hE))
          (LdRec.comp hF hy hO (LdRec.prl hF hy (LdRec.prr hF hy hI))))
        fun k i e hk hi he => by rw [prr_pr hk (pr_mem hi he), prr_pr hi he, prl_pr hi he]).congr
        (by prove_def) fun k hk => ?_
      refine omega_induction (P := fun k => natRec ∅ (fun i e => pr (pr e (app r e)) (app (odd w) i)) k =
        encn w (dbl k)) (by prove_def) ?_ (fun k hk ih => ?_) hk
      · rw [natRec_empty (by prove_def), dbl_empty, encn_empty]
      · rw [natRec_succ (H := fun i e => pr (pr e (app r e)) (app (odd w) i)) (by prove_def) hk, ih,
          dbl_succ hk, encn_succ w (succ_mem_omega (dbl_mem hk)), encn_succ w (dbl_mem hk),
          h1 w hw _ (dbl_mem hk), hf _ (dbl_mem hk) (dbl_mem_evs hk), app_odd hk]
    refine LdRec.mem_of_evn_odd hF hy hw ?_ hy.1.1
    have h3 := (LdRec.comp hF hy hR h2).congr (g := fun k => app w (dbl k)) (by prove_def) fun k hk => by
      rw [h1 w hw _ (dbl_mem hk), hf _ (dbl_mem hk) (dbl_mem_evs hk)]
    exact h3.2
  second σ hσ := by
    obtain ⟨r, hr, h1⟩ := ld_exists_code_strategy hσ
    refine ⟨r, hr, fun w hw hf hrw => ⟨hw, evn_mem hw, fun F hF hy => ?_⟩⟩
    have hR := LdRec.of_mem hF (hrw.mem hF hy hy.1.1)
    have hO := LdRec.oracle hF hy
    have hI := LdRec.id hy
    have hf' : ∀ k, k ∈ (omega : V) → app w (succ (dbl k)) = app r (encn w (succ (dbl k))) :=
      fun k hk => by
        have h2 := succ_mem_omega (dbl_mem hk)
        rw [h1 w hw _ h2, hf _ h2 (mem_sdiff.2 ⟨h2, succ_dbl_notMem_evs hk⟩)]
    -- the codes of the positions of even length
    have h2 : LdRec F fun k => encn w (dbl k) := by
      have hE := LdRec.pr hy (LdRec.prr hF hy (LdRec.prr hF hy hI))
        (LdRec.comp hF hy hO (LdRec.prl hF hy (LdRec.prr hF hy hI)))
      refine (LdRec.natRec
        (H := fun _ i e => pr (pr e (app (evn w) i)) (app r (pr e (app (evn w) i)))) hF hy
        (LdRec.const hF hy empty_mem_omega) hI (LdRec.pr hy hE (LdRec.comp hF hy hR hE))
        fun k i e hk hi he => by rw [prr_pr hk (pr_mem hi he), prr_pr hi he, prl_pr hi he]).congr
        (by prove_def) fun k hk => ?_
      refine omega_induction (P := fun k => natRec ∅
        (fun i e => pr (pr e (app (evn w) i)) (app r (pr e (app (evn w) i)))) k =
        encn w (dbl k)) (by prove_def) ?_ (fun k hk ih => ?_) hk
      · rw [natRec_empty (by prove_def), dbl_empty, encn_empty]
      · rw [natRec_succ (H := fun i e => pr (pr e (app (evn w) i)) (app r (pr e (app (evn w) i))))
            (by prove_def) hk, ih, dbl_succ hk, encn_succ w (succ_mem_omega (dbl_mem hk)), hf' k hk,
          encn_succ w (dbl_mem hk), app_evn hk]
    refine LdRec.mem_of_evn_odd hF hy hw hy.1.1 ?_
    have h3 := (LdRec.comp hF hy hR (LdRec.pr hy h2 hO)).congr (g := fun k => app w (succ (dbl k)))
      (by prove_def) fun k hk => by rw [hf' k hk, encn_succ w (dbl_mem hk), app_evn hk]
    exact h3.2

/-! ### Degrees and invariant sets of reals -/

theorem mem_tdeg {x y : V} : y ∈ tdeg x ↔ TRed x y ∧ TRed y x := by
  rw [tdeg, mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

theorem self_mem_tdeg {x : V} (hx : x ∈ Rl V) : x ∈ tdeg x := mem_tdeg.2 ⟨.refl hx, .refl hx⟩

theorem tdeg_eq {x y : V} (h : TRed x y) (h' : TRed y x) : tdeg x = tdeg y := ext fun z => by
  rw [mem_tdeg, mem_tdeg]
  exact ⟨fun h1 => ⟨h'.trans h1.1, h1.2.trans h⟩, fun h1 => ⟨h.trans h1.1, h1.2.trans h'⟩⟩

theorem mem_TDegs {d : V} : d ∈ TDegs V ↔ ∃ x, x ∈ Rl V ∧ d = tdeg x := by rw [TDegs, mem_repl]

theorem tLe_tdeg {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) : TLe (tdeg x) (tdeg y) ↔ TRed x y := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact (mem_tdeg.1 ha).1.trans (h.trans (mem_tdeg.1 hb).2)
  · exact fun h => ⟨x, self_mem_tdeg hx, y, self_mem_tdeg hy, h⟩

/-- Turing Determinacy in terms of the sets of reals that are invariant under Turing equivalence. -/
theorem turingDet_iff : TuringDet V ↔ ∀ A : V, A ⊆ Rl V →
    (∀ x y, x ∈ A → y ∈ Rl V → TRed x y → TRed y x → y ∈ A) →
    ∃ r, r ∈ Rl V ∧ ((∀ z, z ∈ Rl V → TRed r z → z ∈ A) ∨ ∀ z, z ∈ Rl V → TRed r z → z ∉ A) := by
  constructor
  · intro h A hA hinv
    obtain ⟨d, hd, h1⟩ := h (repl A tdeg) fun d hd => by
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hd
      exact mem_TDegs.2 ⟨x, hA x hx, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_TDegs.1 hd
    have h2 : ∀ z, z ∈ Rl V → (tdeg z ∈ repl A tdeg ↔ z ∈ A) := fun z hz => by
      rw [mem_repl]
      refine ⟨fun ⟨x, hx, h2⟩ => ?_, fun h => ⟨z, h, rfl⟩⟩
      obtain ⟨h3, h4⟩ := mem_tdeg.1 (h2 ▸ self_mem_tdeg hz)
      exact hinv x z hx hz h3 h4
    have h3 : ∀ z, z ∈ Rl V → TRed r z → tdeg z ∈ sep (TDegs V) fun d => TLe (tdeg r) d :=
      fun z hz h => (mem_sep).2 ⟨mem_TDegs.2 ⟨z, hz, rfl⟩, (tLe_tdeg hr hz).2 h⟩
    refine ⟨r, hr, h1.imp (fun h1 z hz h => (h2 z hz).1 (h1 _ (h3 z hz h))) fun h1 z hz h h4 => ?_⟩
    exact (mem_sdiff.1 (h1 _ (h3 z hz h))).2 ((h2 z hz).2 h4)
  · intro h X hX
    obtain ⟨r, hr, h1⟩ := h (sep (Rl V) fun x => tdeg x ∈ X) (fun x hx => ((mem_sep).1 hx).1)
      fun x y hx hy h1 h2 => (mem_sep).2 ⟨hy, tdeg_eq h1 h2 ▸ ((mem_sep).1 hx).2⟩
    refine ⟨tdeg r, mem_TDegs.2 ⟨r, hr, rfl⟩, h1.imp (fun h1 d hd => ?_) fun h1 d hd => ?_⟩
    all_goals
      obtain ⟨hd1, hd2⟩ := (mem_sep).1 hd
      obtain ⟨z, hz, rfl⟩ := mem_TDegs.1 hd1
      have h2 := h1 z hz ((tLe_tdeg hr hz).1 hd2)
    · exact ((mem_sep).1 h2).2
    · exact mem_sdiff.2 ⟨hd1, fun h3 => h2 ((mem_sep).2 ⟨hz, h3⟩)⟩

/-! ### The reals below a real are countable -/

open Classical in
/-- The operations of the closure: composition, pairing, primitive recursion and minimization. -/
noncomputable def opT (j a b : V) : V :=
  if j = ∅ then lam omega (fun k => app a (app b k))
  else if j = succ ∅ then lam omega (fun k => pr (app a k) (app b k))
  else if j = succ (succ ∅) then
    lam omega fun k => natRec (app a (prl k)) (fun i r => app b (pr (prl k) (pr i r))) (prr k)
  else lam omega fun m => lst fun i => i ∈ (omega : V) ∧ app a (pr m i) = ∅

open Classical in
@[defn] theorem DT.opT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => opT (f c) (g c) (h c) := by unfold Woodin2019.opT; prove_def

open Classical in
/-- The functions with which the closure begins. -/
noncomputable def bsT (y j : V) : V :=
  if j = ∅ then y else if j = succ ∅ then lam omega (fun k => k)
  else if j = succ (succ ∅) then lam omega (fun _ => ∅)
  else if j = succ (succ (succ ∅)) then lam omega succ
  else if j = succ (succ (succ (succ ∅))) then lam omega prl else lam omega prr

open Classical in
@[defn] theorem DT.bsT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => bsT (f c) (g c) := by unfold Woodin2019.bsT; prove_def

open Classical in
/-- The function that is computed from `y` by the computation with the code `t`. -/
noncomputable def tvT (y t : V) : V :=
  recV (fun t g => if IsTri t then opT (prl t) (app g (prl (prr t))) (app g (prr (prr t)))
    else bsT y (prl t)) t

open Classical in
@[defn] theorem DT.tvT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => tvT (f c) (g c) := by unfold Woodin2019.tvT; prove_def

theorem tvT_pr (y : V) {j m i : V} (hj : j ∈ (omega : V)) (hm : m ∈ (omega : V))
    (hi : i ∈ (omega : V)) : tvT y (pr j (pr m i)) = opT j (tvT y m) (tvT y i) := by
  classical
  have hp := pr_mem hm hi
  have ho := (isOrd_of_mem_omega (pr_mem hj hp)).1 _ (mem_pr hj hp).2
  rw [tvT, recV_eq, ite_eq_left ⟨j, hj, m, hm, i, hi, rfl⟩, prl_pr hj hp, prr_pr hj hp,
    prl_pr hm hi, prr_pr hm hi, app_lam (ho _ (mem_pr hm hi).1), app_lam (ho _ (mem_pr hm hi).2)]
  rfl

theorem tvT_of_not (y : V) {t : V} (h : ¬ IsTri t) : tvT y t = bsT y (prl t) := by
  classical
  rw [tvT, recV_eq, ite_eq_right h]

theorem tvT_base (y : V) {j : V} (hj : j ∈ (omega : V)) : tvT y (pr j ∅) = bsT y j := by
  rw [tvT_of_not, prl_pr hj empty_mem_omega]
  rintro ⟨j', hj', m, hm, i, hi, h⟩
  exact pr_ne hm hi (pr_inj hj empty_mem_omega hj' (pr_mem hm hi) h).2.symm

theorem lst_mem_omega {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0))
    (h : ∀ i, P i → i ∈ (omega : V)) : lst P ∈ (omega : V) := by
  by_cases h2 : ∃ a, P a
  · obtain ⟨a, h2⟩ := h2
    exact h _ (lst_spec (isOrd_of_mem_omega (h a h2)) h2 hP).2.1
  · rcases lst_eq_iff.1 (rfl : lst P = lst P) with h3 | ⟨-, h3⟩
    · exact (h2 ⟨_, h3.2.1⟩).elim
    · rw [h3]; exact empty_mem_omega

theorem opT_mem {j a b : V} (ha : a ∈ Rl V) (hb : b ∈ Rl V) : opT j a b ∈ Rl V := by
  have ha' := fun {k : V} (hk : k ∈ (omega : V)) => (mem_Rl.1 ha).app_mem hk
  have hb' := fun {k : V} (hk : k ∈ (omega : V)) => (mem_Rl.1 hb).app_mem hk
  unfold opT
  split_ifs
  · exact mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact ha' (hb' hk))
  · exact mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact pr_mem (ha' hk) (hb' hk))
  · refine mem_Rl.2 ((isFn_lam _).isFunc fun k hk => ?_)
    rw [app_lam hk]
    exact ld_natRec_mem (by prove_def) (ha' (prl_mem_omega k)) (fun i r hi hr =>
      hb' (pr_mem (prl_mem_omega k) (pr_mem hi hr))) (prr_mem_omega k)
  · refine mem_Rl.2 ((isFn_lam _).isFunc fun k hk => ?_)
    rw [app_lam hk]
    exact lst_mem_omega (by prove_def) fun i hi => hi.1

theorem bsT_mem {y j : V} (hy : y ∈ Rl V) : bsT y j ∈ Rl V := by
  have h : ∀ {f : V → V}, (DT fun c : Fin 1 → V => f (c 0)) → (∀ k, k ∈ (omega : V) → f k ∈ (omega : V)) →
      lam omega f ∈ Rl V := fun {f} hf h =>
    mem_Rl.2 ((isFn_lam _ hf).isFunc fun k hk => by rw [app_lam hk hf]; exact h k hk)
  unfold bsT
  split_ifs
  · exact hy
  · exact h (by prove_def) fun _ hk => hk
  · exact h (by prove_def) fun _ _ => empty_mem_omega
  · exact h (by prove_def) fun _ hk => succ_mem_omega hk
  · exact h (by prove_def) fun k _ => prl_mem_omega k
  · exact h (by prove_def) fun k _ => prr_mem_omega k

/-- The set of the reals that are Turing reducible to `d` is countable. -/
theorem tlow_leC {d : V} (hd : d ∈ Rl V) : tlow d ≼ᶜ omega := by
  have h1 : ∀ t, t ∈ (omega : V) → tvT d t ∈ Rl V := fun t ht =>
    tvD_induction (P := fun t => tvT d t ∈ Rl V) (fun t _ h => by rw [tvT_of_not d h]; exact bsT_mem hd)
      (fun j m i hj hm hi h1 h2 => by rw [tvT_pr d hj hm hi]; exact opT_mem h1 h2) ht
  have h0 := empty_mem_omega (V := V)
  have hs : ∀ {k : V}, k ∈ (omega : V) → succ k ∈ (omega : V) := succ_mem_omega
  have hC : ∀ x, x ∈ repl omega (tvT d) ↔ ∃ t, t ∈ (omega : V) ∧ x = tvT d t := fun x => mem_repl
  have hne : ∀ k : V, succ k ≠ ∅ := succ_ne_empty
  have hinj : ∀ k l : V, succ k = succ l ↔ k = l := fun k l => ⟨succ_inj, fun h => h ▸ rfl⟩
  have hb : ∀ {j x : V}, j ∈ (omega : V) → bsT d j = x → x ∈ repl omega (tvT d) := fun hj h =>
    (hC _).2 ⟨_, pr_mem hj h0, h.symm.trans (tvT_base d hj).symm⟩
  have ho : ∀ {j a b x : V}, j ∈ (omega : V) → a ∈ repl omega (tvT d) → b ∈ repl omega (tvT d) →
      opT j a b = x → x ∈ repl omega (tvT d) := fun hj ha hb h => by
    obtain ⟨m, hm, rfl⟩ := (hC _).1 ha
    obtain ⟨i, hi, rfl⟩ := (hC _).1 hb
    exact (hC _).2 ⟨_, pr_mem hj (pr_mem hm hi), h.symm.trans (tvT_pr d hj hm hi).symm⟩
  have h2 : IsRecClosed d (repl omega (tvT d)) := by
    refine ⟨⟨hb h0 ?_, hb (hs h0) ?_, hb (hs (hs h0)) ?_, hb (hs (hs (hs h0))) ?_,
      hb (hs (hs (hs (hs h0)))) ?_, hb (hs (hs (hs (hs (hs h0))))) ?_⟩,
      fun f hf g hg => ho h0 hf hg ?_, fun f hf g hg => ho (hs h0) hf hg ?_,
      fun f hf g hg => ho (hs (hs h0)) hf hg ?_, fun f hf _ => ho (hs (hs (hs h0))) hf hf ?_⟩
    all_goals
      first | unfold bsT | unfold opT
      simp only [hne, (hne _).symm, hinj, ite_false, ite_true]
  refine leC_of_surj_ord isOrd_omega (F := tvT d) fun x hx => ?_
  obtain ⟨t, ht, h3⟩ := (hC x).1 ((TRed.mem ((mem_sep).1 hx).2 (fun x hx => by
    obtain ⟨t, ht, rfl⟩ := (hC x).1 hx
    exact h1 t ht) h2 h2.1.1))
  exact ⟨t, ht, h3.symm⟩

end Woodin2019
