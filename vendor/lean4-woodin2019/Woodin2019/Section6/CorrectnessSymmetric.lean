module

public import Woodin2019.Section1.InftyBorelDefinable
public import Woodin2019.Section6.CorrectnessCover

/-!
# The models `N(Y)`

Let `N` be an inner model and let `Y` be a set. The class `N(Y)` is `adjCls N Y`.

* `isZF_adjCls`: the class `N(Y)` is a model of ZF.
* `adjCls_of_seq`: let the elements of the elements of `Y` belong to `Y` or to `N`, and suppose that the
  `ω`-sequences of finite sequences of elements of `Y` and the `ω`-sequences of elements of `N` belong to
  `N(Y)`. Then every `ω`-sequence of elements of `N(Y)` belongs to `N(Y)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {N : V → Prop} {Y : V}

section ZF

variable [IsZF V]

/-- Finitely many elements of `N(Y)` belong to one of the classes `L(N ∩ V_α, Y)`. -/
theorem adjCls_common (hN : IsInnerModel N) : ∀ {k : ℕ} (c : Fin k → V), (∀ i, adjCls N Y (c i)) →
    ∃ α, IsOrd α ∧ ∀ i, InL (opair (sep (Vs α) N) Y) (c i)
  | 0, _, _ => ⟨∅, isOrd_empty, fun i => i.elim0⟩
  | k + 1, c, hc => by
    obtain ⟨α, hα, h⟩ := adjCls_common hN (fun i : Fin k => c i.castSucc) fun i => hc _
    obtain ⟨β, hβ, h1⟩ := hc (Fin.last k)
    refine ⟨α ∪ β, hα.union hβ, Fin.lastCases ?_ fun i => ?_⟩
    · exact ib_inL_mono hN hβ (hα.union hβ) (fun _ h => mem_union.2 (.inr h)) h1
    · exact ib_inL_mono hN hα (hα.union hβ) (fun _ h => mem_union.2 (.inl h)) (h i)

/-- The set `N(Y) ∩ V_Θ` belongs to `N(Y)`. -/
theorem adjCls_sep_Vs (hN : IsInnerModel N) (Y : V) {Θ : V} (hΘ : IsOrd Θ) :
    adjCls N Y (sep (Vs Θ) (adjCls N Y)) := by
  obtain ⟨a, β, ha, hβ, h⟩ := exists_lvS hN Y hΘ
  rw [h]
  have h1 : adjCls N Y (opair (opair Y a) (opair β Θ)) :=
    .ib_opair hN (.ib_opair hN (adjCls_self N Y) (adjCls_of_mem hN ha))
      (.ib_opair hN (adjCls_of_mem hN (hN.ord _ hβ)) (adjCls_of_mem hN (hN.ord _ hΘ)))
  simpa using adjCls.ib_apply (f := fun _ c => lvS (pfst (pfst c)) (psnd (pfst c)) (pfst (psnd c))
    (psnd (psnd c))) (fun B C e x => by
      simp only [map_lvS, EndEmb.map_pfst, EndEmb.map_psnd]) h1

/-- **The class `N(Y)` is a model of ZF**, for an inner model `N` and a set `Y`. For the separation axiom, a
formula is reflected to a set `m = N(Y) ∩ V_Θ`, and the subset is defined in a model `L(N ∩ V_α, Y)` that
contains `m` and the parameters. -/
theorem isZF_adjCls (hN : IsInnerModel N) (Y : V) : IsZF (classSub (adjCls N Y)) := by
  have hMd : DP fun c : Fin 1 → V => adjCls N Y (c 0) := DP.ib_adjCls hN (.const Y) (.var 0)
  refine isZF_classSub hMd (fun x y hx hy => hx.mem hy) (adjCls_of_mem hN hN.omega)
    (fun P hP a => ?_) fun a => ⟨_, adjCls_sep_Vs hN Y (isOrd_rk a), fun x hx hxM =>
      (mem_sep hMd).2 ⟨(mem_Vs (isOrd_rk a)).2 (rk_mem hx), hxM⟩⟩
  obtain ⟨n, φ, d, hφ⟩ := hP.exists_formula
  obtain ⟨G, hG, hGo, hr⟩ := exists_reflecting_op_class hMd φ
  obtain ⟨α₀, hα₀, hcα⟩ := exists_Vs_bound (Fin.snoc (fun i => (d i : V)) (a : V) : Fin (n + 1) → V)
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) :=
    fun hf => hG.subst (t := fun _ => _) fun _ => hf
  obtain ⟨Θ, hΘ, h2, h3, -⟩ := exists_closed_stage isReg_omega hα₀ (G := G) hG hGo
  have hin : ∀ {x : V}, x ∈ sep (Vs Θ) (adjCls N Y) ↔ x ∈ Vs Θ ∧ adjCls N Y x := mem_sep hMd
  have hmono : ∀ x, x ∈ Vs α₀ → x ∈ Vs Θ :=
    Vs_mono hα₀ hΘ.1 ((hα₀.subset_iff hΘ.1).2 (.inl h2))
  have hd : ∀ i, (d i : V) ∈ Vs Θ := fun i => hmono _ (by simpa using hcα i.castSucc)
  have ha : (a : V) ∈ Vs Θ := hmono _ (by simpa using hcα (Fin.last n))
  -- the parameters in one class `L(N ∩ V_α, Y)`
  obtain ⟨α, hα, hL⟩ := adjCls_common (Y := Y) hN
    (Fin.snoc (Fin.snoc (fun i => (d i : V)) (a : V) : Fin (n + 1) → V)
      (sep (Vs Θ) (adjCls N Y)) : Fin (n + 2) → V)
    (Fin.lastCases (by simpa using adjCls_sep_Vs hN Y hΘ.1) (Fin.lastCases
      (by rw [Fin.snoc_castSucc, Fin.snoc_last]; exact a.property) fun i => by
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact (d i).property))
  have hdL : ∀ i, InL (opair (sep (Vs α) N) Y) (d i : V) := fun i => by
    simpa using hL i.castSucc.castSucc
  have haL : InL (opair (sep (Vs α) N) Y) (a : V) := by simpa using hL (Fin.last n).castSucc
  have hmL : InL (opair (sep (Vs α) N) Y) (sep (Vs Θ) (adjCls N Y)) := by
    simpa using hL (Fin.last (n + 1))
  generalize hX : opair (sep (Vs α) N) Y = X at hdL haL hmL
  let E := InL.emb X
  let m' : classSub (InL X) := ⟨_, hmL⟩
  let a' : classSub (InL X) := ⟨_, haL⟩
  let d' : Fin n → classSub (InL X) := fun i => ⟨_, hdL i⟩
  have hdef : DP fun c : Fin 1 → classSub (InL X) =>
      RIn m' φ (Fin.append d' fun _ => c 0) := by
    refine (DP.rIn φ (f := fun _ => m') (v := Fin.append (fun i _ => d' i) fun _ c => c 0) (.const _)
      ?_).congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_))
    · exact Fin.addCases (fun i => by simpa using DT.const _) fun i => by simpa using DT.var _
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  let b : classSub (InL X) := sep a' fun x => RIn m' φ (Fin.append d' fun _ => x)
  refine ⟨⟨(b : V), α, hα, hX ▸ b.property⟩, fun x => ?_⟩
  rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]
  have h4 : ∀ hx : (x : V) ∈ (a : V), RIn m' φ (Fin.append d' fun _ => ⟨x, haL.mem hx⟩) ↔ P x :=
    fun hx => by
    rw [← E.rIn_iff, hφ fun _ => x, ← rC_iff, ← hr Θ hΘ h3]
    · refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp <;> rfl
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simpa using hin.2 ⟨hd i, (d i).property⟩
      · simpa using hin.2 ⟨isTrans_Vs hΘ.1 _ ha _ hx, x.property⟩
  constructor
  · intro hx
    obtain ⟨w, hw, h5⟩ := E.mem_map.1 (hx : (x : V) ∈ E b)
    obtain ⟨h6, h7⟩ := (mem_sep hdef).1 hw
    have h8 : (x : V) ∈ (a : V) := h5 ▸ E.mem_iff.2 h6
    refine ⟨h8, (h4 h8).1 ?_⟩
    rwa [show (⟨x, haL.mem h8⟩ : classSub (InL X)) = w from Subtype.ext h5]
  · rintro ⟨hx, h5⟩
    exact E.mem_iff.2 ((mem_sep hdef).2
      ⟨show (⟨x, haL.mem hx⟩ : classSub (InL X)) ∈ a' from SetModel.coe_mem_coe.1 hx, (h4 hx).2 h5⟩)

end ZF

/-- Suppose that the elements of the elements of `Y` belong to `Y` or to `N`, and that `N(Y)` contains the
`ω`-sequences of finite sequences of elements of `Y` and the `ω`-sequences of elements of `N`. Then every
`ω`-sequence of elements of `N(Y)` belongs to `N(Y)`, since the elements of `N(Y)` are values of codes in
`N` at finite sequences of elements of `Y`. -/
theorem adjCls_of_seq [IsZFC V] (hN : IsInnerModel N) (hY : ∀ y, y ∈ Y → ∀ z, z ∈ y → z ∈ Y ∨ N z)
    (h1 : ∀ s, IsFunc s omega (FinSeq Y) → adjCls N Y s)
    (h2 : ∀ t, IsFn t omega → (∀ n, n ∈ (omega : V) → N (app t n)) → adjCls N Y t) {F : V}
    (hF : IsFn F omega) (hFM : ∀ n, n ∈ (omega : V) → adjCls N Y (app F n)) : adjCls N Y F := by
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hex : ∀ n, n ∈ (omega : V) → ∃ z, pfst z ∈ FinSeq Y ∧ N (psnd z) ∧
      app F n = tmY (pfst z) Y (psnd z) := fun n hn => by
    obtain ⟨a, ha, h⟩ := exists_tmY hN hY (hFM n hn)
    obtain ⟨k, hk, y, hy, hya⟩ := exists_fin_enum ha
    obtain ⟨t, ht, h3⟩ := h y (mem_FinSeq.2 ⟨k, hk, hy⟩) (hya ▸ Subset.refl _)
    exact ⟨opair y t, by simpa using mem_FinSeq.2 ⟨k, hk, hy⟩, by simpa using ht, by simpa using h3⟩
  obtain ⟨z, -, hz⟩ := exists_fn (R := fun n z => pfst z ∈ FinSeq Y ∧ N (psnd z) ∧
      app F n = tmY (pfst z) Y (psnd z)) omega hex
  have h3 := h1 (lam omega fun n => pfst (app z n)) ((isFn_lam _).isFunc fun n hn => by
    rw [app_lam hn]; exact (hz n hn).1)
  have h4 := h2 (lam omega fun n => psnd (app z n)) (isFn_lam _) fun n hn => by
    rw [app_lam hn]; exact (hz n hn).2.1
  have h5 : F = lam omega fun n => tmY (app (lam omega fun n => pfst (app z n)) n) Y
      (app (lam omega fun n => psnd (app z n)) n) := by
    refine hF.ext (isFn_lam _) fun n hn => ?_
    rw [app_lam hn, app_lam hn, app_lam hn]
    exact (hz n hn).2.2
  rw [h5]
  simpa using adjCls.ib_apply (f := fun _ c => lam omega fun n =>
    tmY (app (pfst (pfst c)) n) (psnd c) (app (psnd (pfst c)) n)) (fun B C e x =>
      (e.map_lam (F' := fun n => tmY (app (pfst (pfst (e x))) n) (psnd (e x)) (app (psnd (pfst (e x))) n))
        (fun w _ => by simp only [map_tmY, EndEmb.map_app, EndEmb.map_pfst, EndEmb.map_psnd])
        (by prove_def) (by prove_def)).trans (by rw [e.map_omega]))
    (.ib_opair hN (.ib_opair hN h3 h4) (adjCls_self N Y))

/-- The sequence of finite sequences of reals that the reals `d` and `r` code: the `n`-th sequence has the
length `d(n)`, and the number `r(⟨⟨n, i⟩, j⟩)` is the value at `j` of its `i`-th term. -/
noncomputable def crSeq [IsZF V] (d r : V) : V := lam omega fun n => lam (app d n) fun i =>
  lam omega fun j => app r (pr (pr n i) j)

theorem map_crSeq {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    (d r : W) : e (crSeq d r) = crSeq (e d) (e r) := by
  refine (e.map_lam (F' := fun n => lam (app (e d) n) fun i =>
    lam omega fun j => app (e r) (pr (pr n i) j)) (fun n _ => ?_) (by prove_def) (by prove_def)).trans
    (by rw [e.map_omega]; rfl)
  refine (e.map_lam (F' := fun i => lam omega fun j => app (e r) (pr (pr (e n) i) j)) (fun i _ => ?_)
    (by prove_def) (by prove_def)).trans (by rw [e.map_app])
  exact (e.map_lam (F' := fun j => app (e r) (pr (pr (e n) (e i)) j)) (fun j _ => by
    simp only [EndEmb.map_app, EndEmb.map_pr]) (by prove_def) (by prove_def)).trans
    (by rw [e.map_omega])

/-- Every `ω`-sequence of finite sequences of reals is coded by two reals. -/
theorem exists_crSeq [IsZF V] {s : V} (hs : IsFunc s omega (FinSeq (Rl V))) :
    ∃ d r, d ∈ Rl V ∧ r ∈ Rl V ∧ s = crSeq d r := by
  classical
  have hsn : ∀ n, n ∈ (omega : V) → dom (app s n) ∈ (omega : V) ∧
      IsFunc (app s n) (dom (app s n)) (Rl V) := fun n hn => mem_FinSeq_dom (hs.app_mem hn)
  let F : V → V := fun k => if prr (prl k) ∈ dom (app s (prl (prl k)))
    then app (app (app s (prl (prl k))) (prr (prl k))) (prr k) else ∅
  have hFd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => F (f c) := fun {m f} hf => by
    change DT fun c => if prr (prl (f c)) ∈ dom (app s (prl (prl (f c))))
      then app (app (app s (prl (prl (f c)))) (prr (prl (f c)))) (prr (f c)) else ∅
    prove_def
  refine ⟨lam omega fun n => dom (app s n), lam omega F, mem_Rl.2 ((isFn_lam _).isFunc fun n hn => ?_),
    mem_Rl.2 ((isFn_lam _ (hFd (.var 0))).isFunc fun k hk => ?_), hs.isFn.ext (isFn_lam _) fun n hn => ?_⟩
  · rw [app_lam hn]; exact (hsn n hn).1
  · rw [app_lam hk (hFd (.var 0))]
    change (if prr (prl k) ∈ dom (app s (prl (prl k)))
      then app (app (app s (prl (prl k))) (prr (prl k))) (prr k) else ∅) ∈ _
    split_ifs with h
    · exact (mem_Rl.1 ((hsn _ (prl_mem _)).2.app_mem h)).app_mem (prr_mem _)
    · exact empty_mem_omega
  · rw [crSeq, app_lam hn, app_lam hn]
    refine (hsn n hn).2.isFn.ext (isFn_lam _) fun i hi => ?_
    have hiω := isOrd_omega.trans hi (hsn n hn).1
    rw [app_lam hi]
    refine (mem_Rl.1 ((hsn n hn).2.app_mem hi)).isFn.ext (isFn_lam _) fun j hj => ?_
    rw [app_lam hj, app_lam (pr_mem (pr_mem hn hiω) hj) (hFd (.var 0))]
    change _ = if prr (prl (pr (pr n i) j)) ∈ dom (app s (prl (prl (pr (pr n i) j))))
      then app (app (app s (prl (prl (pr (pr n i) j)))) (prr (prl (pr (pr n i) j))))
        (prr (pr (pr n i) j)) else ∅
    rw [prl_pr (pr_mem hn hiω) hj, prr_pr (pr_mem hn hiω) hj, prl_pr hn hiω, prr_pr hn hiω, ite_eq_left hi]

/-- **The model `N(ℝ)` is closed under `ω`-sequences**, if it contains the `ω`-sequences of elements of
`N`. -/
theorem adjCls_Rl_of_seq [IsZFC V] (hN : IsInnerModel N)
    (h : ∀ t, IsFn t omega → (∀ n, n ∈ (omega : V) → N (app t n)) → adjCls N (Rl V) t) {F : V}
    (hF : IsFn F omega) (hFM : ∀ n, n ∈ (omega : V) → adjCls N (Rl V) (app F n)) :
    adjCls N (Rl V) F := by
  refine adjCls_of_seq hN (fun y hy z hz => .inr ?_) (fun s hs => ?_) h hF hFM
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hy).1 z hz)
    exact hN.opair (hN.trans _ _ hN.omega ha) (hN.trans _ _ hN.omega hb)
  · obtain ⟨d, r, hd, hr, rfl⟩ := exists_crSeq hs
    simpa using adjCls.ib_apply (f := fun _ c => crSeq (pfst c) (psnd c)) (fun B C e x => by
      simp only [map_crSeq, EndEmb.map_pfst, EndEmb.map_psnd])
      (.ib_opair hN ((adjCls_self N (Rl V)).mem hd) ((adjCls_self N (Rl V)).mem hr))

end Woodin2019
