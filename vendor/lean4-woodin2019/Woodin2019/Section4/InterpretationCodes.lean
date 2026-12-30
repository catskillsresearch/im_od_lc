module

public import Woodin2019.Section4.InterpretationReal
public import Woodin2019.Section2.ConstructibleUB
public import Woodin2019.Section6.ClassMaps
public import SetModel.Determinacy.CodingStep

/-!
# Transitive sets that are coded by universally Baire sets (Section 4)

A set `E` of reals codes a transitive set `N` if a function on the reals carries the relation `jn x y ∈ E` to
membership in `N`. Every element of `L_Θ(Γ^∞, ℝ)` is an element of a transitive set that is coded by a
universally Baire set, and the interpretation of the code codes the image of this set under the embeddings
`π_GH`.

* `IsTCode E N f`: the set `E` codes the transitive set `N` with the function `f`, and the reals `cnum m` and
  `crl y` code the number `m` and the real `y`.
* `IsTCode.unique`: the set `E` determines `N` and `f`.
* `TCodeCl E`: the real formula that says that `E` codes a transitive set (`IsTCode.cl`,
  `TCodeCl.exists_isTCode`, `ld_exists_tcodeRF`).
* `ld_exists_isTCode`: if every set is in `L(A, ℝ)`, then a transitive image `T` of the reals is contained in a
  coded transitive set `N`, and `N` satisfies the formulas that are true in all transitive sets with a given
  element.
* `IsSmallIn C T`: the set `T` is a transitive set of `L(C, ℝ)` that is an image of the reals there.
* `mem_lTh_iff`: the elements of `L_Θ(Γ^∞, ℝ)` are the elements of the small sets of the models `L(C, ℝ)`, for
  `C` universally Baire.
* `ld_exists_ub_code`: a small set `T` of `L(C, ℝ)` is contained in a transitive set that is coded by a
  universally Baire set and satisfies a given absolute statement on elements of `T`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

theorem ld_snoc_mem {V : Type u} [L.Structure V] {n : ℕ} {c : Fin n → V} {y N : V} (hc : ∀ i, c i ∈ N)
    (hy : y ∈ N) : ∀ i, (Fin.snoc c y : Fin (n + 1) → V) i ∈ N :=
  Fin.lastCases (by rw [Fin.snoc_last]; exact hy) fun i => by rw [Fin.snoc_castSucc]; exact hc i

/-! ### Codes of transitive sets -/

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {E N f N' f' : V}

/-- The set `E` of reals codes the transitive set `N`: the function `f` from the reals onto `N` carries the
relation `jn x y ∈ E` to membership, the real `cnum m` is a code of the number `m`, and `crl y` is a code of the
real `y`. -/
structure IsTCode (E N f : V) : Prop extends IsCollE E N f where
  func : IsFunc f (Rl V) N
  num : ∀ m, m ∈ (omega : V) → app f (cnum m) = m
  rl : ∀ y, y ∈ Rl V → app f (crl y) = y

theorem isTCode_iff : IsTCode E N f ↔ (IsTrans N ∧ (∀ x, x ∈ Rl V → app f x ∈ N) ∧
    (∀ y, y ∈ N → ∃ x, x ∈ Rl V ∧ app f x = y) ∧
    ∀ x, x ∈ Rl V → ∀ y, y ∈ Rl V → (jn x y ∈ E ↔ app f x ∈ app f y)) ∧ IsFunc f (Rl V) N ∧
    (∀ m, m ∈ (omega : V) → app f (cnum m) = m) ∧ ∀ y, y ∈ Rl V → app f (crl y) = y :=
  ⟨fun h => ⟨⟨h.trans, h.mem, h.surj, fun x hx y hy => h.iff x y hx hy⟩, h.func, h.num, h.rl⟩,
    fun ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ => ⟨⟨h1, h2, h3, fun x y hx hy => h4 x hx y hy⟩, h5, h6, h7⟩⟩

@[defn] protected theorem DP.isTCode {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsTCode (f c) (g c) (h c) := by simp only [isTCode_iff]; prove_def

theorem IsTCode.reals_subset (h : IsTCode E N f) : Rl V ⊆ N :=
  fun y hy => h.rl y hy ▸ h.mem _ (crl_mem hy)

theorem IsTCode.omega_subset (h : IsTCode E N f) : (omega : V) ⊆ N :=
  fun m hm => h.num m hm ▸ h.mem _ (cnum_mem hm)

/-- The values of the collapsing function only depend on the coding set. -/
theorem ld_collE_app_eq (h : IsCollE E N f) (h' : IsCollE E N' f') {a : V} (ha : a ∈ Rl V) :
    app f a = app f' a := by
  have key : ∀ u a, a ∈ Rl V → app f a = u → app f' a = u := fun u => by
    refine mem_induction (P := fun u => ∀ a, a ∈ Rl V → app f a = u → app f' a = u) (by prove_def)
      (fun u ih a ha hau => ?_) u
    subst hau
    refine SetModel.ext fun z => ?_
    rw [h.mem_iff ha, h'.mem_iff ha]
    refine exists_congr fun b => and_congr_right fun hb => and_congr_right fun hE => ?_
    rw [ih _ ((h.iff b a hb ha).1 hE) b hb rfl]
  exact (key _ a ha rfl).symm

/-- A set of reals codes at most one transitive set, with one function. -/
theorem IsTCode.unique (h : IsTCode E N f) (h' : IsTCode E N' f') : N = N' ∧ f = f' := by
  have h1 : N = N' := by
    refine SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := h.surj y hy
      exact ld_collE_app_eq h.toIsCollE h'.toIsCollE hx ▸ h'.mem x hx
    · obtain ⟨x, hx, rfl⟩ := h'.surj y hy
      exact ld_collE_app_eq h'.toIsCollE h.toIsCollE hx ▸ h.mem x hx
  exact ⟨h1, h.func.isFn.ext h'.func.isFn fun x hx => ld_collE_app_eq h.toIsCollE h'.toIsCollE hx⟩

/-- The set `E` of reals codes a transitive set: the relation `jn x y ∈ E` has no descending sequence and only
depends on the elements of the sets that are coded, and the reals `cnum m` and `crl y` code the number `m` and
the real `y`. -/
def TCodeCl (E : V) : Prop :=
  (¬ ∃ z, z ∈ Rl V ∧ ∀ m, m ∈ (omega : V) → jn (sc z (succ m)) (sc z m) ∈ E) ∧
  (∀ a, a ∈ Rl V → ∀ a', a' ∈ Rl V → ∀ b, b ∈ Rl V → EqE E a a' → jn a b ∈ E → jn a' b ∈ E) ∧
  (∀ a, a ∈ Rl V → jn a (cnum ∅) ∉ E) ∧
  (∀ m, m ∈ (omega : V) →
    ∀ a, a ∈ Rl V → (jn a (cnum (succ m)) ∈ E ↔ jn a (cnum m) ∈ E ∨ EqE E a (cnum m))) ∧
  (∀ m, m ∈ (omega : V) → ∀ k, k ∈ (omega : V) → ∃ a, a ∈ Rl V ∧ OpE E a (cnum m) (cnum k)) ∧
  ∀ y, y ∈ Rl V → ∀ a, a ∈ Rl V →
    (jn a (crl y) ∈ E ↔ ∃ m, m ∈ (omega : V) ∧ OpE E a (cnum m) (cnum (app y m)))

theorem IsTCode.cl (h : IsTCode E N f) : TCodeCl E := by
  have h7 : ∀ {a m k : V}, a ∈ Rl V → m ∈ (omega : V) → k ∈ (omega : V) →
      (OpE E a (cnum m) (cnum k) ↔ app f a = opair m k) := fun ha hm hk => by
    rw [h.opE_iff ha (cnum_mem hm) (cnum_mem hk), h.num _ hm, h.num _ hk]
  refine ⟨fun ⟨z, hz, h3⟩ => ?_, fun a ha a' ha' b hb h3 h4 => ?_, fun a ha h3 => ?_,
    fun m hm a ha => ?_, fun m hm k hk => ?_, fun y hy a ha => ?_⟩
  · refine not_descending (c := f) (f := lam omega (sc z)) fun m hm => ?_
    rw [app_lam (succ_mem_omega hm), app_lam hm]
    exact (h.iff _ _ (sc_mem hz (succ_mem_omega hm)) (sc_mem hz hm)).1 (h3 m hm)
  · rw [h.iff a' b ha' hb, ← (h.eqE_iff ha ha').1 h3]; exact (h.iff a b ha hb).1 h4
  · have := (h.iff _ _ ha (cnum_mem empty_mem_omega)).1 h3
    rw [h.num _ empty_mem_omega] at this; exact notMem_empty _ this
  · rw [h.iff _ _ ha (cnum_mem (succ_mem_omega hm)), h.iff _ _ ha (cnum_mem hm),
      h.eqE_iff ha (cnum_mem hm), h.num _ (succ_mem_omega hm), h.num _ hm, mem_succ]
  · have h3 : IsFunc (lam omega fun _ : V => k) omega omega :=
      (isFn_lam _).isFunc fun i hi => by rwa [app_lam hi]
    have h4 : opair m k ∈ N := h.trans _ (h.reals_subset _ (mem_Rl.2 h3)) _ ((mem_lam).2 ⟨m, hm, rfl⟩)
    obtain ⟨a, ha, h5⟩ := h.surj _ h4
    exact ⟨a, ha, (h7 ha hm hk).2 h5⟩
  · have hy' := mem_Rl.1 hy
    rw [h.iff _ _ ha (crl_mem hy), h.rl y hy, hy'.isFn.mem_iff]
    exact exists_congr fun m => and_congr_right fun hm => (h7 ha hm (hy'.app_mem hm)).symm

/-- If `E` satisfies the clauses of `TCodeCl` and dependent choice holds, then `E` codes a transitive set, by
Mostowski's theorem. -/
theorem TCodeCl.exists_isTCode (hDC : DC V) (h : TCodeCl E) : ∃ N f, IsTCode E N f := by
  obtain ⟨h1, h2, h30, h31, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := exists_collapse (S := Rl V) (R := fun a b => jn a b ∈ E)
      (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf, -, h3⟩ := (hDC B).exists_seq (R := fun a b => jn b a ∈ E) hx₀ hcon
    have hf' : IsFunc f omega (Rl V) := hf.isFn.isFunc fun m hm => hB _ (hf.app_mem hm)
    obtain ⟨z, hz, h4⟩ := exists_sc hf'
    exact h1 ⟨z, hz, fun m hm => by rw [h4 _ (succ_mem_omega hm), h4 _ hm]; exact h3 m hm⟩
  have h3 : ∀ u a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u → EqE E a b := fun u => by
    refine mem_induction (P := fun u =>
      ∀ a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u → EqE E a b) (by prove_def)
      (fun u ih a b ha hb hau hbu => ?_) u
    have key : ∀ a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u →
        ∀ d, d ∈ Rl V → jn d a ∈ E → jn d b ∈ E := fun a b ha hb hau hbu d hd h4 => by
      have h5 : app c d ∈ u := hau ▸ (hc a ha _).2 ⟨d, hd, h4, rfl⟩
      obtain ⟨d', hd', h6, h7⟩ := (hc b hb _).1 (hbu ▸ h5)
      exact h2 d' hd' d hd b hb (ih _ h5 d' d hd' hd h7.symm rfl) h6
    exact fun d hd => ⟨key a b ha hb hau hbu d hd, key b a hb ha hbu hau d hd⟩
  have hf : ∀ {a}, a ∈ Rl V → app (lam (Rl V) (app c)) a = app c a := fun ha => app_lam ha
  have hC : IsCollE E (repl (Rl V) (app c)) (lam (Rl V) (app c)) := by
    refine ⟨fun y hy z hz => ?_, fun a ha => by rw [hf ha]; exact mem_repl_of_mem ha,
      fun y hy => ?_, fun a b ha hb => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hy
      obtain ⟨b, hb, -, rfl⟩ := (hc a ha z).1 hz
      exact mem_repl_of_mem hb
    · obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hy
      exact ⟨a, ha, hf ha⟩
    · rw [hf ha, hf hb]
      refine ⟨fun h4 => (hc b hb _).2 ⟨a, ha, h4, rfl⟩, fun h4 => ?_⟩
      obtain ⟨d, hd, h5, h6⟩ := (hc b hb _).1 h4
      exact h2 d hd a ha b hb (h3 _ d a hd ha rfl h6) h5
  have hn := fun m hm => hC.app_cnum h30 h31 (m := m) hm
  exact ⟨_, _, hC, (isFn_lam _).isFunc hC.mem, hn, fun y hy => hC.app_crl hn h4 h5 hy⟩

/-- Codes are absolute between models with the same reals. -/
theorem ld_isTCode_emb {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb V U) (hR : e (Rl V) = Rl U) :
    IsTCode (e E) (e N) (e f) ↔ IsTCode E N f := by
  have hn : ∀ {m : V}, m ∈ (omega : V) → e (cnum m) = cnum (e m) := fun hm => by
    rw [cnum, e.map_mk (succ_mem_omega empty_mem_omega) (cstR_mem hm), e.map_cstR, e.map_succ, e.map_empty]; rfl
  have hr : ∀ {y : V}, y ∈ Rl V → e (crl y) = crl (e y) := fun hy => by
    rw [crl, e.map_mk empty_mem_omega hy, e.map_empty]; rfl
  rw [isTCode_iff, isTCode_iff, ← hR, e.isTrans_iff, e.isFunc_iff]
  simp only [e.forall_mem, ← e.map_omega]
  refine and_congr (and_congr_right fun _ => and_congr (forall₂_congr fun x hx => ?_)
    (and_congr (forall₂_congr fun y hy => ?_) (forall₂_congr fun x hx => forall₂_congr fun y hy => ?_)))
    (and_congr_right fun _ => and_congr (forall₂_congr fun m hm => ?_) (forall₂_congr fun y hy => ?_))
  · rw [← e.map_app, e.mem_iff]
  · rw [e.exists_mem]
    exact exists_congr fun x => and_congr_right fun _ => by rw [← e.map_app, e.eq_iff]
  · rw [← e.map_jn hx hy, e.mem_iff, ← e.map_app, ← e.map_app, e.mem_iff]
  · rw [← hn hm, ← e.map_app, e.eq_iff]
  · rw [← hr hy, ← e.map_app, e.eq_iff]

/-! ### Codes from hulls -/

/-- **The existence of codes.** Suppose that every set is in `L(A, ℝ)` for a set `A` of reals. Let `T` be a
transitive set that is an image of the reals, and let `t` be a set. Then there is a set `E` of reals that
codes a transitive set `N ⊇ T` such that `N` satisfies every formula at elements of `T` that is true in all
transitive sets with the element `t`. The set `N` is the collapse of an elementary submodel of some `V_l`
that is an image of the reals and contains `T` and the reals. -/
theorem ld_exists_isTCode {A T : V} (hA : A ⊆ Rl V) (hL : ∀ z : V, InL (opair A (Rl V)) z) (hT : IsTrans T)
    (hTR : IsImR T) (t : V) : ∃ E N f, E ⊆ Rl V ∧ IsTCode E N f ∧ T ⊆ N ∧
      ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V), (∀ i, c i ∈ T) →
        (∀ M, IsTrans M → (∀ i, c i ∈ M) → t ∈ M → RIn M φ c) → RIn N φ c := by
  classical
  let S : V := T ∪ (Vs omega ∪ Rl V)
  have hS : IsTrans S := by
    refine fun y hy z hz => ?_
    rcases mem_union.1 hy with hy | hy
    · exact mem_union.2 (.inl (hT y hy z hz))
    · refine mem_union.2 (.inr (mem_union.2 (.inl ?_)))
      rcases mem_union.1 hy with hy | hy
      · exact isTrans_Vs isOrd_omega y hy z hz
      · exact Rl_subset_Vs_omega hy z hz
  obtain ⟨l, hl, htl, -⟩ := exists_add_omega (isOrd_rk (opair t S))
  replace htl := (mem_Vs hl.1).2 htl
  have hN := isTrans_Vs hl.1
  have h1 : t ∈ Vs l ∧ S ∈ Vs l :=
    ⟨hN _ (hN _ htl (upair t t) (by simp [opair])) _ (by simp),
      hN _ (hN _ htl (upair t S) (by simp [opair])) _ (by simp)⟩
  obtain ⟨M, hM, hMN, hMR, hSat⟩ :=
    exists_hull_of_isImR (A := A) (N := Vs l) (hTR.union (isImR_Vs_omega.union isImR_Rl))
      (fun z => isODR_of_inL hA (hL z)) (hN _ h1.2)
  have hTV : TV M (Vs l) := .of_sat hMN hMR.nonempty hSat
  have hcol : ∀ {y}, y ∈ S → col M y = y := fun hy => col_eq_self hS hM (hS _ hy)
  have hSR : ∀ {y}, y ∈ Rl V → y ∈ S := fun hy => mem_union.2 (.inr (mem_union.2 (.inr hy)))
  have hSω : ∀ {m}, m ∈ (omega : V) → m ∈ S :=
    fun hm => mem_union.2 (.inr (mem_union.2 (.inl (ord_mem_Vs isLim_omega hm))))
  -- the code
  obtain ⟨f₀, hf₀, hf₀'⟩ := hMR
  let F : V → V := fun w => if tg w = ∅ then odd w else if tg w = succ ∅ then app (odd w) ∅
    else col M (app f₀ (odd w))
  have hF : ∀ {m : ℕ} {g : (Fin m → V) → V}, DT g → DT fun c => F (g c) :=
    fun hg => .ite (by prove_def) (by prove_def) (.ite (by prove_def) (by prove_def) (by prove_def))
  have h01 : (succ ∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have h02 : (succ (succ ∅) : V) ∈ (omega : V) := succ_mem_omega h01
  have happ : ∀ {w}, w ∈ Rl V → app (lam (Rl V) F) w = F w := fun hw => app_lam hw
  have hclp : ∀ {y}, y ∈ S → y ∈ clp M := fun {y} hy => mem_clp.2 ⟨y, hM y hy, (hcol hy).symm⟩
  have hfn : ∀ m, m ∈ (omega : V) → app (lam (Rl V) F) (cnum m) = m := fun m hm => by
    rw [happ (cnum_mem hm)]
    simp only [F, cnum, tg_mk h01 (cstR_mem hm), odd_mk h01 (cstR_mem hm),
      ite_eq_right (succ_ne_empty (∅ : V)), ite_eq_left, app_cstR empty_mem_omega]
  have hfr : ∀ y, y ∈ Rl V → app (lam (Rl V) F) (crl y) = y := fun y hy => by
    rw [happ (crl_mem hy)]
    simp only [F, crl, tg_mk empty_mem_omega hy, odd_mk empty_mem_omega hy, ite_eq_left]
  have hE : ∀ w, w ∈ sep (Rl V) (fun w => app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w)) ↔
      w ∈ Rl V ∧ app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w) :=
    fun w => mem_sep
  have hmem : ∀ w, w ∈ Rl V → app (lam (Rl V) F) w ∈ clp M := fun w hw => by
    rw [happ hw]
    by_cases h3 : tg w = ∅
    · simp only [F, ite_eq_left h3]; exact hclp (hSR (odd_mem hw))
    · by_cases h4 : tg w = succ ∅
      · simp only [F, ite_eq_right h3, ite_eq_left h4]
        exact hclp (hSω ((mem_Rl.1 (odd_mem hw)).app_mem empty_mem_omega))
      · simp only [F, ite_eq_right h3, ite_eq_right h4]
        exact mem_clp.2 ⟨_, hf₀.app_mem (odd_mem hw), rfl⟩
  refine ⟨sep (Rl V) fun w => app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w), clp M,
    lam (Rl V) F, fun w hw => ((hE w).1 hw).1, ⟨⟨isTrans_clp M, hmem, fun y hy => ?_, fun a b ha hb => ?_⟩,
      (isFn_lam _).isFunc hmem, hfn, hfr⟩, fun y hy => hclp (mem_union.2 (.inl hy)), fun φ c hc hφ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_clp.1 hy
    obtain ⟨r, hr, rfl⟩ := hf₀' z hz
    refine ⟨mk (succ (succ ∅)) r, mk_mem h02 hr, ?_⟩
    rw [happ (mk_mem h02 hr)]
    simp only [F, tg_mk h02 hr, odd_mk h02 hr, ite_eq_right (succ_ne_empty (succ (∅ : V))),
      ite_eq_right fun h : succ (succ (∅ : V)) = succ ∅ => succ_ne_empty _ (succ_inj h)]
  · rw [hE, evn_jn ha hb, odd_jn ha hb]
    exact and_iff_right (jn_mem ha hb)
  · have hc' : ∀ i, c i ∈ S := fun i => mem_union.2 (.inl (hc i))
    have h3 := (hTV.rIn hN φ fun i => hM _ (hc' i)).2 (hφ _ hN (fun i => hN _ h1.2 _ (hc' i)) h1.1)
    rwa [show (fun i => col M (c i)) = c from funext fun i => hcol (hc' i)] at h3

/-- A coded transitive set, its function, its code, the set of the reals and `ω` are elements of one transitive
image of the reals. -/
theorem IsTCode.exists_isTrans (hE : E ⊆ Rl V) (h : IsTCode E N f) :
    ∃ T, IsTrans T ∧ IsImR T ∧ N ⊆ T ∧ N ∈ T ∧ f ∈ T ∧ E ∈ T ∧ Rl V ∈ T ∧ omega ∈ T := by
  let U : V := repl (prod N N) fun p => upair (pfst p) (psnd p)
  have hU : ∀ z, z ∈ U ↔ ∃ x y, (x ∈ N ∧ y ∈ N) ∧ z = upair x y := fun z => by
    rw [mem_repl]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hp
      exact ⟨x, y, ⟨hx, hy⟩, by simp⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨opair x y, mem_prod.2 ⟨x, y, hx, hy, rfl⟩, by simp⟩
  have hNR : IsImR N := ⟨f, h.func, h.surj⟩
  have hN0 : ∅ ∈ N := h.omega_subset _ empty_mem_omega
  have hUR : IsImR U := (hNR.prod hNR).image (F := fun p => upair (pfst p) (psnd p))
    (fun p hp => mem_repl_of_mem hp) fun z hz => by
      obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hz
      exact ⟨p, hp, rfl⟩
  let T : V := N ∪ (U ∪ (prod N N ∪ (upair N f ∪ (upair E (Rl V) ∪ upair omega omega))))
  have hT : ∀ z, z ∈ T ↔ z ∈ N ∨ z ∈ U ∨ z ∈ prod N N ∨ (z = N ∨ z = f) ∨ (z = E ∨ z = Rl V) ∨
      z = omega ∨ z = omega := fun z => by
    simp only [T, mem_union, mem_upair]
  refine ⟨T, fun y hy z hz => ?_, hNR.union (hUR.union ((hNR.prod hNR).union
    ((isImR_upair _ _).union ((isImR_upair _ _).union (isImR_upair _ _))))), fun z hz => (hT z).2 (.inl hz),
    (hT _).2 (by simp), (hT _).2 (by simp), (hT _).2 (by simp), (hT _).2 (by simp), (hT _).2 (by simp)⟩
  rw [hT] at hy ⊢
  rcases hy with hy | hy | hy | (rfl | rfl) | (rfl | rfl) | rfl | rfl
  · exact .inl (h.trans _ hy _ hz)
  · obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := (hU _).1 hy
    rcases mem_upair.1 hz with rfl | rfl
    · exact .inl ha
    · exact .inl hb
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hy
    refine .inr (.inl ((hU _).2 ?_))
    rcases mem_upair.1 hz with rfl | rfl
    · exact ⟨a, a, ⟨ha, ha⟩, rfl⟩
    · exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  · exact .inl hz
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h.func.1 _ hz)
    exact .inr (.inr (.inl (mem_prod.2 ⟨a, b, h.reals_subset _ ha, hb, rfl⟩)))
  · exact .inl (h.reals_subset _ (hE _ hz))
  · exact .inl (h.reals_subset _ hz)
  · exact .inl (h.omega_subset _ hz)
  · exact .inl (h.omega_subset _ hz)

end Codes

/-- One real formula says that a set of reals codes a transitive set. -/
theorem ld_exists_tcodeRF : ∃ ψ : RF 0, ∀ (A : ZModel.{u}) (E : A) (c : Fin 0 → A),
    TCodeCl E ↔ ψ.Real E c := by
  have h : UR fun (A : ZModel.{u}) E (_ : Fin 0 → A) => TCodeCl E := by unfold TCodeCl; prove_ur
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ, fun A E c => hψ A E c fun i => i.elim0⟩

/-! ### Small transitive sets of `L(C, ℝ)` -/

section Small

variable {V : Type u} [L.Structure V]

/-- The set `T` is a transitive set of `L(C, ℝ)` that is an image of the reals in `L(C, ℝ)`. -/
def IsSmallIn [IsZF V] (C T : V) : Prop := IsTrans T ∧ InL (opair C (Rl V)) T ∧
  ∃ π, InL (opair C (Rl V)) π ∧ IsFunc π (Rl V) T ∧ ∀ y, y ∈ T → ∃ x, x ∈ Rl V ∧ app π x = y

@[defn] protected theorem DP.isSmallIn [IsZF V] {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsSmallIn (f c) (g c) := by unfold IsSmallIn; prove_def

namespace IsSmallIn

variable [IsZF V] {C C' T T' E N f : V}

theorem trans (h : IsSmallIn C T) : IsTrans T := h.1

theorem inL (h : IsSmallIn C T) : InL (opair C (Rl V)) T := h.2.1

/-- A small set of `L(C, ℝ)` is an image of the reals in the sense of `L(C, ℝ)`. -/
theorem coe_iff {t : classSub (InL (opair C (Rl V)))} : IsSmallIn C (t : V) ↔ IsTrans t ∧ IsImR t := by
  have h1 := ub_isImR_iff (InL.emb (opair C (Rl V))) (InL.coe_Rl C) (α := t)
  have h2 := (InL.emb (opair C (Rl V))).isTrans_iff (x := t)
  refine and_congr h2 ((and_iff_right t.property).trans ⟨fun ⟨π, hπ, h⟩ => h1.2 ⟨⟨π, hπ⟩, h⟩, fun h => ?_⟩)
  obtain ⟨π, h⟩ := h1.1 h
  exact ⟨π, π.property, h⟩

theorem mono (h : IsSmallIn C T) (hC : InL (opair C' (Rl V)) C) : IsSmallIn C' T := by
  have h1 : ∀ {z}, InL (opair C (Rl V)) z → InL (opair C' (Rl V)) z :=
    fun hz => InL.trans (InL.opair_mem hC (inL_right _ _)) hz
  obtain ⟨h2, h3, π, h4, h5⟩ := h
  exact ⟨h2, h1 h3, π, h1 h4, h5⟩

theorem union (h : IsSmallIn C T) (h' : IsSmallIn C T') : IsSmallIn C (T ∪ T') := by
  obtain ⟨t, rfl⟩ : ∃ t : classSub (InL (opair C (Rl V))), (t : V) = T := ⟨⟨T, h.inL⟩, rfl⟩
  obtain ⟨t', rfl⟩ : ∃ t : classSub (InL (opair C (Rl V))), (t : V) = T' := ⟨⟨T', h'.inL⟩, rfl⟩
  rw [show (t : V) ∪ t' = ((t ∪ t' : classSub (InL (opair C (Rl V)))) : V) from
    ((InL.emb (opair C (Rl V))).map_union t t').symm]
  rw [coe_iff] at h h' ⊢
  exact ⟨fun y hy z hz => mem_union.2 ((mem_union.1 hy).imp (h.1 y · z hz) (h'.1 y · z hz)), h.2.union h'.2⟩

theorem mem {x : V} (h : IsSmallIn C T) (hx : x ∈ T) : InL (opair C (Rl V)) x := h.inL.mem hx

end IsSmallIn

/-- A nonempty transitive subset of a small set is small. -/
theorem IsSmallIn.of_subset [IsZF V] {C T T' : V} (h : IsSmallIn C T) (h1 : T' ⊆ T) (h2 : IsTrans T')
    (h3 : InL (opair C (Rl V)) T') (h4 : ∃ x, x ∈ T') : IsSmallIn C T' := by
  obtain ⟨t, rfl⟩ : ∃ t : classSub (InL (opair C (Rl V))), (t : V) = T := ⟨⟨T, h.inL⟩, rfl⟩
  obtain ⟨t', rfl⟩ : ∃ t : classSub (InL (opair C (Rl V))), (t : V) = T' := ⟨⟨T', h3⟩, rfl⟩
  obtain ⟨x, hx⟩ := h4
  exact coe_iff.2 ⟨(InL.emb (opair C (Rl V))).isTrans_iff.1 h2, (coe_iff.1 h).2.of_subset
    ((InL.emb (opair C (Rl V))).subset_iff.1 h1) ⟨⟨x, h3.mem hx⟩, (InL.emb (opair C (Rl V))).mem_iff.1 hx⟩⟩

/-- There is a small set of `L(C, ℝ)` with the element `⟨C, ℝ⟩`. -/
theorem ld_exists_small [IsZF V] {C : V} (hC : C ⊆ Rl V) : ∃ T, IsSmallIn C T ∧ opair C (Rl V) ∈ T := by
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair C (Rl V)))) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have hR : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl C)
  obtain ⟨T, h1, h2, h3⟩ := exists_trans_isImR (A := InL.set C) (by
    rw [← e.subset_iff, hR, hev]; exact hC)
  refine ⟨T, IsSmallIn.coe_iff.2 ⟨h1, h3⟩, ?_⟩
  have h4 := e.mem_iff.2 h2
  rwa [e.map_opair, hR, hev, hev] at h4

/-- **The existence of codes.** Suppose that every set is in `L(A, ℝ)`. Let the `Σ₁` relation `P(c, y)` be true,
where the `c(i)` are elements of a transitive image `T` of the reals. Then `P(c, y')` is true in some coded
transitive set `N ⊇ T`, for some `y' ∈ N`. -/
theorem ld_exists_code_of_forall {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hP : S1 P) :
    ∃ φ : L.BoundedFormula Empty (n + 1), (∀ (A : ZModel.{u}) (N : A) (c : Fin (n + 1) → A), IsTrans N →
      (∀ i, c i ∈ N) → RIn N φ c → P A c) ∧
      ∀ {U : Type u} [L.Structure U] [IsZF U] {A T : U}, A ⊆ Rl U → (∀ z : U, InL (opair A (Rl U)) z) →
        IsTrans T → IsImR T → ∀ (c : Fin n → U) (y : U), (∀ i, c i ∈ T) → P ⟨U⟩ (Fin.snoc c y) →
          ∃ E N f, E ⊆ Rl U ∧ IsTCode E N f ∧ T ⊆ N ∧ ∃ y', y' ∈ N ∧ RIn N φ (Fin.snoc c y') := by
  obtain ⟨φ, -, -, h1, h2⟩ := hP.exists_rIn
  refine ⟨φ, h1, fun {U} _ _ A T hA hL hT hTR c y hc hy => ?_⟩
  obtain ⟨t, ht⟩ := h2 _ _ hy
  obtain ⟨E, N, f, hE, hN, hTN, h3⟩ := ld_exists_isTCode hA hL hT hTR (opair t y)
  have h4 : RIn N (∃' φ) c := h3 _ c hc fun M hM hcM htM => by
    have h5 : t ∈ M ∧ y ∈ M := ⟨hM _ (hM _ htM (upair t t) (mem_upair.2 (.inl rfl))) _ (mem_upair.2 (.inl rfl)),
      hM _ (hM _ htM (upair t y) (mem_upair.2 (.inr rfl))) _ (mem_upair.2 (.inr rfl))⟩
    exact rIn_ex.2 ⟨y, h5.2, ht M hM (ld_snoc_mem hcM h5.2) h5.1⟩
  exact ⟨E, N, f, hE, hN, hTN, rIn_ex.1 h4⟩

/-- **The existence of codes in `L(C, ℝ)`.** Let the `Σ₁` relation `P(c, y)` be true in `L(C, ℝ)`, where the
`c(i)` are elements of a small set `T` of `L(C, ℝ)`. Then `P(c, y')` is true, for some `y'`, in some small
transitive set `N ⊇ T` that is coded by a set of reals of `L(C, ℝ)`. -/
theorem ld_exists_small_code [IsZF V] {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hP : S1 P) :
    ∃ φ : L.BoundedFormula Empty (n + 1), (∀ (A : ZModel.{u}) (N : A) (c : Fin (n + 1) → A), IsTrans N →
      (∀ i, c i ∈ N) → RIn N φ c → P A c) ∧
      ∀ {C T : V}, C ⊆ Rl V → IsSmallIn C T → ∀ (c : Fin n → classSub (InL (opair C (Rl V)))) y,
        (∀ i, (c i : V) ∈ T) → P ⟨_⟩ (Fin.snoc c y) →
          ∃ E N f, E ⊆ Rl V ∧ InL (opair C (Rl V)) E ∧ IsTCode E N f ∧ IsSmallIn C N ∧
            T ⊆ N ∧ ∃ y', y' ∈ N ∧ RIn N φ (Fin.snoc (fun i => (c i : V)) y') := by
  obtain ⟨φ, h1, h2⟩ := ld_exists_code_of_forall hP
  refine ⟨φ, h1, fun {C T} hC hT c y hc hy => ?_⟩
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair C (Rl V)))) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have hR : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl C)
  obtain ⟨T, rfl⟩ : ∃ t : classSub (InL (opair C (Rl V))), e t = T := ⟨⟨T, hT.inL⟩, hev _⟩
  simp only [← hev] at hc ⊢
  rw [hev, IsSmallIn.coe_iff] at hT
  obtain ⟨E, N, f, hE, hN, hTN, y', hy', h3⟩ := h2 (A := InL.set C)
    (by rw [← e.subset_iff, hR, hev]; exact hC) (InL.forall_set C) hT.1 hT.2 c y
    (fun i => e.mem_iff.1 (hc i)) hy
  refine ⟨e E, e N, e f, by have := e.subset_iff.2 hE; rwa [hR] at this, by rw [hev]; exact E.property,
    (ld_isTCode_emb e hR).2 hN, by rw [hev]; exact IsSmallIn.coe_iff.2 ⟨hN.trans, f, hN.func, hN.surj⟩,
    e.subset_iff.2 hTN, e y', e.mem_iff.2 hy', ?_⟩
  rw [show (Fin.snoc (fun i => e (c i)) (e y') : Fin (n + 1) → V) =
    fun i => e ((Fin.snoc c y' : Fin (n + 1) → _) i) from
    funext fun i => Fin.lastCases (by simp) (fun i => by simp) i]
  exact (e.rIn_iff φ _).2 h3

/-- Two universally Baire sets are constructible from one universally Baire set and the reals. -/
theorem ld_exists_ub_join [IsZFC V] (hW : ManyWoodin V) {A B : V} (hA : IsUB A) (hB : IsUB B) :
    ∃ C : V, IsUB C ∧ InL (opair C (Rl V)) A ∧ InL (opair C (Rl V)) B := by
  obtain ⟨K, hK, hK'⟩ := ub_exists_UR (n := 0) (c := Fin.elim0) hW (P := fun _ _ c => tg (c 0) = ∅)
    (by unfold SetModel.tg; prove_ur) isUB_empty fun i => i.elim0
  replace hK' : ∀ w, w ∈ Rl V → (w ∈ K ↔ tg w = ∅) := hK'
  let C : V := (SetModel.pre (Rl V) (lam (Rl V) fun x => odd x) A ∩ K) ∪
    (SetModel.pre (Rl V) (lam (Rl V) fun x => odd x) B ∩ (Rl V \ K))
  have hC : IsUB C := ((hA.pre isCts_odd).inter hK).union ((hB.pre isCts_odd).inter hK.compl)
  have hm : ∀ w, w ∈ Rl V → (w ∈ C ↔ (odd w ∈ A ∧ tg w = ∅) ∨ odd w ∈ B ∧ tg w ≠ ∅) := fun w hw => by
    have ho : app (lam (Rl V) fun x => odd x) w = odd w := app_lam hw
    simp only [C, mem_union, mem_inter, mem_pre, mem_sdiff, ho, hK' w hw, hw, true_and]
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair C (Rl V)))) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have hR : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl C)
  have hC' : ∀ z, z ∈ InL.set C ↔ e z ∈ C := fun z => by rw [← e.mem_iff, hev (InL.set C), InL.coe_set]
  have h01 : (succ ∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have key : ∀ (k : classSub (InL (opair C (Rl V)))) D, k ∈ (omega : classSub (InL (opair C (Rl V)))) →
      D ⊆ Rl V → (∀ x, x ∈ Rl V → (mk (e k) x ∈ C ↔ x ∈ D)) → InL (opair C (Rl V)) D := fun k D hk hD h => by
    have h1 : e (sep (Rl _) fun x => mk k x ∈ InL.set C) = D := by
      rw [e.map_sep (P' := fun x => mk (e k) x ∈ C) fun x hx => by
        rw [hC', e.map_mk hk hx], hR]
      refine SetModel.ext fun x => ?_
      rw [mem_sep]
      exact ⟨fun hx => (h x hx.1).1 hx.2, fun hx => ⟨hD x hx, (h x (hD x hx)).2 hx⟩⟩
    rw [← h1, hev]; exact (sep (Rl _) fun x => mk k x ∈ InL.set C).property
  refine ⟨C, hC, key ∅ A empty_mem_omega hA.1 fun x hx => ?_,
    key (succ ∅) B (succ_mem_omega empty_mem_omega) hB.1 fun x hx => ?_⟩
  · rw [e.map_empty, hm _ (mk_mem empty_mem_omega hx), odd_mk empty_mem_omega hx, tg_mk empty_mem_omega hx]
    simp
  · rw [e.map_succ, e.map_empty, hm _ (mk_mem h01 hx), odd_mk h01 hx, tg_mk h01 hx]
    simp [succ_ne_empty]

end Small

/-! ### The elements of `L_Θ(Γ^∞, ℝ)` -/

section LTheta

variable {V : Type u} [L.Structure V]

/-- The levels of the hierarchy are defined by a `Σ₁` formula. -/
theorem ld_s1t_lv : S1T fun (A : ZModel.{u}) (c : Fin 2 → A) => Lv (c 0) (c 1) := .Lv (.var 0) (.var 1)

theorem ld_d1_mem_lv : D1 fun (A : ZModel.{u}) (c : Fin 3 → A) => IsOrd (c 2) ∧ c 1 ∈ Lv (c 0) (c 2) :=
  .and (.isOrd (.var _)) (.mem (.var _) (.Lv (.var _) (.var _)))

variable [IsZF V] {x C T : V}

/-- The elements of `Θ^{L(C, ℝ)}` are the ordinal `∅` and the ordinals that are small sets of `L(C, ℝ)`. -/
theorem ld_mem_thtL_iff {α : V} : α ∈ ThtL C ↔ IsOrd α ∧ (α = ∅ ∨ IsSmallIn C α) := by
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair C (Rl V)))) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have key : ∀ α, e α ∈ ThtL C ↔ IsOrd (e α) ∧ (e α = ∅ ∨ IsSmallIn C (e α)) := fun α => by
    rw [thtL_eq, ← hev, e.mem_iff, isTheta_Tht.2, e.isOrd_iff, hev α, IsSmallIn.coe_iff, ← hev α, ← e.map_empty,
      e.eq_iff]
    exact and_congr_right fun h => or_congr_right (and_iff_right h.1).symm
  constructor
  · intro h
    obtain ⟨α, rfl⟩ : ∃ t, e t = α := by
      rw [thtL_eq, ← hev] at h
      obtain ⟨t, -, ht⟩ := e.mem_map.1 h
      exact ⟨t, ht.symm⟩
    exact (key α).1 h
  · intro h
    obtain ⟨α, rfl⟩ : ∃ t, e t = α := ⟨⟨α, InL.ord _ h.1⟩, hev _⟩
    exact (key α).2 h

/-- The elements of the small sets of `L(C, ℝ)` are in `L_Θ(Γ^∞, ℝ)`, for `C` universally Baire. -/
theorem IsSmallIn.mem_lTh (hC : IsUB C) (hT : IsSmallIn C T) (hx : x ∈ T) : x ∈ LTh V := by
  obtain ⟨T₀, hT₀, hX⟩ := ld_exists_small hC.1
  obtain ⟨φ, h1, h2⟩ := ld_exists_small_code (V := V) ld_d1_mem_lv.pos
  have h3 := hT.union hT₀
  have hxT : x ∈ T ∪ T₀ := mem_union.2 (.inl hx)
  obtain ⟨α, hα, hxα⟩ := InL.forall_base (opair C (Rl V)) ⟨x, h3.mem hxT⟩
  obtain ⟨E, N, f, -, -, -, hN, hTN, β, hβN, h4⟩ := h2 hC.1 h3 ![InL.base _, ⟨x, h3.mem hxT⟩] α
    (Fin.forall_fin_two.2 ⟨mem_union.2 (.inr hX), hxT⟩) ⟨hα, hxα⟩
  have h5 := h1 ⟨V⟩ N _ hN.trans (ld_snoc_mem (Fin.forall_fin_two.2
    ⟨hTN _ (mem_union.2 (.inr hX)), hTN _ hxT⟩) hβN) h4
  obtain ⟨hβ, hxβ⟩ : IsOrd β ∧ x ∈ Lv (opair C (Rl V)) β := h5
  refine (mem_bigU).2 ⟨C, mem_uBs.2 hC, Lv_mono (fun γ hγ => (mem_bigU).2 ⟨C, mem_uBs.2 hC, ?_⟩) x hxβ⟩
  have h6 : β ∈ ThtL C := ld_mem_thtL_iff.2 ⟨hβ, .inr
    (hN.of_subset (hN.trans _ hβN) hβ.1 (InL.ord _ hβ) ⟨γ, hγ⟩)⟩
  have h7 : IsOrd (ThtL C) := by
    rw [thtL_eq]; exact (InL.emb (opair C (Rl V))).isOrd_iff.2 isTheta_Tht.1
  exact h7.1 _ h6 _ hγ

end LTheta

section LThetaIff

variable {V : Type u} [L.Structure V]

/-- **The elements of `L_Θ(Γ^∞, ℝ)`** are the elements of the small transitive sets of the models `L(C, ℝ)`, for
`C` universally Baire. -/
theorem mem_lTh_iff [IsZFC V] (hW : ManyWoodin V) {x : V} :
    x ∈ LTh V ↔ ∃ C T : V, IsUB C ∧ IsSmallIn C T ∧ x ∈ T := by
  refine ⟨fun h => ?_, fun ⟨C, T, hC, hT, hx⟩ => hT.mem_lTh hC hx⟩
  obtain ⟨A, hA, hx⟩ := (mem_bigU).1 h
  replace hA := mem_uBs.1 hA
  -- the element `x` is in a level given by a successor below `Θ`
  obtain ⟨β, B, hB, hβ, hxβ⟩ : ∃ β B, IsUB B ∧ β ∈ ThtL B ∧ x ∈ Lv (opair A (Rl V)) (succ β) := by
    rcases mem_Lv.1 hx with h1 | ⟨β, hβ, h1⟩
    · exact ⟨∅, A, hA, ld_mem_thtL_iff.2 ⟨isOrd_empty, .inl rfl⟩, mem_Lv.2 (.inl h1)⟩
    · obtain ⟨B, hB, hβ⟩ := (mem_bigU).1 hβ
      exact ⟨β, B, mem_uBs.1 hB, hβ, mem_Lv.2 (.inr ⟨β, mem_succ.2 (.inr rfl), h1⟩)⟩
  obtain ⟨hβo, hβ⟩ := ld_mem_thtL_iff.1 hβ
  -- the ordinal `β + 2` is small
  have h2 : IsSmallIn B (succ (succ β)) := by
    have h0 : ∀ {α : V}, IsOrd α → α = ∅ ∨ IsSmallIn B α → IsSmallIn B (succ α) := fun {α} hα h => by
      obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair B (Rl V)))) V, ∀ z, e z = z :=
        ⟨InL.emb _, fun _ => rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, e t = α := ⟨⟨α, InL.ord _ hα⟩, hev _⟩
      rw [← e.map_succ, hev, IsSmallIn.coe_iff]
      refine ⟨(e.isOrd_iff.1 hα).succ.1, ?_⟩
      rcases h with h | h
      · rw [← e.map_empty, e.eq_iff] at h
        rw [h, show succ ∅ = upair ∅ ∅ from SetModel.ext fun z => by simp [mem_succ] ]
        exact isImR_singleton _
      · rw [hev, IsSmallIn.coe_iff] at h; exact h.2.succ
    exact h0 hβo.succ (.inr (h0 hβo hβ))
  obtain ⟨C, hC, hAC, hBC⟩ := ld_exists_ub_join hW hA hB
  obtain ⟨T₀, hT₀, hX⟩ := ld_exists_small hA.1
  obtain ⟨φ, h3, h4⟩ := ld_exists_small_code (V := V) ld_s1t_lv.{u}
  have h5 := (hT₀.mono hAC).union (h2.mono hBC)
  have h6 : opair A (Rl V) ∈ T₀ ∪ succ (succ β) := mem_union.2 (.inl hX)
  have h7 : succ β ∈ T₀ ∪ succ (succ β) := mem_union.2 (.inr (mem_succ.2 (.inr rfl)))
  obtain ⟨a, ha⟩ : ∃ a : classSub (InL (opair C (Rl V))), (a : V) = opair A (Rl V) := ⟨⟨_, h5.mem h6⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : classSub (InL (opair C (Rl V))), (b : V) = succ β := ⟨⟨_, h5.mem h7⟩, rfl⟩
  replace h6 : (a : V) ∈ T₀ ∪ succ (succ β) := ha ▸ h6
  replace h7 : (b : V) ∈ T₀ ∪ succ (succ β) := hb ▸ h7
  obtain ⟨E, N, f, -, -, -, hN, hTN, y, hyN, h8⟩ := h4 hC.1 h5 ![a, b] (Lv a b)
    (Fin.forall_fin_two.2 ⟨h6, h7⟩) (by rw [Fin.snoc_last, Fin.init_snoc]; rfl)
  have h9 := h3 ⟨V⟩ N _ hN.trans (ld_snoc_mem (Fin.forall_fin_two.2 ⟨hTN _ h6, hTN _ h7⟩) hyN) h8
  rw [Fin.snoc_last, Fin.init_snoc] at h9
  replace h9 : y = Lv (a : V) b := h9
  exact ⟨C, N, hC, hN, hN.trans _ hyN _ (by rwa [h9, ha, hb])⟩

/-- Finitely many elements of `L_Θ(Γ^∞, ℝ)` are in one small transitive set of a model `L(C, ℝ)`. -/
theorem ld_exists_small_tuple [IsZFC V] (hW : ManyWoodin V) : ∀ {n : ℕ} {c : Fin n → V},
    (∀ i, c i ∈ LTh V) → ∃ C T : V, IsUB C ∧ IsSmallIn C T ∧ ∀ i, c i ∈ T
  | 0, _, _ => let ⟨T, hT, _⟩ := ld_exists_small (V := V) (C := ∅) fun x hx => absurd hx (notMem_empty x)
    ⟨∅, T, isUB_empty, hT, fun i => i.elim0⟩
  | n + 1, c, hc => by
    obtain ⟨C, T, hC, hT, h1⟩ := ld_exists_small_tuple hW fun i : Fin n => hc i.castSucc
    obtain ⟨C', T', hC', hT', h2⟩ := (mem_lTh_iff hW).1 (hc (Fin.last n))
    obtain ⟨D, hD, h3, h4⟩ := ld_exists_ub_join hW hC hC'
    exact ⟨D, _, hD, (hT.mono h3).union (hT'.mono h4), Fin.lastCases (mem_union.2 (.inr h2)) fun i =>
      mem_union.2 (.inl (h1 i))⟩

/-- A transitive set that is coded by a set `E` of reals, the function, the code, the set of the reals and `ω`
are elements of one small set of `L(E, ℝ)`. -/
theorem IsTCode.exists_small [IsZFC V] {E N f : V} (hE : E ⊆ Rl V) (h : IsTCode E N f) :
    ∃ T, IsSmallIn E T ∧ N ⊆ T ∧ N ∈ T ∧ f ∈ T ∧ E ∈ T ∧ Rl V ∈ T ∧ omega ∈ T := by
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair E (Rl V)))) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have hR : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl E)
  obtain ⟨ψ, hψ⟩ := ld_exists_tcodeRF.{u}
  have hE' : e (InL.set E) = E := hev _
  have h1 : TCodeCl (InL.set E) := (hψ ⟨_⟩ _ Fin.elim0).2 ((RF.real_endEmb e (fun y hy => by
    rw [← hR] at hy
    obtain ⟨x, -, hx⟩ := e.mem_map.1 hy
    exact ⟨x, hx⟩) ψ Fin.elim0).1 (by rw [hE']; exact (hψ ⟨V⟩ _ _).1 h.cl))
  obtain ⟨N', f', h2⟩ := h1.exists_isTCode (InL.dc hE)
  obtain ⟨T, h3, h4, h5, h6, h7, h8, h9, h0⟩ := h2.exists_isTrans (by
    rw [← e.subset_iff, hR, hE']; exact hE)
  have h10 := (ld_isTCode_emb e hR).2 h2
  rw [hE'] at h10
  obtain ⟨rfl, rfl⟩ := h.unique h10
  refine ⟨e T, by rw [hev]; exact IsSmallIn.coe_iff.2 ⟨h3, h4⟩, e.subset_iff.2 h5, e.mem_iff.2 h6,
    e.mem_iff.2 h7, ?_, ?_, by have := e.mem_iff.2 h0; rwa [e.map_omega] at this⟩
  · have := e.mem_iff.2 h8; rwa [hE'] at this
  · have := e.mem_iff.2 h9; rwa [hR] at this

/-- **The existence of universally Baire codes.** Let the absolute relation `P(c, y)` be true, where the `c(i)`
are elements of a small set `T` of `L(C, ℝ)` and `y ∈ L(C, ℝ)`, for `C` universally Baire. Then `P(c, y')` is
true, for some `y'`, in some transitive set `N ⊇ T` that is coded by a universally Baire set. -/
theorem ld_exists_ub_code [IsZFC V] (hW : ManyWoodin V) {n : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hP : D1 P) :
    ∃ φ : L.BoundedFormula Empty (n + 1), (∀ (A : ZModel.{u}) (N : A) (c : Fin (n + 1) → A), IsTrans N →
      (∀ i, c i ∈ N) → RIn N φ c → P A c) ∧
      ∀ {C T : V}, IsUB C → IsSmallIn C T → ∀ (c : Fin n → V) (y : V), (∀ i, c i ∈ T) →
        InL (opair C (Rl V)) y → P ⟨V⟩ (Fin.snoc c y) →
          ∃ E N f, IsUB E ∧ IsTCode E N f ∧ T ⊆ N ∧ ∃ y', y' ∈ N ∧ RIn N φ (Fin.snoc c y') := by
  obtain ⟨φ, h1, h2⟩ := ld_exists_small_code (V := V) hP.pos
  refine ⟨φ, h1, fun {C T} hC hT c y hc hy h => ?_⟩
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair C (Rl V)))) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  obtain ⟨c, rfl⟩ : ∃ c' : Fin n → classSub (InL (opair C (Rl V))), (fun i => (c' i : V)) = c :=
    ⟨fun i => ⟨c i, hT.mem (hc i)⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y' : classSub (InL (opair C (Rl V))), (y' : V) = y := ⟨⟨y, hy⟩, rfl⟩
  have h3 : P ⟨classSub (InL (opair C (Rl V)))⟩ (Fin.snoc c y) := (hP.map_endEmb e _).1 (by
    rwa [show (fun i => e ((Fin.snoc c y : Fin (n + 1) → _) i)) = Fin.snoc (fun i => (c i : V)) (y : V)
      from funext fun i => Fin.lastCases (by simp [hev]) (fun i => by simp [hev]) i])
  obtain ⟨E, N, f, hE, hEL, hN, -, hTN, h4⟩ := h2 hC.1 hT c y hc h3
  exact ⟨E, N, f, theorem2_4_1 hW hC hE hEL, hN, hTN, h4⟩

end LThetaIff

end Woodin2019
