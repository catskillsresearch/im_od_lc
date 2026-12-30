module

public import Woodin2019.Section2.LargerModel
public import Woodin2019.Section4.InterpretationTrees

/-!
# Interpretations commute with real quantifiers (Section 4)

Let there be a proper class of Woodin cardinals in `V`, and let `E : V → W` be an extension of `V` in which
every universally Baire set of `V` has an interpretation, as in the generic extensions of `V`.

* `ub_exists_UR`: a set of reals that is defined by a real formula from a universally Baire set and reals is
  universally Baire.
* `ub_exists_unif`: a universally Baire relation has a universally Baire uniformization.
* `ldgI V`, `ldgK c`, `ldgComp a b`: codes of the identity, of a constant map and of a composition of digit
  maps.
* `IsInterp.exists_iff`: the interpretation commutes with the quantifier `∃ z ∈ ℝ`.
* `IsInterp.real_iff`: the interpretation commutes with all real formulas.
* `IsInterp.real_elem`: `(ℝ, A)` is an elementary substructure of `(ℝ_W, A_W)`, for the real formulas.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-! ### Universally Baire sets and real formulas -/

section Closure

variable {V : Type u} [L.Structure V] [IsZFC V] {A : V} {n : ℕ}

/-- A set of reals that is defined by a real formula from a universally Baire set `A` and reals belongs to
`L(A, ℝ)`, and so it is universally Baire by Theorem 2.4(1). -/
theorem ub_exists_UR (hW : ManyWoodin V) {P : ∀ A : ZModel.{u}, A → (Fin (n + 1) → A) → Prop} (hP : UR P)
    (hA : IsUB A) {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) :
    ∃ T : V, IsUB T ∧ ∀ w, w ∈ Rl V → (w ∈ T ↔ P ⟨V⟩ A (Fin.snoc c w)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : RF (n + 1), ∀ (A : ZModel.{u}) (E : A) (c : Fin (n + 1) → A),
    (∀ i, c i ∈ Rl A) → (P A E c ↔ φ.Real E c) := hP
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair A (Rl V)))) V, ∀ z, e z = z :=
    ⟨InL.emb _, fun _ => rfl⟩
  have he : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl A)
  have hR : ∀ y, y ∈ Rl V → ∃ x, y = e x := fun y hy => by
    rw [← he] at hy
    obtain ⟨x, -, h⟩ := e.mem_map.1 hy
    exact ⟨x, h⟩
  choose c' hc' using fun i => hR _ (hc i)
  let A' : classSub (InL (opair A (Rl V))) := ⟨A, inL_left _ _⟩
  have hT : ∀ w, w ∈ Rl V → (w ∈ e (φ.ext A' c') ↔ φ.Real A (Fin.snoc c w)) := fun w hw => by
    obtain ⟨w, rfl⟩ := hR w hw
    rw [e.mem_iff, RF.mem_ext, and_iff_right (e.mem_Rl_iff.1 hw), ← RF.real_endEmb e hR φ, hev A']
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc']
  refine ⟨_, theorem2_4_1 hW hA (B := e (φ.ext A' c')) ?_ ?_, fun w hw => (hT w hw).trans
    (hφ ⟨V⟩ A _ (forall_snoc_mem hc hw)).symm⟩
  · exact fun x hx => he ▸ e.subset_iff.2 (fun x hx => (RF.mem_ext.1 hx).1) x hx
  · rw [hev]
    exact Subtype.property _

/-- **Uniformization of universally Baire sets.** Let there be a proper class of Woodin cardinals. Then every
universally Baire relation between reals has a universally Baire uniformization. The relation is Suslin in a
model `L(B, ℝ)` with a universally Baire set `B`. -/
theorem ub_exists_unif (hW : ManyWoodin V) (hA : IsUB A) :
    ∃ F : V, IsUB F ∧ F ⊆ A ∧ ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ jn y z ∈ A) → ∃! z, z ∈ Rl V ∧ jn y z ∈ F := by
  obtain ⟨B, hB, h, h1⟩ := ub_exists_larger hW hA
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair B (Rl V)))) V, ∀ z, e z = z :=
    ⟨InL.emb _, fun _ => rfl⟩
  have he : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl B)
  have hR : ∀ y, y ∈ Rl V → ∃ x, y = e x := fun y hy => by
    rw [← he] at hy
    obtain ⟨x, -, h⟩ := e.mem_map.1 hy
    exact ⟨x, h⟩
  let A₀ : classSub (InL (opair A (Rl V))) := ⟨A, inL_left _ _⟩
  obtain ⟨F, hF, h2⟩ := (h1.scs A₀ ((InL.emb _).subset_iff.1 (by
    rw [show (InL.emb (opair A (Rl V))) (Rl _) = Rl V from InL.coe_Rl A]; exact hA.1))).1.exists_unif
  obtain ⟨A', hA'⟩ : ∃ A' : classSub (InL (opair B (Rl V))), A' = clsEmb h (fun _ _ hx hy => hx.mem hy) A₀ :=
    ⟨_, rfl⟩
  rw [← hA'] at hF h2
  have hAA : e A' = A := by rw [hev, hA', coe_clsEmb]
  have hFA : e F ⊆ A := hAA ▸ e.subset_iff.2 hF
  have hjn : ∀ y z X, y ∈ Rl _ → z ∈ Rl _ → (jn (e y) (e z) ∈ e X ↔ jn y z ∈ X) := fun y z X hy hz => by
    rw [← e.map_jn hy hz, e.mem_iff]
  refine ⟨e F, theorem2_4_1 hW hB (Subset.trans hFA hA.1) (hev F ▸ F.2), hFA, fun y hy ⟨z, hz, h3⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := hR y hy
  obtain ⟨z, rfl⟩ := hR z hz
  rw [e.mem_Rl_iff] at hy hz
  rw [← hAA, hjn y z A' hy hz] at h3
  obtain ⟨w, ⟨hw, h4⟩, h5⟩ := h2 y hy ⟨z, hz, h3⟩
  refine ⟨e w, ⟨e.mem_Rl_iff.2 hw, (hjn y w F hy hw).2 h4⟩, fun v ⟨hv, h6⟩ => ?_⟩
  obtain ⟨v, rfl⟩ := hR v hv
  rw [e.mem_Rl_iff] at hv
  exact congrArg e (h5 v ⟨hv, (hjn y v F hy hv).1 h6⟩)

end Closure

/-! ### Codes of digit maps -/

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {a b w x k m : V} {n : ℕ}

/-- The digit of `ubDig h w` that `h` prescribes by the number `m`: the digit `i` of `w` for `m = 2i`, and the
number `i` for `m = 2i + 1`. -/
noncomputable def ldDg (w m : V) : V := app (jn w (ubId V)) m

@[defn] protected theorem DT.ldDg {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => ldDg (f c) (g c) := by unfold Woodin2019.ldDg; prove_def

theorem ldDg_app (hk : k ∈ (omega : V)) : ldDg w (app a k) = app (ubDig a w) k := (app_ubDig hk).symm

theorem ldDg_const (hw : w ∈ Rl V) (hm : m ∈ (omega : V)) : ldDg w (succ (dbl m)) = m := by
  rw [ldDg, app_jn_succ_dbl hw ubId_mem hm]; exact app_lam hm

theorem ldDg_dbl (hw : w ∈ Rl V) (hm : m ∈ (omega : V)) : ldDg w (dbl m) = app w m :=
  app_jn_dbl hw ubId_mem hm

theorem ldDg_mem (hw : w ∈ Rl V) (hm : m ∈ (omega : V)) : ldDg w m ∈ (omega : V) :=
  (mem_Rl.1 (jn_mem hw ubId_mem)).app_mem hm

theorem ubDig_cstR (hw : w ∈ Rl V) (hm : m ∈ (omega : V)) : ubDig (cstR m) w = cstR (ldDg w m) :=
  Rl_ext (ubDig_mem (cstR_mem hm) hw) (cstR_mem (ldDg_mem hw hm)) fun j hj => by
    rw [app_ubDig hj, app_cstR hj, app_cstR hj]; rfl

variable (V) in
/-- The code of the identity map. -/
noncomputable def ldgI : V := lam omega fun j => dbl j

@[defn] protected theorem DT.ldgI : DT fun _ : Fin n → V => ldgI V := .const _

theorem ldgI_mem : ldgI V ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact dbl_mem hk)

theorem ubDig_ldgI (hw : w ∈ Rl V) : ubDig (ldgI V) w = w :=
  Rl_ext (ubDig_mem ldgI_mem hw) hw fun _ hj => app_ubDig_dbl hw hj hj (app_lam hj)

theorem ubDig_jn (ha : a ∈ Rl V) (hb : b ∈ Rl V) (hw : w ∈ Rl V) :
    ubDig (jn a b) w = jn (ubDig a w) (ubDig b w) := by
  have ha' := ubDig_mem ha hw
  have hb' := ubDig_mem hb hw
  refine Rl_ext (ubDig_mem (jn_mem ha hb) hw) (jn_mem ha' hb') fun j hj => ?_
  obtain ⟨i, hi, rfl | rfl⟩ := dbl_cases hj
  · rw [app_ubDig hj, app_jn_dbl ha hb hi, app_jn_dbl ha' hb' hi, app_ubDig hi]
  · rw [app_ubDig hj, app_jn_succ_dbl ha hb hi, app_jn_succ_dbl ha' hb' hi, app_ubDig hi]

theorem evn_ubDig (ha : a ∈ Rl V) (hw : w ∈ Rl V) : evn (ubDig a w) = ubDig (evn a) w := by
  conv_lhs => rw [← jn_evn_odd ha, ubDig_jn (evn_mem ha) (odd_mem ha) hw,
    evn_jn (ubDig_mem (evn_mem ha) hw) (ubDig_mem (odd_mem ha) hw)]

theorem odd_ubDig (ha : a ∈ Rl V) (hw : w ∈ Rl V) : odd (ubDig a w) = ubDig (odd a) w := by
  conv_lhs => rw [← jn_evn_odd ha, ubDig_jn (evn_mem ha) (odd_mem ha) hw,
    odd_jn (ubDig_mem (evn_mem ha) hw) (ubDig_mem (odd_mem ha) hw)]

/-- The code of the constant map with the value `c`. -/
noncomputable def ldgK (c : V) : V := lam omega fun j => succ (dbl (app c j))

@[defn] protected theorem DT.ldgK {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ldgK (f c) := by
  unfold Woodin2019.ldgK; prove_def

theorem ldgK_mem (hx : x ∈ Rl V) : ldgK x ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
    rw [app_lam hk]; exact succ_mem_omega (dbl_mem ((mem_Rl.1 hx).app_mem hk)))

theorem ubDig_ldgK (hx : x ∈ Rl V) (hw : w ∈ Rl V) : ubDig (ldgK x) w = x :=
  Rl_ext (ubDig_mem (ldgK_mem hx) hw) hx fun j hj => by
    rw [← ldDg_app hj, show app (ldgK x) j = succ (dbl (app x j)) from app_lam hj,
      ldDg_const hw ((mem_Rl.1 hx).app_mem hj)]

/-- The code of the composition of the digit maps with the codes `a` and `b`. -/
noncomputable def ldgComp (a b : V) : V :=
  lam omega fun j => app (jn b (lam omega fun i => succ (dbl i))) (app a j)

theorem ld_cst_mem : (lam omega fun i => succ (dbl i)) ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact succ_mem_omega (dbl_mem hk))

theorem ldgComp_mem (ha : a ∈ Rl V) (hb : b ∈ Rl V) : ldgComp a b ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
    rw [app_lam hk]; exact (mem_Rl.1 (jn_mem hb ld_cst_mem)).app_mem ((mem_Rl.1 ha).app_mem hk))

theorem ubDig_ldgComp (ha : a ∈ Rl V) (hb : b ∈ Rl V) (hw : w ∈ Rl V) :
    ubDig (ldgComp a b) w = ubDig a (ubDig b w) := by
  have hbw := ubDig_mem hb hw
  refine Rl_ext (ubDig_mem (ldgComp_mem ha hb) hw) (ubDig_mem ha hbw) fun j hj => ?_
  have h1 : app (ldgComp a b) j = app (jn b (lam omega fun i => succ (dbl i))) (app a j) := app_lam hj
  rw [app_ubDig hj, app_ubDig hj, h1]
  obtain ⟨i, hi, h2 | h2⟩ := dbl_cases ((mem_Rl.1 ha).app_mem hj)
  · rw [h2, app_jn_dbl hb ld_cst_mem hi, app_jn_dbl hbw ubId_mem hi, app_ubDig hi]
  · rw [h2, app_jn_succ_dbl hb ld_cst_mem hi, app_jn_succ_dbl hbw ubId_mem hi, app_lam hi,
      app_jn_succ_dbl hw ubId_mem hi]

variable {W : Type u} [L.Structure W] [IsZF W] (E : EndEmb V W)

@[simp] theorem map_ldgI : E (ldgI V) = ldgI W := by
  rw [ldgI, E.map_lam (F' := fun k => dbl k) fun _ _ => E.map_dbl _, E.map_omega]; rfl

theorem map_ldgComp (hb : b ∈ Rl V) : E (ldgComp a b) = ldgComp (E a) (E b) := by
  have h : E (lam omega fun i => succ (dbl i)) = lam omega fun i => succ (dbl i) := by
    rw [E.map_lam (F' := fun k => succ (dbl k)) fun _ _ => by rw [E.map_succ, E.map_dbl], E.map_omega]
  rw [ldgComp, E.map_lam (F' := fun j => app (jn (E b) (lam omega fun i => succ (dbl i))) (app (E a) j))
    fun j _ => by rw [E.map_app, E.map_app, E.map_jn hb ld_cst_mem, h], E.map_omega]
  rfl

theorem map_ldgK (x : V) : E (ldgK x) = ldgK (E x) := by
  rw [ldgK, E.map_lam (F' := fun j => succ (dbl (app (E x) j))) fun j _ => by
    rw [E.map_succ, E.map_dbl, E.map_app], E.map_omega]; rfl

theorem map_ldDg (hw : w ∈ Rl V) : E (ldDg w m) = ldDg (E w) (E m) := by
  rw [ldDg, E.map_app, E.map_jn hw ubId_mem, ub_map_ubId]; rfl

end Codes

/-! ### Relations between digits -/

section Digits

variable {V W : Type u} [L.Structure V] [L.Structure W] [IsZFC V] [IsZFC W] {E : EndEmb V W}

section Clauses

variable {U : Type u} [L.Structure U] [IsZFC U] {a b c w : U}

theorem ld_prl_mem {n : U} (hn : n ∈ (omega : U)) : prl (succ n) ∈ (omega : U) := by
  obtain ⟨m, k, hm, hk, h⟩ := exists_pr (succ_mem_omega hn) (succ_ne_empty n)
  rw [h, prl_pr hm hk]; exact hm

theorem ld_prr_mem {n : U} (hn : n ∈ (omega : U)) : prr (succ n) ∈ (omega : U) := by
  obtain ⟨m, k, hm, hk, h⟩ := exists_pr (succ_mem_omega hn) (succ_ne_empty n)
  rw [h, prr_pr hm hk]; exact hk

/-- The clause for the sections of a real, by the digits. -/
theorem ld_sec_iff (ha : a ∈ Rl U) (hb : b ∈ Rl U) (hc : c ∈ Rl U) :
    a = sc b (app c ∅) ↔ ∀ n, n ∈ (omega : U) → app c ∅ = prl (succ n) →
      app a (prr (succ n)) = app b n := by
  have h0 := (mem_Rl.1 hc).app_mem (empty_mem_omega (V := U))
  constructor
  · intro h n hn h1
    obtain ⟨m, k, hm, hk, h2⟩ := exists_pr (succ_mem_omega hn) (succ_ne_empty n)
    rw [h2, prl_pr hm hk] at h1
    rw [h, h2, prr_pr hm hk, h1]
    exact app_sc hm hk hn h2
  · intro h
    refine Rl_ext ha (sc_mem hb h0) fun k hk => ?_
    obtain ⟨h1, h2⟩ := succ_sUnion_pr h0 hk
    have h3 := h _ h1 (by rw [h2, prl_pr h0 hk])
    rw [h2, prr_pr h0 hk] at h3
    rw [h3, app_sc h0 hk h1 h2]

/-- The clause for the values of a real, by the digits. -/
theorem ld_val_iff (hb : b ∈ Rl U) :
    app a (app b ∅) = app c ∅ ↔ ∀ n, n ∈ (omega : U) → app b ∅ = n → app a n = app c ∅ :=
  ⟨fun h _ _ h1 => h1 ▸ h, fun h => h _ ((mem_Rl.1 hb).app_mem empty_mem_omega) rfl⟩

/-- The clause for the successor, by the digits. -/
theorem ld_suc_iff (ha : a ∈ Rl U) :
    app b ∅ = succ (app a ∅) ↔ ∀ n, n ∈ (omega : U) → app a ∅ = n → app b ∅ = succ n :=
  ⟨fun h _ _ h1 => h1 ▸ h, fun h => h _ ((mem_Rl.1 ha).app_mem empty_mem_omega) rfl⟩

end Clauses

namespace IsInterp

variable {A₁ A₂ T : V} {B₁ B₂ D : W}

/-- `rows_iff` for a definable sequence of codes of digit maps. -/
theorem seq_iff {F : V → V} (hF : ∀ k, k ∈ (omega : V) → F k ∈ Rl V) (h₁ : IsInterp E A₁ B₁)
    (h₂ : IsInterp E A₂ B₂)
    (h3 : ∀ w, w ∈ Rl V → (w ∈ A₁ ↔ ∀ k, k ∈ (omega : V) → ubDig (F k) w ∈ A₂)) {x : W} (hx : x ∈ Rl W)
    (hFd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    x ∈ B₁ ↔ ∀ k, k ∈ (omega : V) → ubDig (E (F k)) x ∈ B₂ := by
  obtain ⟨h, hh, hr⟩ := exists_sc_of hF hFd
  have hr' : ∀ k, k ∈ (omega : V) → row k h = F k := hr
  rw [h₁.rows_iff hh h₂ (fun w hw => (h3 w hw).trans (forall_congr' fun k => imp_congr_right fun hk => by
    rw [hr' k hk])) hx]
  constructor
  · intro h1 k hk
    have := h1 (E k) (E.mem_omega_iff.2 hk)
    rwa [← E.map_row, hr' k hk] at this
  · intro h1 k hk
    obtain ⟨m, hm, rfl⟩ := E.exists_omega hk
    rw [← E.map_row, hr' m hm]
    exact h1 m hm

/-- The interpretation of the set of the reals `w` such that `w(q₀) = w(q₁)` implies `w(q₂) = w(q₃)`. -/
theorem four_iff {q₀ q₁ q₂ q₃ : V} (h₀ : q₀ ∈ (omega : V)) (h₁ : q₁ ∈ (omega : V)) (h₂ : q₂ ∈ (omega : V))
    (h₃ : q₃ ∈ (omega : V)) (hT : IsInterp E T D)
    (h : ∀ w, w ∈ Rl V → (w ∈ T ↔ (app w q₀ = app w q₁ → app w q₂ = app w q₃))) {x : W} (hx : x ∈ Rl W) :
    x ∈ D ↔ (app x (E q₀) = app x (E q₁) → app x (E q₂) = app x (E q₃)) := by
  -- the four digits belong to the initial segment of length `N + 1`
  obtain ⟨N, hN, k₀, k₁, k₂, k₃⟩ :
      ∃ N, N ∈ (omega : V) ∧ q₀ ∈ succ N ∧ q₁ ∈ succ N ∧ q₂ ∈ succ N ∧ q₃ ∈ succ N := by
    obtain ⟨M₁, hM₁, a₁, b₁⟩ := exists_omega_max (succ_mem_omega h₀) h₁
    obtain ⟨M₂, hM₂, a₂, b₂⟩ := exists_omega_max hM₁ h₂
    obtain ⟨M₃, hM₃, a₃, b₃⟩ := exists_omega_max hM₂ h₃
    exact ⟨M₃, hM₃, mem_succ.2 (.inl (a₃ _ (a₂ _ (a₁ _ (mem_succ.2 (.inr rfl)))))),
      mem_succ.2 (.inl (a₃ _ (a₂ _ b₁))), mem_succ.2 (.inl (a₃ _ b₂)), mem_succ.2 (.inl b₃)⟩
  have hs := succ_mem_omega hN
  have hp : ∀ a, a ∈ (omega : V) → app (cstR (succ N)) a = succ N := fun a ha => app_cstR ha
  obtain ⟨R, hR⟩ : ∃ R : V, ∀ a s, a ∈ (omega : V) → s ∈ FinSeq (omega : V) → (opair a s ∈ R ↔
      (app s q₀ = app s q₁ → app s q₂ = app s q₃)) :=
    ⟨sep (prod omega (FinSeq omega)) fun z => app (psnd z) q₀ = app (psnd z) q₁ →
      app (psnd z) q₂ = app (psnd z) q₃, fun a s ha hs => by
      rw [mem_sep, psnd_opair, opair_mem_prod, and_iff_right ⟨ha, hs⟩]⟩
  have hr : ∀ {w : V} {q}, w ∈ Rl V → q ∈ succ N → app (rst w (succ N)) q = app w q := fun hw hq =>
    (mem_Rl.1 hw).app_rst (mem_omega_subset hs) hq
  rw [hT.closed_iff (mem_Rl.1 (cstR_mem hs)) (R := R) (fun w hw => ?_) hx]
  · obtain ⟨s, hs1, hs2⟩ := E.exists_rst_real (mem_Rl.1 hx) hN
    have h4 : ∀ {q}, q ∈ succ N → app x (E q) = E (app s q) := fun hq =>
      (ub_app_eq E (mem_Rl.1 hx) hN hs2 hq).symm
    rw [h4 k₀, h4 k₁, h4 k₂, h4 k₃, E.eq_iff, E.eq_iff]
    constructor
    · intro h5
      have h6 := h5 ∅ empty_mem_omega
      rw [hp _ empty_mem_omega, ← hs2, ← E.map_opair, E.mem_iff] at h6
      exact (hR _ _ empty_mem_omega (mem_FinSeq.2 ⟨_, hs, hs1⟩)).1 h6
    · intro h5 a ha
      rw [hp a ha, ← hs2, ← E.map_opair, E.mem_iff]
      exact (hR _ _ ha (mem_FinSeq.2 ⟨_, hs, hs1⟩)).2 h5
  · rw [h w hw]
    constructor
    · intro h5 a ha
      rw [hp a ha, hR _ _ ha ((mem_Rl.1 hw).rst_mem_FinSeq hs), hr hw k₀, hr hw k₁, hr hw k₂, hr hw k₃]
      exact h5
    · intro h5
      have h6 := h5 ∅ empty_mem_omega
      rwa [hp _ empty_mem_omega, hR _ _ empty_mem_omega ((mem_Rl.1 hw).rst_mem_FinSeq hs), hr hw k₀, hr hw k₁,
        hr hw k₂, hr hw k₃] at h6

/-! ### Interpretations of the sets that are given by real formulas -/

variable (hW : ManyWoodin V) (hI : ∀ A, IsUB A → ∃ B, IsInterp E A B)

include hW hI

/-- The interpretation of the set of the reals `w` such that, for all numbers `n`, one equality between digits
of `w` and numbers implies another one. -/
theorem digits_imp_iff {p q r s : V → V} (hp : ∀ n, n ∈ (omega : V) → p n ∈ (omega : V))
    (hq : ∀ n, n ∈ (omega : V) → q n ∈ (omega : V)) (hr : ∀ n, n ∈ (omega : V) → r n ∈ (omega : V))
    (hs : ∀ n, n ∈ (omega : V) → s n ∈ (omega : V)) (hT : IsInterp E T D)
    (h : ∀ w, w ∈ Rl V → (w ∈ T ↔ ∀ n, n ∈ (omega : V) → ldDg w (p n) = ldDg w (q n) →
      ldDg w (r n) = ldDg w (s n))) {x : W} (hx : x ∈ Rl W)
    (hpd : DT fun c : Fin 1 → V => p (c 0) := by prove_def)
    (hqd : DT fun c : Fin 1 → V => q (c 0) := by prove_def)
    (hrd : DT fun c : Fin 1 → V => r (c 0) := by prove_def)
    (hsd : DT fun c : Fin 1 → V => s (c 0) := by prove_def) :
    x ∈ D ↔ ∀ n, n ∈ (omega : V) → ldDg x (E (p n)) = ldDg x (E (q n)) →
      ldDg x (E (r n)) = ldDg x (E (s n)) := by
  have h0 : (∅ : V) ∈ (omega : V) := empty_mem_omega
  obtain ⟨K, hK, hK'⟩ := ub_exists_UR (n := 0) (c := Fin.elim0) hW (P := fun _ _ c =>
    app (c 0) (dbl (dbl ∅)) = app (c 0) (dbl (succ (dbl ∅))) →
      app (c 0) (succ (dbl (dbl ∅))) = app (c 0) (succ (dbl (succ (dbl ∅))))) (by prove_ur) isUB_empty
      fun i => i.elim0
  obtain ⟨B, hB⟩ := hI K hK
  -- the digits of a pair of pairs of constant functions
  have key : ∀ {U : Type u} [L.Structure U] [IsZFC U] {a b c d : U}, a ∈ (omega : U) → b ∈ (omega : U) →
      c ∈ (omega : U) → d ∈ (omega : U) → ∀ v, v = jn (jn (cstR a) (cstR b)) (jn (cstR c) (cstR d)) →
        app v (dbl (dbl ∅)) = a ∧ app v (dbl (succ (dbl ∅))) = b ∧ app v (succ (dbl (dbl ∅))) = c ∧
          app v (succ (dbl (succ (dbl ∅)))) = d := by
    rintro U _ _ a b c d ha hb hc hd _ rfl
    have h0 : (∅ : U) ∈ (omega : U) := empty_mem_omega
    have h1 := dbl_mem h0
    have h2 := succ_mem_omega h1
    have ha := cstR_mem ha
    have hb := cstR_mem hb
    have hc := cstR_mem hc
    have hd := cstR_mem hd
    rw [app_jn_dbl (jn_mem ha hb) (jn_mem hc hd) h1, app_jn_dbl (jn_mem ha hb) (jn_mem hc hd) h2,
      app_jn_succ_dbl (jn_mem ha hb) (jn_mem hc hd) h1, app_jn_succ_dbl (jn_mem ha hb) (jn_mem hc hd) h2,
      app_jn_dbl ha hb h0, app_jn_succ_dbl ha hb h0, app_jn_dbl hc hd h0, app_jn_succ_dbl hc hd h0]
    exact ⟨app_cstR h0, app_cstR h0, app_cstR h0, app_cstR h0⟩
  have hF : ∀ {U : Type u} [L.Structure U] [IsZFC U] {a b c d w : U}, a ∈ (omega : U) → b ∈ (omega : U) →
      c ∈ (omega : U) → d ∈ (omega : U) → w ∈ Rl U →
        ubDig (jn (jn (cstR a) (cstR b)) (jn (cstR c) (cstR d))) w =
          jn (jn (cstR (ldDg w a)) (cstR (ldDg w b))) (jn (cstR (ldDg w c)) (cstR (ldDg w d))) := by
    intro U _ _ a b c d w ha hb hc hd hw
    have ha' := cstR_mem ha
    have hb' := cstR_mem hb
    have hc' := cstR_mem hc
    have hd' := cstR_mem hd
    rw [ubDig_jn (jn_mem ha' hb') (jn_mem hc' hd') hw, ubDig_jn ha' hb' hw, ubDig_jn hc' hd' hw,
      ubDig_cstR hw ha, ubDig_cstR hw hb, ubDig_cstR hw hc, ubDig_cstR hw hd]
  have hm : ∀ n, n ∈ (omega : V) →
      jn (jn (cstR (p n)) (cstR (q n))) (jn (cstR (r n)) (cstR (s n))) ∈ Rl V := fun n hn =>
    jn_mem (jn_mem (cstR_mem (hp n hn)) (cstR_mem (hq n hn))) (jn_mem (cstR_mem (hr n hn)) (cstR_mem (hs n hn)))
  have hd : DT fun c : Fin 1 → V =>
      jn (jn (cstR (p (c 0))) (cstR (q (c 0)))) (jn (cstR (r (c 0))) (cstR (s (c 0)))) := by prove_def
  rw [hT.seq_iff (F := fun n => jn (jn (cstR (p n)) (cstR (q n))) (jn (cstR (r n)) (cstR (s n)))) hm hB
    (fun w hw => (h w hw).trans (forall_congr' fun n => imp_congr_right fun hn => ?_)) hx hd]
  · refine forall_congr' fun n => imp_congr_right fun hn => ?_
    have hE : ∀ {m : V}, m ∈ (omega : V) → E m ∈ (omega : W) := E.mem_omega_iff.2
    have h1 : E (jn (jn (cstR (p n)) (cstR (q n))) (jn (cstR (r n)) (cstR (s n)))) =
        jn (jn (cstR (E (p n))) (cstR (E (q n)))) (jn (cstR (E (r n))) (cstR (E (s n)))) := by
      rw [E.map_jn (jn_mem (cstR_mem (hp n hn)) (cstR_mem (hq n hn)))
        (jn_mem (cstR_mem (hr n hn)) (cstR_mem (hs n hn))), E.map_jn (cstR_mem (hp n hn)) (cstR_mem (hq n hn)),
        E.map_jn (cstR_mem (hr n hn)) (cstR_mem (hs n hn))]
      simp only [EndEmb.map_cstR]
    have h2 := hF (hE (hp n hn)) (hE (hq n hn)) (hE (hr n hn)) (hE (hs n hn)) hx
    obtain ⟨h3, h4, h5, h6⟩ := key (ldDg_mem hx (hE (hp n hn))) (ldDg_mem hx (hE (hq n hn)))
      (ldDg_mem hx (hE (hr n hn))) (ldDg_mem hx (hE (hs n hn))) _ h2
    rw [h1, four_iff (dbl_mem (dbl_mem h0)) (dbl_mem (succ_mem_omega (dbl_mem h0)))
      (succ_mem_omega (dbl_mem (dbl_mem h0))) (succ_mem_omega (dbl_mem (succ_mem_omega (dbl_mem h0)))) hB
      hK' (h1 ▸ ubDig_mem (E.mem_Rl_iff.2 (hm n hn)) hx)]
    simp only [EndEmb.map_dbl, EndEmb.map_succ, EndEmb.map_empty]
    rw [h3, h4, h5, h6]
  · have h2 := hF (hp n hn) (hq n hn) (hr n hn) (hs n hn) hw
    obtain ⟨h3, h4, h5, h6⟩ := key (ldDg_mem hw (hp n hn)) (ldDg_mem hw (hq n hn))
      (ldDg_mem hw (hr n hn)) (ldDg_mem hw (hs n hn)) _ h2
    refine Iff.trans ?_ (hK' _ (ubDig_mem (hm n hn) hw)).symm
    simp only [Fin.snoc_zero, Fin.isValue]
    rw [h3, h4, h5, h6]

/-- The interpretation commutes with the equality of two digit maps. -/
theorem eq_iff {a b : V} (ha : a ∈ Rl V) (hb : b ∈ Rl V) (hT : IsInterp E T D)
    (h : ∀ w, w ∈ Rl V → (w ∈ T ↔ ubDig a w = ubDig b w)) {x : W} (hx : x ∈ Rl W) :
    x ∈ D ↔ ubDig (E a) x = ubDig (E b) x := by
  have ha' := E.mem_Rl_iff.2 ha
  have hb' := E.mem_Rl_iff.2 hb
  rw [digits_imp_iff hW hI (p := fun _ => ∅) (q := fun _ => ∅) (r := app a) (s := app b)
    (fun _ _ => empty_mem_omega) (fun _ _ => empty_mem_omega) (fun _ hn => (mem_Rl.1 ha).app_mem hn)
    (fun _ hn => (mem_Rl.1 hb).app_mem hn) hT (fun w hw => (h w hw).trans ?_) hx]
  · constructor
    · intro h1
      refine Rl_ext (ubDig_mem ha' hx) (ubDig_mem hb' hx) fun n hnW => ?_
      obtain ⟨n, hn, rfl⟩ := E.exists_omega hnW
      have h2 := h1 n hn rfl
      rwa [E.map_app, E.map_app, ldDg_app (E.mem_omega_iff.2 hn), ldDg_app (E.mem_omega_iff.2 hn)] at h2
    · intro h1 n hn _
      rw [E.map_app, E.map_app, ldDg_app (E.mem_omega_iff.2 hn), ldDg_app (E.mem_omega_iff.2 hn), h1]
  · constructor
    · intro h1 n hn _
      rw [ldDg_app hn, ldDg_app hn, h1]
    · intro h1
      refine Rl_ext (ubDig_mem ha hw) (ubDig_mem hb hw) fun n hn => ?_
      have h2 := h1 n hn rfl
      rwa [ldDg_app hn, ldDg_app hn] at h2

/-- **The interpretation commutes with the quantifier over the reals.** Let `B` be the interpretation of `A`,
and let `D` be the interpretation of `{y | ∃ z, y ⊕ z ∈ A}`. Then `D = {y | ∃ z, y ⊕ z ∈ B}`.

Let `F` be a universally Baire uniformization of `A`, and let `C` be the set of the `y ⊕ (k ⊕ m)` such that the
real `z` with `y ⊕ z ∈ F` has the digit `z(k) = m`. The set `C` is universally Baire. For `y ∈ D` and every
number `k` there is a number `m` with `y ⊕ (k ⊕ m)` in the interpretation of `C`, and these numbers are the
digits of a real `z`. In `V`, a real `y ⊕ z` with `y ⊕ (k ⊕ z(k)) ∈ C` for all `k` belongs to `A`. So
`y ⊕ z ∈ B`. -/
theorem exists_iff {A : V} {B : W} (hA : IsUB A) (h : IsInterp E A B) (hT : IsInterp E T D)
    (h1 : ∀ y, y ∈ Rl V → (y ∈ T ↔ ∃ z, z ∈ Rl V ∧ jn y z ∈ A)) {x : W} (hx : x ∈ Rl W) :
    x ∈ D ↔ ∃ z, z ∈ Rl W ∧ jn x z ∈ B := by
  have hI1 := ldgI_mem (V := V)
  have hI2 := evn_mem hI1
  have hI3 := odd_mem hI1
  have he : ∀ {U : Type u} [L.Structure U] [IsZFC U] {v : U}, v ∈ Rl U → ubDig (evn (ldgI U)) v = evn v :=
    fun hv => by rw [← evn_ubDig ldgI_mem hv, ubDig_ldgI hv]
  have ho : ∀ {U : Type u} [L.Structure U] [IsZFC U] {v : U}, v ∈ Rl U → ubDig (odd (ldgI U)) v = odd v :=
    fun hv => by rw [← odd_ubDig ldgI_mem hv, ubDig_ldgI hv]
  constructor
  swap
  · rintro ⟨z, hz, h2⟩
    -- the set `{v | evn v ∈ T}`
    obtain ⟨P, hP, hP'⟩ := ub_exists_UR (n := 0) (c := Fin.elim0) hW (P := fun _ E c =>
      ∃ z, z ∈ Rl _ ∧ jn (evn (c 0)) z ∈ E) (by prove_ur) hA fun i => i.elim0
    obtain ⟨Q, hQ⟩ := hI P hP
    have hP2 : ∀ v, v ∈ Rl V → (v ∈ P ↔ ubDig (evn (ldgI V)) v ∈ T) := fun v hv => by
      rw [hP' v hv, he hv, h1 _ (evn_mem hv)]
      simp only [Fin.snoc_zero]
    have h3 : jn x z ∈ Q := h.mono hQ (fun v hv hvA => (hP2 v hv).2 (by
      rw [he hv]
      exact (h1 _ (evn_mem hv)).2 ⟨odd v, odd_mem hv, by rwa [jn_evn_odd hv]⟩)) h2
    rw [hQ.digits_iff hI2 hT hP2 (jn_mem hx hz), E.map_evn, map_ldgI, he (jn_mem hx hz), evn_jn hx hz] at h3
    exact h3
  intro hxD
  obtain ⟨F, hF, hFA, hF'⟩ := ub_exists_unif hW hA
  -- the digits of the uniformizing function
  obtain ⟨C, hC, hC'⟩ := ub_exists_UR (n := 0) (c := Fin.elim0) hW (P := fun _ E c =>
    ∃ z, z ∈ Rl _ ∧ jn (evn (c 0)) z ∈ E ∧ app z (app (evn (odd (c 0))) ∅) = app (odd (odd (c 0))) ∅)
    (by prove_ur) hF fun i => i.elim0
  simp only [Fin.snoc_zero] at hC'
  obtain ⟨C', hCC⟩ := hI C hC
  have hC2 : ∀ y k m, y ∈ Rl V → k ∈ (omega : V) → m ∈ (omega : V) →
      (jn y (jn (cstR k) (cstR m)) ∈ C ↔ ∃ z, z ∈ Rl V ∧ jn y z ∈ F ∧ app z k = m) := fun y k m hy hk hm => by
    have hk' := cstR_mem hk
    have hm' := cstR_mem hm
    have hkm := jn_mem hk' hm'
    rw [hC' _ (jn_mem hy hkm), evn_jn hy hkm, odd_jn hy hkm, evn_jn hk' hm', odd_jn hk' hm',
      app_cstR empty_mem_omega, app_cstR empty_mem_omega]
  -- for every `k` there is a digit
  have hdig : ∀ k, k ∈ (omega : W) → ∃ m, m ∈ (omega : W) ∧ jn x (jn (cstR k) (cstR m)) ∈ C' := fun k hkW => by
    obtain ⟨k, hk, rfl⟩ := E.exists_omega hkW
    have hc : ∀ {m : V}, m ∈ (omega : V) → succ (dbl m) ∈ (omega : V) := fun hm => succ_mem_omega (dbl_mem hm)
    obtain ⟨S, hS, hS'⟩ := ub_exists_UR (n := 1) (c := ![cstR k]) hW (P := fun _ E c =>
      ∀ m, m ∈ (omega : _) → ¬ ∃ z, z ∈ Rl _ ∧ jn (c 1) z ∈ E ∧ app z (app (c 0) ∅) = m) (by prove_ur) hF
      fun i => by fin_cases i; exact cstR_mem hk
    obtain ⟨S', hSS⟩ := hI S hS
    have hS2 : ∀ w, w ∈ Rl V → (w ∈ S ↔ ∀ m, m ∈ (omega : V) → ¬ ∃ z, z ∈ Rl V ∧ jn w z ∈ F ∧ app z k = m) :=
      fun w hw => by
        rw [hS' w hw]
        change (∀ m, m ∈ (omega : V) → ¬ ∃ z, z ∈ Rl V ∧ jn w z ∈ F ∧ app z (app (cstR k) ∅) = m) ↔ _
        rw [app_cstR empty_mem_omega]
    have hG : ∀ {U : Type u} [L.Structure U] [IsZFC U] {k m w : U}, k ∈ (omega : U) → m ∈ (omega : U) →
        w ∈ Rl U → ubDig (jn (ldgI U) (jn (cstR (succ (dbl k))) (cstR (succ (dbl m))))) w =
          jn w (jn (cstR k) (cstR m)) := by
      intro U _ _ k m w hk hm hw
      have hk' := succ_mem_omega (dbl_mem hk)
      have hm' := succ_mem_omega (dbl_mem hm)
      rw [ubDig_jn ldgI_mem (jn_mem (cstR_mem hk') (cstR_mem hm')) hw, ubDig_ldgI hw,
        ubDig_jn (cstR_mem hk') (cstR_mem hm') hw, ubDig_cstR hw hk', ubDig_cstR hw hm', ldDg_const hw hk,
        ldDg_const hw hm]
    have h2 := hSS.seq_iff (F := fun m => jn (ldgI V) (jn (cstR (succ (dbl k))) (cstR (succ (dbl m)))))
      (fun m hm => jn_mem ldgI_mem (jn_mem (cstR_mem (hc hk)) (cstR_mem (hc hm)))) hCC.compl
      (fun w hw => (hS2 w hw).trans (forall_congr' fun m => imp_congr_right fun hm => by
        rw [hG hk hm hw, mem_sdiff, and_iff_right (jn_mem hw (jn_mem (cstR_mem hk) (cstR_mem hm))),
          hC2 w k m hw hk hm])) hx
    by_contra hcon
    push Not at hcon
    have h3 : x ∈ S' := h2.2 fun m hm => by
      have hm' := E.mem_omega_iff.2 hm
      have hk' := E.mem_omega_iff.2 hk
      rw [E.map_jn ldgI_mem (jn_mem (cstR_mem (hc hk)) (cstR_mem (hc hm))), map_ldgI,
        E.map_jn (cstR_mem (hc hk)) (cstR_mem (hc hm)), E.map_cstR, E.map_cstR, E.map_succ, E.map_succ,
        E.map_dbl, E.map_dbl, hG hk' hm' hx, mem_sdiff]
      exact ⟨jn_mem hx (jn_mem (cstR_mem hk') (cstR_mem hm')), hcon _ hm'⟩
    have h4 := hSS.mono hT.compl (fun w hw hwS => mem_sdiff.2 ⟨hw, fun hwT => by
      obtain ⟨z, ⟨hz, h5⟩, -⟩ := hF' w hw ((h1 w hw).1 hwT)
      exact (hS2 w hw).1 hwS _ ((mem_Rl.1 hz).app_mem hk) ⟨z, hz, h5, rfl⟩⟩) h3
    exact (mem_sdiff.1 h4).2 hxD
  obtain ⟨z, hzf, hz'⟩ := exists_fn (R := fun k m => m ∈ (omega : W) ∧ jn x (jn (cstR k) (cstR m)) ∈ C')
    omega hdig
  have hz : z ∈ Rl W := mem_Rl.2 (hzf.isFunc fun k hk => (hz' k hk).1)
  refine ⟨z, hz, ?_⟩
  have hxz := jn_mem hx hz
  -- the set of the `y ⊕ z` such that `z` has the digits of the value of the uniformizing function
  obtain ⟨S, hS, hS'⟩ := ub_exists_UR (n := 0) (c := Fin.elim0) hW (P := fun _ E c =>
    ∀ k, k ∈ (omega : _) → ∃ z, z ∈ Rl _ ∧ jn (evn (c 0)) z ∈ E ∧ app z k = app (odd (c 0)) k) (by prove_ur) hF
    fun i => i.elim0
  simp only [Fin.snoc_zero] at hS'
  obtain ⟨S', hSS⟩ := hI S hS
  have hp : ∀ {k : V}, k ∈ (omega : V) → app (odd (ldgI V)) k ∈ (omega : V) := fun hk =>
    (mem_Rl.1 hI3).app_mem hk
  have hc : ∀ {m : V}, m ∈ (omega : V) → succ (dbl m) ∈ (omega : V) := fun hm => succ_mem_omega (dbl_mem hm)
  have hG : ∀ {U : Type u} [L.Structure U] [IsZFC U] {k w : U}, k ∈ (omega : U) → w ∈ Rl U →
      ubDig (jn (evn (ldgI U)) (jn (cstR (succ (dbl k))) (cstR (app (odd (ldgI U)) k)))) w =
        jn (evn w) (jn (cstR k) (cstR (app (odd w) k))) := by
    intro U _ _ k w hk hw
    have hk' := succ_mem_omega (dbl_mem hk)
    have hm' := (mem_Rl.1 (odd_mem (ldgI_mem (V := U)))).app_mem hk
    rw [ubDig_jn (evn_mem ldgI_mem) (jn_mem (cstR_mem hk') (cstR_mem hm')) hw, he hw,
      ubDig_jn (cstR_mem hk') (cstR_mem hm') hw, ubDig_cstR hw hk', ubDig_cstR hw hm', ldDg_const hw hk,
      ldDg_app hk, ho hw]
  have h2 : jn x z ∈ S' := (hSS.seq_iff (F := fun k =>
      jn (evn (ldgI V)) (jn (cstR (succ (dbl k))) (cstR (app (odd (ldgI V)) k))))
    (fun k hk => jn_mem hI2 (jn_mem (cstR_mem (hc hk)) (cstR_mem (hp hk)))) hCC
    (fun w hw => (hS' w hw).trans (forall_congr' fun k => imp_congr_right fun hk => by
      rw [hG hk hw, hC2 _ _ _ (evn_mem hw) hk ((mem_Rl.1 (odd_mem hw)).app_mem hk)])) hxz).2 fun k hk => by
    have hk' := E.mem_omega_iff.2 hk
    rw [E.map_jn hI2 (jn_mem (cstR_mem (hc hk)) (cstR_mem (hp hk))), E.map_jn (cstR_mem (hc hk))
      (cstR_mem (hp hk)), E.map_cstR, E.map_cstR, E.map_succ, E.map_dbl, E.map_app, E.map_evn, E.map_odd,
      map_ldgI, hG hk' hxz, evn_jn hx hz, odd_jn hx hz]
    exact (hz' _ hk').2
  refine hSS.mono h (fun w hw hwS => ?_) h2
  have h3 := (hS' w hw).1 hwS
  obtain ⟨v, hv, hvF, -⟩ := h3 ∅ empty_mem_omega
  obtain ⟨v', -, hu⟩ := hF' (evn w) (evn_mem hw) ⟨v, hv, hFA _ hvF⟩
  have h4 : v = odd w := Rl_ext hv (odd_mem hw) fun k hk => by
    obtain ⟨t, ht, htF, h5⟩ := h3 k hk
    rw [← h5, (hu v ⟨hv, hvF⟩).trans (hu t ⟨ht, htF⟩).symm]
  have h5 := hFA _ hvF
  rwa [h4, jn_evn_odd hw] at h5

omit [IsZFC W] hI in
/-- The set of the reals `w` such that a real formula holds at values of digit maps at `w`. -/
theorem _root_.Woodin2019.ub_exists_real {A : V} (hA : IsUB A) {n : ℕ} (φ : RF n) {d : Fin n → V}
    (hd : ∀ i, d i ∈ Rl V) :
    ∃ T : V, IsUB T ∧ ∀ w, w ∈ Rl V → (w ∈ T ↔ φ.Real A fun i => ubDig (d i) w) := by
  have h1 : ∀ i : Fin n, URT.{u} fun _ _ (c : Fin (n + 1) → _) => ubDig (c i.castSucc) (c (Fin.last n)) :=
    fun i => by unfold Woodin2019.ubDig Woodin2019.ubId; prove_ur
  have h2 : UR.{u} fun _ E (c : Fin (n + 1) → _) => φ.Real E fun i => ubDig (c i.castSucc) (c (Fin.last n)) :=
    UR.comp (P := fun _ E c => φ.Real E c) ⟨φ, fun _ _ _ _ => Iff.rfl⟩ h1
  obtain ⟨T, hT, h3⟩ := ub_exists_UR hW h2 hA hd
  exact ⟨T, hT, fun w hw => (h3 w hw).trans (by simp only [Fin.snoc_castSucc, Fin.snoc_last])⟩

/-- **The interpretation commutes with real formulas.** Let `A` be universally Baire with the interpretation
`B`, and let `T` be the set of the reals `w` such that the real formula `φ` holds for `A` at the reals
`ubDig d₀ w, …, ubDig d_{n-1} w`. Then the interpretation of `T` is the set of the reals `x` of `W` such that
`φ` holds for `B` at `ubDig d₀ x, …, ubDig d_{n-1} x`. -/
theorem real_iff {A : V} {B : W} (hA : IsUB A) (h : IsInterp E A B) : ∀ {n : ℕ} (φ : RF n) {d : Fin n → V},
    (∀ i, d i ∈ Rl V) → ∀ {T : V} {D : W}, IsInterp E T D →
      (∀ w, w ∈ Rl V → (w ∈ T ↔ φ.Real A fun i => ubDig (d i) w)) → ∀ {x : W}, x ∈ Rl W →
        (x ∈ D ↔ φ.Real B fun i => ubDig (E (d i)) x)
  | _, .falsum, _, _, _, _, hT, h1, x, hx => by
    refine ⟨fun h2 => ?_, fun h2 => h2.elim⟩
    exact (mem_sdiff.1 (hT.mono hT.compl (fun w hw hwT => ((h1 w hw).1 hwT).elim) h2)).2 h2
  | _, .mem i, _, hd, _, _, hT, h1, x, hx => hT.digits_iff (hd i) h h1 hx
  | _, .jn i j k, d, hd, _, _, hT, h1, x, hx => by
    have hjk := jn_mem (hd j) (hd k)
    have key : ∀ {U : Type u} [L.Structure U] [IsZFC U] {a b c w : U}, a ∈ Rl U → b ∈ Rl U → c ∈ Rl U →
        w ∈ Rl U → ((evn (ubDig a w) = ubDig b w ∧ odd (ubDig a w) = ubDig c w) ↔
          ubDig a w = ubDig (SetModel.jn b c) w) := by
      intro U _ _ a b c w ha hb hc hw
      rw [ubDig_jn hb hc hw]
      constructor
      · rintro ⟨h2, h3⟩
        rw [← h2, ← h3, jn_evn_odd (ubDig_mem ha hw)]
      · intro h2
        rw [h2, evn_jn (ubDig_mem hb hw) (ubDig_mem hc hw), odd_jn (ubDig_mem hb hw) (ubDig_mem hc hw)]
        exact ⟨rfl, rfl⟩
    refine (eq_iff hW hI (hd i) hjk hT (fun w hw => (h1 w hw).trans (key (hd i) (hd j) (hd k) hw)) hx).trans ?_
    rw [E.map_jn (hd j) (hd k)]
    exact (key (E.mem_Rl_iff.2 (hd i)) (E.mem_Rl_iff.2 (hd j)) (E.mem_Rl_iff.2 (hd k)) hx).symm
  | _, .sec i j k, d, hd, _, _, hT, h1, x, hx => by
    have hd' : ∀ i, E (d i) ∈ Rl W := fun i => E.mem_Rl_iff.2 (hd i)
    have h0 : (∅ : V) ∈ (omega : V) := empty_mem_omega
    rw [digits_imp_iff hW hI (p := fun _ => app (d k) ∅) (q := fun n => succ (dbl (prl (succ n))))
      (r := fun n => app (d i) (prr (succ n))) (s := app (d j)) (fun _ _ => (mem_Rl.1 (hd k)).app_mem h0)
      (fun n hn => succ_mem_omega (dbl_mem (ld_prl_mem hn)))
      (fun n hn => (mem_Rl.1 (hd i)).app_mem (ld_prr_mem hn))
      (fun n hn => (mem_Rl.1 (hd j)).app_mem hn) hT (fun w hw => (h1 w hw).trans ?_) hx]
    · change _ ↔ ubDig (E (d i)) x = sc (ubDig (E (d j)) x) (app (ubDig (E (d k)) x) ∅)
      rw [ld_sec_iff (ubDig_mem (hd' i) hx) (ubDig_mem (hd' j) hx) (ubDig_mem (hd' k) hx), ← E.map_omega,
        E.forall_mem]
      refine forall_congr' fun n => forall_congr' fun hn => ?_
      rw [E.map_succ, E.map_dbl, E.map_prl, E.map_succ, E.map_app, E.map_app, E.map_app, E.map_prr, E.map_succ,
        E.map_empty, ldDg_app empty_mem_omega, ldDg_const hx (ld_prl_mem (E.mem_omega_iff.2 hn)),
        ldDg_app (ld_prr_mem (E.mem_omega_iff.2 hn)), ldDg_app (E.mem_omega_iff.2 hn)]
    · change ubDig (d i) w = sc (ubDig (d j) w) (app (ubDig (d k) w) ∅) ↔ _
      rw [ld_sec_iff (ubDig_mem (hd i) hw) (ubDig_mem (hd j) hw) (ubDig_mem (hd k) hw)]
      refine forall_congr' fun n => forall_congr' fun hn => ?_
      rw [ldDg_app h0, ldDg_const hw (ld_prl_mem hn), ldDg_app (ld_prr_mem hn), ldDg_app hn]
  | _, .val i j k, d, hd, _, _, hT, h1, x, hx => by
    have hd' : ∀ i, E (d i) ∈ Rl W := fun i => E.mem_Rl_iff.2 (hd i)
    have h0 : (∅ : V) ∈ (omega : V) := empty_mem_omega
    rw [digits_imp_iff hW hI (p := fun _ => app (d j) ∅) (q := fun n => succ (dbl n))
      (r := app (d i)) (s := fun _ => app (d k) ∅) (fun _ _ => (mem_Rl.1 (hd j)).app_mem h0)
      (fun n hn => succ_mem_omega (dbl_mem hn)) (fun n hn => (mem_Rl.1 (hd i)).app_mem hn)
      (fun _ _ => (mem_Rl.1 (hd k)).app_mem h0) hT (fun w hw => (h1 w hw).trans ?_) hx]
    · change _ ↔ app (ubDig (E (d i)) x) (app (ubDig (E (d j)) x) ∅) = app (ubDig (E (d k)) x) ∅
      rw [ld_val_iff (ubDig_mem (hd' j) hx), ← E.map_omega, E.forall_mem]
      refine forall_congr' fun n => forall_congr' fun hn => ?_
      rw [E.map_succ, E.map_dbl, E.map_app, E.map_app, E.map_app, E.map_empty, ldDg_app empty_mem_omega,
        ldDg_const hx (E.mem_omega_iff.2 hn), ldDg_app (E.mem_omega_iff.2 hn), ldDg_app empty_mem_omega]
    · change app (ubDig (d i) w) (app (ubDig (d j) w) ∅) = app (ubDig (d k) w) ∅ ↔ _
      rw [ld_val_iff (ubDig_mem (hd j) hw)]
      refine forall_congr' fun n => forall_congr' fun hn => ?_
      rw [ldDg_app h0, ldDg_const hw hn, ldDg_app hn, ldDg_app h0]
  | _, .suc i j, d, hd, _, _, hT, h1, x, hx => by
    have hd' : ∀ i, E (d i) ∈ Rl W := fun i => E.mem_Rl_iff.2 (hd i)
    have h0 : (∅ : V) ∈ (omega : V) := empty_mem_omega
    rw [digits_imp_iff hW hI (p := fun _ => app (d i) ∅) (q := fun n => succ (dbl n))
      (r := fun _ => app (d j) ∅) (s := fun n => succ (dbl (succ n))) (fun _ _ => (mem_Rl.1 (hd i)).app_mem h0)
      (fun n hn => succ_mem_omega (dbl_mem hn)) (fun _ _ => (mem_Rl.1 (hd j)).app_mem h0)
      (fun n hn => succ_mem_omega (dbl_mem (succ_mem_omega hn))) hT (fun w hw => (h1 w hw).trans ?_) hx]
    · change _ ↔ app (ubDig (E (d j)) x) ∅ = succ (app (ubDig (E (d i)) x) ∅)
      rw [ld_suc_iff (ubDig_mem (hd' i) hx), ← E.map_omega, E.forall_mem]
      refine forall_congr' fun n => forall_congr' fun hn => ?_
      rw [E.map_succ, E.map_dbl, E.map_succ, E.map_dbl, E.map_succ, E.map_app, E.map_app, E.map_empty,
        ldDg_app empty_mem_omega, ldDg_const hx (E.mem_omega_iff.2 hn), ldDg_app empty_mem_omega,
        ldDg_const hx (succ_mem_omega (E.mem_omega_iff.2 hn))]
    · change app (ubDig (d j) w) ∅ = succ (app (ubDig (d i) w) ∅) ↔ _
      rw [ld_suc_iff (ubDig_mem (hd i) hw)]
      refine forall_congr' fun n => forall_congr' fun hn => ?_
      rw [ldDg_app h0, ldDg_const hw hn, ldDg_app h0, ldDg_const hw (succ_mem_omega hn)]
  | _, .imp φ ψ, d, hd, _, _, hT, h1, x, hx => by
    obtain ⟨P, hP, hP'⟩ := ub_exists_real hW hA φ hd
    obtain ⟨Q, hQ, hQ'⟩ := ub_exists_real hW hA ψ hd
    obtain ⟨P', hPP⟩ := hI P hP
    obtain ⟨Q', hQQ⟩ := hI Q hQ
    have h2 := real_iff hA h φ hd hPP hP' hx
    have h3 := real_iff hA h ψ hd hQQ hQ' hx
    change _ ↔ (φ.Real B _ → ψ.Real B _)
    rw [← h2, ← h3]
    constructor
    · exact fun h4 h5 => hT.inter_subset hPP hQQ (fun w hw h6 h7 =>
        (hQ' w hw).2 ((h1 w hw).1 h6 ((hP' w hw).1 h7))) h4 h5
    · intro h4
      by_cases h5 : x ∈ P'
      · exact hQQ.mono hT (fun w hw h6 => (h1 w hw).2 fun _ => (hQ' w hw).1 h6) (h4 h5)
      · exact hPP.compl.mono hT (fun w hw h6 => (h1 w hw).2 fun h7 =>
          ((mem_sdiff.1 h6).2 ((hP' w hw).2 h7)).elim) (mem_sdiff.2 ⟨hx, h5⟩)
  | n, .all φ, d, hd, _, _, hT, h1, x, hx => by
    have hI1 := ldgI_mem (V := V)
    -- the codes of the parameters as functions of `y ⊕ z`
    let d' : Fin (n + 1) → V := Fin.snoc (fun i => ldgComp (d i) (evn (ldgI V))) (odd (ldgI V))
    have hd' : ∀ i, d' i ∈ Rl V := Fin.lastCases (by simpa [d'] using odd_mem hI1) fun i => by
      simpa [d'] using ldgComp_mem (hd i) (evn_mem hI1)
    have key : ∀ {U : Type u} [L.Structure U] [IsZFC U] {e : Fin n → U} {y z : U}, (∀ i, e i ∈ Rl U) →
        y ∈ Rl U → z ∈ Rl U → (fun i => ubDig ((Fin.snoc (fun i => ldgComp (e i) (evn (ldgI U)))
          (odd (ldgI U)) : Fin (n + 1) → U) i) (SetModel.jn y z)) = Fin.snoc (fun i => ubDig (e i) y) z := by
      intro U _ _ e y z he hy hz
      have hyz := jn_mem hy hz
      have hI2 := ldgI_mem (V := U)
      refine funext fun i => Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        rw [← odd_ubDig hI2 hyz, ubDig_ldgI hyz, odd_jn hy hz]
      · simp only [Fin.snoc_castSucc]
        rw [ubDig_ldgComp (he i) (evn_mem hI2) hyz, ← evn_ubDig hI2 hyz, ubDig_ldgI hyz, evn_jn hy hz]
    have hE : (fun i => E (d' i)) = Fin.snoc (fun i => ldgComp (E (d i)) (evn (ldgI W))) (odd (ldgI W)) :=
      funext fun i => Fin.lastCases (by simp [d']) (fun i => by
        simp only [d', Fin.snoc_castSucc]; rw [map_ldgComp E (evn_mem hI1), E.map_evn, map_ldgI]) i
    obtain ⟨P, hP, hP'⟩ := ub_exists_real hW hA φ hd'
    obtain ⟨P', hPP⟩ := hI P hP
    have h2 := exists_iff hW hI hP.compl hPP.compl hT.compl (fun y hy => ?_) hx
    · change _ ↔ ∀ z, z ∈ Rl W → φ.Real B _
      constructor
      · intro h3 z hz
        by_contra h4
        refine (mem_sdiff.1 (h2.2 ⟨z, hz, mem_sdiff.2 ⟨jn_mem hx hz, fun h5 => h4 ?_⟩⟩)).2 h3
        have h6 := (real_iff hA h φ hd' hPP hP' (jn_mem hx hz)).1 h5
        have h7 := key (fun i => E.mem_Rl_iff.2 (hd i)) hx hz
        rw [← hE] at h7
        rwa [h7] at h6
      · intro h3
        by_contra h4
        obtain ⟨z, hz, h5⟩ := h2.1 (mem_sdiff.2 ⟨hx, h4⟩)
        refine (mem_sdiff.1 h5).2 ((real_iff hA h φ hd' hPP hP' (jn_mem hx hz)).2 ?_)
        have h7 := key (fun i => E.mem_Rl_iff.2 (hd i)) hx hz
        rw [← hE] at h7
        rw [h7]
        exact h3 z hz
    · rw [mem_sdiff, and_iff_right hy, h1 y hy]
      change (¬ ∀ z, z ∈ Rl V → φ.Real A _) ↔ _
      push Not
      refine exists_congr fun z => and_congr_right fun hz => ?_
      rw [mem_sdiff, and_iff_right (jn_mem hy hz), hP' _ (jn_mem hy hz), key hd hy hz]

omit hW hI in
/-- A real of `V` belongs to `A` if and only if it belongs to the interpretation of `A`. -/
theorem mem_iff {A w : V} {B : W} (h : IsInterp E A B) : E w ∈ B ↔ w ∈ A := by
  obtain ⟨lam, S, T, -, hS, -, rfl, -, -, rfl⟩ := h
  exact E.mem_proj_iff hS

/-- **The reals with a universally Baire set.** If `B` is the interpretation of `A`, then `(ℝ, A)` is an
elementary substructure of `(ℝ_W, B)` for the real formulas. -/
theorem real_elem {A : V} {B : W} (hA : IsUB A) (h : IsInterp E A B) {n : ℕ} (φ : RF n) {c : Fin n → V}
    (hc : ∀ i, c i ∈ Rl V) : φ.Real B (fun i => E (c i)) ↔ φ.Real A c := by
  have hd : ∀ i, ldgK (c i) ∈ Rl V := fun i => ldgK_mem (hc i)
  obtain ⟨T, hT, hT'⟩ := ub_exists_real hW hA φ hd
  obtain ⟨D, hD⟩ := hI T hT
  have h0 := ldgI_mem (V := V)
  have h1 := hT' _ h0
  have h2 := real_iff hW hI hA h φ hd hD hT' (E.mem_Rl_iff.2 h0)
  rw [show (fun i => ubDig (ldgK (c i)) (ldgI V)) = c from funext fun i => ubDig_ldgK (hc i) h0] at h1
  rw [show (fun i => ubDig (E (ldgK (c i))) (E (ldgI V))) = fun i => E (c i) from funext fun i => by
    rw [map_ldgK, ubDig_ldgK (E.mem_Rl_iff.2 (hc i)) (E.mem_Rl_iff.2 h0)] ] at h2
  rw [← h1, ← h2]
  exact hD.mem_iff

end IsInterp

end Digits

end Woodin2019
