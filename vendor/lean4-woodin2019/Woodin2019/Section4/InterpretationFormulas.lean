module

public import DerivedModel.Basic.SigmaOne
public import Woodin2019.Section4.InterpretationGeneric
public import Woodin2019.Section4.InterpretationMaps
public import Woodin2019.Section4.ProjectiveWoodin
public import Woodin2019.Section6.VopenkaCardinals

/-!
# The interpretation and the formulas over `V_{ω+1}` (Section 4)

Suppose that there is a proper class of Woodin cardinals, and let `V[G] ⊆ V[H]` be generic extensions of `V`.
For universally Baire sets `A_1, …, A_n` of `V[G]`, the structures `(V_{ω+1}, ∈, A_1, …, A_n)` of `V[G]` and
`(V_{ω+1}, ∈, (A_1)_H, …, (A_n)_H)` of `V[H]` satisfy the same formulas with parameters in the set `V_{ω+1}` of
`V[G]`. The formulas may be external (`interp_rIn_iff_ext`), or elements of the set `V_ω`
(`interp_isElemSubP_ext`, `interp_isElemSubP_join_ext`). The statements for real formulas are in
`InterpretationReal.lean` and `InterpretationGeneric.lean`.

The proof finds the value (`IsItp`) of the sets that occur: the value of an element `x` of `V_{ω+1}` is `x`, the
value of `V_{ω+1}` is the set `V_{ω+1}` of the larger universe, and the value of `A` is its interpretation.
Satisfaction is an absolute relation, and so it is preserved (`IsItp.d1_iff`).

* `S1T.natRec`, `S1T.hfe`: recursion on the natural numbers and the enumeration of the hereditarily finite sets
  have `Σ₁` graphs.
* `ldHr`, `ldSq`: codes of subsets of `V_ω` by reals, and of finite sequences of such sets.
* `isItp_interp`, `isItp_Rl`, `isItp_real`, `isItp_V1`, `isItp_FinSeq`, `isItp_Vs_succ_omega`: the values.
* `IsItp.rIn_iff`, `IsItp.satP_iff`, `IsItp.isElemSubP`: preservation of the formulas over a set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace SetModel

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.ite ?_ ?_ ?_)

theorem S1T.natRec {H : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A} (hf : S1T f)
    (hH : S1T fun A (c : Fin (n + 2) → A) =>
      H A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) (hg : S1T g) :
    S1T fun A c => natRec (f A c) (H A c) (g A c) := by
  unfold SetModel.natRec
  have hf' := hf.comp_init.comp_init
  refine .recV (.ite (by prove_s1) hf' ?_) hg
  exact hH.closed₂ (fun i => i.castSucc.castSucc) (by prove_s1) (by prove_s1)

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.natRec ?_ ?_ ?_)

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.dbl ?_)

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.pr ?_ ?_)

theorem S1T.hfe (hf : S1T f) : S1T fun A c => hfe (f A c) := by
  have h : S1T fun A c => SetModel.recV (fun n g =>
      SetModel.sep (SetModel.ran g ∪ SetModel.sUnion (SetModel.ran g)) fun x =>
        ∃ m, m ∈ (SetModel.omega : A) ∧ ∃ k, k ∈ (SetModel.omega : A) ∧ n = SetModel.pr m k ∧
        (x = SetModel.app g m ∨ x ∈ SetModel.app g k)) (f A c) := by prove_s1
  refine h.congr fun A c => ?_
  unfold SetModel.hfe
  congr 1
  funext n g
  congr 1
  funext x
  exact propext ⟨fun ⟨m, k, hm, hk, h⟩ => ⟨m, hm, k, hk, h⟩, fun ⟨m, hm, k, hk, h⟩ => ⟨m, k, hm, hk, h⟩⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.hfe ?_)

end SetModel

namespace Woodin2019

/-! ### Codes of the elements of `V_{ω+1}` by reals -/

section Hr

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set of the hereditarily finite sets whose number is a zero of the real `y`. -/
noncomputable def ldHr (y : V) : V := sep (Vs omega) fun z => ∃ n, n ∈ (omega : V) ∧ z = hfe n ∧ app y n = ∅

@[defn] protected theorem DT.ldHr {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ldHr (f c) := by
  unfold Woodin2019.ldHr; prove_def

theorem _root_.SetModel.S1T.ldHr {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) :
    S1T fun A c => ldHr (f A c) := by
  have hf' := hf.comp_init.comp_init
  unfold Woodin2019.ldHr; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.ldHr ?_)

theorem ldHr_mem (y : V) : ldHr y ∈ Vs (succ omega : V) := by
  rw [Vs_succ isOrd_omega, mem_power]; exact fun z hz => ((mem_sep).1 hz).1

theorem exists_ldHr {x : V} (hx : x ∈ Vs (succ omega : V)) : ∃ y, y ∈ Rl V ∧ ldHr y = x := by
  classical
  rw [Vs_succ isOrd_omega, mem_power] at hx
  have h1 : IsFunc (lam omega fun n => if hfe n ∈ x then ∅ else succ ∅) (omega : V) omega :=
    (isFn_lam _).isFunc fun n hn => by
      rw [app_lam hn]; split
      · exact empty_mem_omega
      · exact succ_mem_omega empty_mem_omega
  refine ⟨_, mem_Rl.2 h1, SetModel.ext fun z => ?_⟩
  rw [ldHr, mem_sep]
  constructor
  · rintro ⟨-, n, hn, rfl, h2⟩
    rw [app_lam hn] at h2
    by_contra h3
    rw [ite_eq_right h3] at h2
    exact succ_ne_empty _ h2
  · intro hz
    obtain ⟨n, hn, rfl⟩ := exists_hfe (hx z hz)
    exact ⟨hx _ hz, n, hn, rfl, by rw [app_lam hn, ite_eq_left hz]⟩

theorem ld_repl_ldHr : repl (Rl V) ldHr = Vs (succ omega) := SetModel.ext fun x => by
  rw [mem_repl]
  exact ⟨fun ⟨y, _, h⟩ => h ▸ ldHr_mem y, fun hx => let ⟨y, hy, h⟩ := exists_ldHr hx; ⟨y, hy, h.symm⟩⟩

/-- A finite sequence of subsets of `V_ω` is given by its length and by one subset of `V_ω`. -/
noncomputable def ldSq (k t : V) : V := lam k fun i => sep (Vs omega) fun z => opair i z ∈ t

theorem exists_ldSq {s : V} (hs : s ∈ FinSeq (Vs (succ omega) : V)) :
    ∃ k t, k ∈ (omega : V) ∧ t ∈ Vs (succ omega : V) ∧ ldSq k t = s := by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  have hval : ∀ i, i ∈ k → app s i ⊆ Vs omega := fun i hi => by
    have := hs.app_mem hi
    rwa [Vs_succ isOrd_omega, mem_power] at this
  refine ⟨k, sep (Vs omega) fun p => ∃ i z, i ∈ k ∧ z ∈ app s i ∧ p = opair i z, hk, ?_, ?_⟩
  · rw [Vs_succ isOrd_omega, mem_power]; exact fun z hz => ((mem_sep).1 hz).1
  · refine ((isFn_lam _).isFunc fun i hi => ?_ : IsFunc _ k (Vs (succ omega))).ext hs fun i hi => ?_
    · rw [app_lam hi, Vs_succ isOrd_omega, mem_power]; exact fun z hz => ((mem_sep).1 hz).1
    · rw [app_lam hi]
      refine SetModel.ext fun z => ?_
      rw [mem_sep, mem_sep]
      constructor
      · rintro ⟨-, -, i', z', -, hz', h⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h
        exact hz'
      · intro hz
        have h1 := hval i hi z hz
        have h2 : i ∈ Vs (omega : V) := ord_mem_Vs isLim_omega (isOrd_omega.1 _ hk _ hi)
        exact ⟨h1, opair_mem_Vs isLim_omega h2 h1, i, z, hi, hz, rfl⟩

theorem _root_.SetModel.S1T.ldSq {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f)
    (hg : S1T g) : S1T fun A c => ldSq (f A c) (g A c) := by
  have hg' := hg.comp_init.comp_init
  unfold Woodin2019.ldSq; prove_s1

theorem s1T_num {n : ℕ} : ∀ k : ℕ, S1T fun (A : ZModel.{u}) (_ : Fin n → A) => (num k : A)
  | 0 => .empty
  | k + 1 => .succ (s1T_num k)

theorem _root_.SetModel.D1.exists_fin {n k : ℕ} {P : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → Prop}
    (h : ∀ i, D1 (P i)) : D1 fun A c => ∃ i, P i A c := by
  induction k with
  | zero => exact (D1.not (.eq .empty .empty)).congr fun A c => by simp
  | succ k ih => exact ((h 0).or (ih fun i => h i.succ)).congr fun A c => Fin.exists_fin_succ

theorem _root_.SetModel.DP.exists_fin {n k : ℕ} {P : Fin k → (Fin n → V) → Prop} (h : ∀ i, DP (P i)) :
    DP fun c => ∃ i, P i c := by
  induction k with
  | zero => exact (by prove_def : DP fun _ : Fin n → V => (∅ : V) ∈ (∅ : V)).congr fun c => by simp
  | succ k ih => exact ((h 0).or (ih fun i => h i.succ)).congr fun c => Fin.exists_fin_succ

/-- The join of finitely many sets of reals: the set of the reals `mk i x` with `x ∈ A i`. -/
noncomputable def ldJoin {n : ℕ} (A : Fin n → V) : V :=
  sep (Rl V) fun y => ∃ i : Fin n, tg y = num i ∧ odd y ∈ A i

theorem mk_mem_ldJoin {n : ℕ} {A : Fin n → V} {i : Fin n} {x : V} (hx : x ∈ Rl V) :
    mk (num i) x ∈ ldJoin A ↔ x ∈ A i := by
  rw [ldJoin, mem_sep (.exists_fin fun i => by prove_def),
    and_iff_right (mk_mem (num_mem_omega _) hx), tg_mk (num_mem_omega _) hx,
    odd_mk (num_mem_omega _) hx]
  refine ⟨fun ⟨j, h1, h2⟩ => ?_, fun h => ⟨i, rfl, h⟩⟩
  rwa [Fin.ext (num_inj h1)]

/-- The universally Baire sets are elements of `L_Θ(Γ^∞, ℝ)`. -/
theorem IsUB.mem_lTh {A : V} (hA : IsUB A) : A ∈ LTh V :=
  let ⟨_, hT, hAT⟩ := ld_exists_small hA.1
  hT.mem_lTh hA (hT.1.of_opair_mem hAT).1

end Hr

/-! ### Values of the elements of `V_{ω+1}` -/

section Values

variable {V W : Type u} [L.Structure V] [L.Structure W] [IsZFC V] [IsZFC W] {E : EndEmb V W}
  (hW : ManyWoodin V) (hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A))

include hW hI

/-- The value of a set that is given by an absolute function from sets that are their own values. -/
theorem IsItp.s1t_emb {n : ℕ} {g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hg : S1T g) {c : Fin n → V}
    (h : ∀ i, IsItp E (c i) (E (c i))) : IsItp E (g ⟨V⟩ c) (E (g ⟨V⟩ c)) := by
  rw [hg.map_endEmb E c]; exact IsItp.s1t hW hI hg h

/-- The value of a universally Baire set is its interpretation. -/
theorem isItp_interp {A : V} (hA : IsUB A) : IsItp E A (interp E A) := by
  obtain ⟨y, E₀, N, f, N', f', r, hE₀, h, h', hr, hrA, rfl⟩ := exists_isItp hW hI (IsUB.mem_lTh hA)
  rw [← h.interp_app_eq hW hI hE₀ h' hr hA hrA]
  exact ⟨E₀, N, f, N', f', r, hE₀, h, h', hr, hrA, rfl⟩

theorem isItp_Rl : IsItp E (Rl V) (Rl W) := by
  have h := isItp_interp hW hI (ld_isUB_Rl (V := V))
  rwa [ld_interp_Rl hW hI] at h

theorem isItp_real {r : V} (hr : r ∈ Rl V) : IsItp E r (E r) := by
  obtain ⟨E₀, N, f, N', f', -, hE₀, h, h', -, -, -⟩ := isItp_interp hW hI (isUB_empty (V := V))
  refine ⟨E₀, N, f, N', f', crl r, hE₀, h, h', crl_mem hr, h.rl r hr, ?_⟩
  rw [ld_map_crl hr, h'.rl _ (E.mem_Rl_iff.2 hr)]

theorem isItp_omega : IsItp E (omega : V) omega :=
  IsItp.s1t hW hI (g := fun A _ => (omega : A)) .omega (c := Fin.elim0) (c' := Fin.elim0) fun i => i.elim0

theorem isItp_nat {n : V} (hn : n ∈ (omega : V)) : IsItp E n (E n) := by
  have h := IsItp.s1t_emb hW hI (g := fun A c => app (c 0) ∅) (by prove_s1) (c := ![cstR n]) fun i => by
    fin_cases i; exact isItp_real hW hI (cstR_mem hn)
  have h1 : app (![cstR n] 0) ∅ = n := app_cstR empty_mem_omega
  rwa [h1] at h

/-- The value of a hereditarily finite set `x` is `x`. -/
theorem isItp_Vs_omega {x : V} (hx : x ∈ Vs (omega : V)) : IsItp E x (E x) := by
  obtain ⟨n, hn, rfl⟩ := exists_hfe hx
  exact IsItp.s1t_emb hW hI (g := fun A c => hfe (c 0)) (by prove_s1) (c := ![n]) fun i => by
    fin_cases i; exact isItp_nat hW hI hn

/-- The value of an element `x` of `V_{ω+1}` is `x`. -/
theorem isItp_V1 {x : V} (hx : x ∈ Vs (succ omega : V)) : IsItp E x (E x) := by
  obtain ⟨y, hy, rfl⟩ := exists_ldHr hx
  exact IsItp.s1t_emb hW hI (g := fun A c => ldHr (c 0)) (by prove_s1) (c := ![y]) fun i => by
    fin_cases i; exact isItp_real hW hI hy

/-- The value of a finite sequence `s` of elements of `V_{ω+1}` is `s`. -/
theorem isItp_FinSeq {s : V} (hs : s ∈ FinSeq (Vs (succ omega : V))) : IsItp E s (E s) := by
  obtain ⟨k, t, hk, ht, rfl⟩ := exists_ldSq hs
  exact IsItp.s1t_emb hW hI (g := fun A c => ldSq (c 0) (c 1)) (.ldSq (.var 0) (.var 1)) (c := ![k, t])
    fun i => by
      fin_cases i
      · exact isItp_nat hW hI hk
      · exact isItp_V1 hW hI ht

/-- The value of `V_{ω+1}` is the set `V_{ω+1}` of `W`. -/
theorem isItp_Vs_succ_omega : IsItp E (Vs (succ omega : V)) (Vs (succ omega : W)) := by
  rw [← ld_repl_ldHr, ← ld_repl_ldHr]
  exact IsItp.s1t hW hI (g := fun A c => repl (c 0) ldHr) (by prove_s1) (c := ![Rl V]) (c' := ![Rl W])
    fun i => by fin_cases i; exact isItp_Rl hW hI

/-- **The formulas with quantifiers over a set are preserved.** Let `M'` be the value of `M`. The formula `φ`
with quantifiers over `M` is true of the `c(i)` exactly if `φ` with quantifiers over `M'` is true of their
values. The parameters need not be elements of `M`: if `c(i) ⊆ M`, then `x ∈ c(i)` is a predicate on `M`. -/
theorem IsItp.rIn_iff {M : V} {M' : W} (hM : IsItp E M M') {n : ℕ} (φ : L.BoundedFormula Empty n)
    {c : Fin n → V} {c' : Fin n → W} (h : ∀ i, IsItp E (c i) (c' i)) : RIn M' φ c' ↔ RIn M φ c := by
  have h1 := IsItp.d1_iff hW hI
    (P := fun A (d : Fin (n + 1) → A) => RIn (d (Fin.last n)) φ fun i => d i.castSucc)
    (.rIn φ (.var _) fun i => .var _) (c := Fin.snoc c M) (c' := Fin.snoc c' M')
    (Fin.lastCases (by simpa using hM) fun i => by simpa using h i)
  simpa using h1

/-- **The formulas over `V_{ω+1}` with universally Baire predicates.** The structures
`(V_{ω+1}, ∈, A_1, …, A_n)` of `V` and `(V_{ω+1}, ∈, (A_1)_W, …, (A_n)_W)` of `W` satisfy the same formulas with
parameters in the set `V_{ω+1}` of `V`. The variables of `φ` with the numbers `i < n` stand for the
predicates. -/
theorem interp_rIn_iff {n m : ℕ} (φ : L.BoundedFormula Empty (n + m)) {A : Fin n → V} (hA : ∀ i, IsUB (A i))
    {b : Fin m → V} (hb : ∀ i, b i ∈ Vs (succ omega : V)) :
    RIn (Vs (succ omega)) φ (Fin.append (fun i => interp E (A i)) fun i => E (b i)) ↔
      RIn (Vs (succ omega)) φ (Fin.append A b) :=
  (isItp_Vs_succ_omega hW hI).rIn_iff hW hI φ (Fin.addCases
    (fun i => by simpa using isItp_interp hW hI (hA i)) fun i => by simpa using isItp_V1 hW hI (hb i))

/-- Satisfaction in a structure with a predicate is preserved. -/
theorem IsItp.satP_iff {M P s c : V} {M' P' s' c' : W} (hM : IsItp E M M') (hP : IsItp E P P')
    (hs : IsItp E s s') (hc : IsItp E c c') : s' ∈ SatP M' P' c' ↔ s ∈ SatP M P c :=
  IsItp.d1_iff hW hI (P := fun A c => c 0 ∈ SatP (c 1) (c 2) (c 3)) (by prove_s1) (c := ![s, M, P, c])
    (c' := ![s', M', P', c']) fun i => by fin_cases i <;> assumption

/-- **The interpretation is elementary.** Let `P'` be the value of the subset `P` of `V_{ω+1}`. Then the
structure `(V_{ω+1}, ∈, P)` of `V` is an elementary submodel of the structure `(V_{ω+1}, ∈, P')` of `W`. -/
theorem IsItp.isElemSubP {P : V} {P' : W} (hP : IsItp E P P') (hPV : P ⊆ Vs (succ omega : V)) :
    IsElemSubP (E (Vs (succ omega))) (Vs (succ omega)) P' := by
  have h1 : E (Vs (succ omega : V)) ∩ P' = E P := SetModel.ext fun z => by
    rw [mem_inter]
    have key : ∀ x, x ∈ Vs (succ omega : V) → (E x ∈ P' ↔ x ∈ P) := fun x hx =>
      IsItp.d1_iff hW hI (P := fun A c => c 0 ∈ c 1) (by prove_s1) (c := ![x, P]) (c' := ![E x, P'])
        fun i => by fin_cases i; exacts [isItp_V1 hW hI hx, hP]
    constructor
    · rintro ⟨hz, hz'⟩
      obtain ⟨x, hx, rfl⟩ := E.mem_map.1 hz
      exact E.mem_iff.2 ((key x hx).1 hz')
    · intro hz
      obtain ⟨x, hx, rfl⟩ := E.mem_map.1 hz
      exact ⟨E.mem_iff.2 (hPV x hx), (key x (hPV x hx)).2 hx⟩
  refine ⟨pr_map_subset E, fun c hc s hs => ?_⟩
  rw [← E.map_Vs_omega] at hc
  rw [← E.map_FinSeq] at hs
  obtain ⟨c, hc', rfl⟩ := E.mem_map.1 hc
  obtain ⟨s, hs', rfl⟩ := E.mem_map.1 hs
  have h2 := S1T.map_endEmb (f := fun A (c : Fin 3 → A) => SatP (c 0) (c 1) (c 2)) (by prove_s1) E
    ![Vs (succ omega), P, c]
  have h3 : E (SatP (Vs (succ omega)) P c) = SatP (E (Vs (succ omega))) (E P) (E c) := h2
  rw [h1, ← h3, E.mem_iff, (isItp_Vs_succ_omega hW hI).satP_iff hW hI hP (isItp_FinSeq hW hI hs')
    (isItp_Vs_omega hW hI hc')]

/-- For a universally Baire set `A`, the structure `(V_{ω+1}, ∈, A)` of `V` is an elementary submodel of the
structure `(V_{ω+1}, ∈, A_W)` of `W`. -/
theorem interp_isElemSubP {A : V} (hA : IsUB A) :
    IsElemSubP (E (Vs (succ omega))) (Vs (succ omega)) (interp E A) :=
  (isItp_interp hW hI hA).isElemSubP hW hI fun x hx => by
    rw [Vs_succ isOrd_omega, mem_power]; exact Rl_subset_Vs_omega (hA.1 x hx)

/-- For universally Baire sets `A_i`, let `B` be the set of the reals `mk i x` with `x ∈ A_i`, and let `B'` be
the same set for the interpretations of the `A_i`. Then `(V_{ω+1}, ∈, B)` in `V` is an elementary submodel of
`(V_{ω+1}, ∈, B')` in `W`. -/
theorem interp_isElemSubP_join {n : ℕ} {A : Fin n → V} (hA : ∀ i, IsUB (A i)) :
    IsElemSubP (E (Vs (succ omega))) (Vs (succ omega)) (ldJoin fun i => interp E (A i)) := by
  have hg : S1T fun (A : ZModel.{u}) (c : Fin (n + 1) → A) => sep (c (Fin.last n)) fun y =>
      ∃ i : Fin n, app y ∅ = num i ∧ odd y ∈ c i.castSucc :=
    .sep (.var _) (.exists_fin fun i => .and (.eq (.app (.var _) .empty) (s1T_num _))
      (.mem (.odd (.var _)) (.var _)))
  have h := IsItp.s1t hW hI hg (c := Fin.snoc A (Rl V)) (c' := Fin.snoc (fun i => interp E (A i)) (Rl W))
    (Fin.lastCases (by simpa using isItp_Rl hW hI) fun i => by simpa using isItp_interp hW hI (hA i))
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
  refine IsItp.isElemSubP hW hI h fun x hx => ?_
  rw [Vs_succ isOrd_omega, mem_power]
  exact Rl_subset_Vs_omega ((mem_sep (.exists_fin fun i => by prove_def)).1 hx).1

end Values

/-! ### Generic extensions -/

section Generic

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- A universally Baire set has an interpretation in each generic extension, and it is universally Baire. -/
theorem ld_exists_interp_chk {ℙ : ForcingNotion V} (G : Generic ℙ) {A : V} (hA : IsUB A) :
    IsInterp G.chkEmb A (interp G.chkEmb A) ∧ IsUB (interp G.chkEmb A) := by
  obtain ⟨h, -, h1⟩ := remark4_1 hA G
  have h2 : IsInterp G.chkEmb A (interp G.chkEmb A) := by rw [interp, dite_eq_left h]; exact h.choose_spec
  exact ⟨h2, h1 _ h2⟩

variable (hW : ManyWoodin V) {ℙ ℙ' : ForcingNotion V} (G : Generic ℙ) (H : Generic ℙ')
  (E : EndEmb G.Ext H.Ext) (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x)

include hW

/-- **Formulas over `V_{ω+1}` in generic extensions.** Suppose that there is a proper class of Woodin cardinals.
The structures `(V_{ω+1}, ∈, A_1, …, A_n)` of `V` and `(V_{ω+1}, ∈, (A_1)_G, …, (A_n)_G)` of `V[G]` satisfy the
same formulas with parameters in `V_{ω+1}`, for universally Baire sets `A_i`. -/
theorem interp_rIn_iff_chk {n m : ℕ} (φ : L.BoundedFormula Empty (n + m)) {A : Fin n → V}
    (hA : ∀ i, IsUB (A i)) {b : Fin m → V} (hb : ∀ i, b i ∈ Vs (succ omega : V)) :
    RIn (Vs (succ omega)) φ (Fin.append (fun i => interp G.chkEmb (A i)) fun i => G.chkEmb (b i)) ↔
      RIn (Vs (succ omega)) φ (Fin.append A b) :=
  interp_rIn_iff hW (fun _ => ld_exists_interp_chk G) φ hA hb

/-- For a universally Baire set `A`, the structure `(V_{ω+1}, ∈, A)` of `V` is an elementary submodel of the
structure `(V_{ω+1}, ∈, A_G)` of `V[G]`, if there is a proper class of Woodin cardinals. -/
theorem interp_isElemSubP_chk {A : V} (hA : IsUB A) :
    IsElemSubP (G.chkEmb (Vs (succ omega))) (Vs (succ omega)) (interp G.chkEmb A) :=
  interp_isElemSubP hW (fun _ => ld_exists_interp_chk G) hA

include hE

/-- **Formulas over `V_{ω+1}` in larger generic extensions.** Suppose that there is a proper class of Woodin
cardinals, and let `V[G] ⊆ V[H]` be generic extensions of `V`. The structures `(V_{ω+1}, ∈, A_1, …, A_n)` of
`V[G]` and `(V_{ω+1}, ∈, (A_1)_H, …, (A_n)_H)` of `V[H]` satisfy the same formulas with parameters in the set
`V_{ω+1}` of `V[G]`, for universally Baire sets `A_i` of `V[G]`. -/
theorem interp_rIn_iff_ext {n m : ℕ} (φ : L.BoundedFormula Empty (n + m)) {A : Fin n → G.Ext}
    (hA : ∀ i, IsUB (A i)) {b : Fin m → G.Ext} (hb : ∀ i, b i ∈ Vs (succ omega : G.Ext)) :
    RIn (Vs (succ omega)) φ (Fin.append (fun i => interp E (A i)) fun i => E (b i)) ↔
      RIn (Vs (succ omega)) φ (Fin.append A b) :=
  interp_rIn_iff (ld_manyWoodin_ext hW G) (fun _ => ld_exists_interp_ext G H E hE) φ hA hb

/-- For a universally Baire set `A` of `V[G] ⊆ V[H]`, the structure `(V_{ω+1}, ∈, A)` of `V[G]` is an elementary
submodel of the structure `(V_{ω+1}, ∈, A_H)` of `V[H]`, if there is a proper class of Woodin cardinals. -/
theorem interp_isElemSubP_ext {A : G.Ext} (hA : IsUB A) :
    IsElemSubP (E (Vs (succ omega))) (Vs (succ omega)) (interp E A) :=
  interp_isElemSubP (ld_manyWoodin_ext hW G) (fun _ => ld_exists_interp_ext G H E hE) hA

/-- `interp_isElemSubP_ext` for the join of finitely many universally Baire predicates. -/
theorem interp_isElemSubP_join_ext {n : ℕ} {A : Fin n → G.Ext} (hA : ∀ i, IsUB (A i)) :
    IsElemSubP (E (Vs (succ omega))) (Vs (succ omega)) (ldJoin fun i => interp E (A i)) :=
  interp_isElemSubP_join (ld_manyWoodin_ext hW G) (fun _ => ld_exists_interp_ext G H E hE) hA

end Generic

end Woodin2019
