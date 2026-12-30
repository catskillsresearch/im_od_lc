module

public import SetModel.OrdinalDefinability.InL
public import SetModel.Determinacy.RealCodes
public import SetModel.UniversallyBaire.Semiscales

/-!
# Hulls of sets of reals and ordinals (Section 4)

Let `M` be a model of ZF in which every set is definable from an ordinal and a set of reals, and let `C` be a class
of ordinals of `M`, which need not be definable in `M`. Suppose that for every operation on the ordinals that is
definable in `M` there are arbitrarily large elements of `C` that are closed under the operation.

* `se_jn`: the join of two sets of reals.
* `se_mg`: the disjoint union of two functions.
* `Se_Hull C`: the class of the sets that are definable in some `(V_θ, ∈)` of `M`, for `θ ∈ C`, from a set of reals
  and a finite sequence of elements of `C`, by a formula of `M`.
* `Se_Hull.of_ut`: the class is closed under the functions that are given by one formula in all models of ZF.
* `Se_Hull.rc_iff`: the class is an elementary submodel of `M`.
* `se_ods_of_inL`: the model `L(ℝ, P(ℝ))` has the property that is assumed of `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {n : ℕ}

/-! ### The join of two sets of reals -/

section Join

variable {V : Type u} [L.Structure V] [IsZF V] {a b : V}

/-- The join of two sets of reals. -/
noncomputable def se_jn (a b : V) : V :=
  sep (Rl V) fun y => (tg y = ∅ ∧ odd y ∈ a) ∨ (tg y = succ ∅ ∧ odd y ∈ b)

/-- The first component of a join. -/
noncomputable def se_jl (c : V) : V := sep (Rl V) fun x => mk ∅ x ∈ c

/-- The second component of a join. -/
noncomputable def se_jr (c : V) : V := sep (Rl V) fun x => mk (succ ∅) x ∈ c

@[defnu] theorem se_ut_jn {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => se_jn (f A c) (g A c) := by unfold Woodin2019.se_jn; prove_up

@[defnu] theorem se_ut_jl {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => se_jl (f A c) := by unfold Woodin2019.se_jl; prove_up

@[defnu] theorem se_ut_jr {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => se_jr (f A c) := by unfold Woodin2019.se_jr; prove_up

theorem se_jn_subset (a b : V) : se_jn a b ⊆ Rl V := fun _ hx => ((mem_sep).1 hx).1

theorem se_succ_ne : (succ ∅ : V) ≠ ∅ := fun h => notMem_empty ∅ (h ▸ mem_succ.2 (.inr rfl))

theorem se_jl_jn (ha : a ⊆ Rl V) : se_jl (se_jn a b) = a := SetModel.ext fun x => by
  have h0 := empty_mem_omega (V := V)
  rw [se_jl, mem_sep]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ := (mem_sep).1 h
    · rwa [odd_mk h0 hx] at h
    · rw [tg_mk h0 hx] at h; exact absurd h.symm se_succ_ne
  · intro hx
    exact ⟨ha x hx, (mem_sep).2 ⟨mk_mem h0 (ha x hx), .inl ⟨tg_mk h0 (ha x hx), by
      rwa [odd_mk h0 (ha x hx)]⟩⟩⟩

theorem se_jr_jn (hb : b ⊆ Rl V) : se_jr (se_jn a b) = b := SetModel.ext fun x => by
  have h0 := succ_mem_omega (empty_mem_omega (V := V))
  rw [se_jr, mem_sep]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ := (mem_sep).1 h
    · rw [tg_mk h0 hx] at h; exact absurd h se_succ_ne
    · rwa [odd_mk h0 hx] at h
  · intro hx
    exact ⟨hb x hx, (mem_sep).2 ⟨mk_mem h0 (hb x hx), .inr ⟨tg_mk h0 (hb x hx), by
      rwa [odd_mk h0 (hb x hx)]⟩⟩⟩

theorem se_sUnion_single (z : V) : sUnion (upair z z) = z := SetModel.ext fun x => by simp [mem_sUnion]

end Join

/-! ### The disjoint union of two functions -/

section Merge

variable {V : Type u} [L.Structure V] [IsZF V] {s t k l : V}

/-- The disjoint union of two functions. -/
noncomputable def se_mg (s t : V) : V :=
  repl s (fun z => opair (opair ∅ (pfst z)) (psnd z)) ∪ repl t fun z => opair (opair (succ ∅) (pfst z)) (psnd z)

/-- The function `x ↦ u(e, x)`. -/
noncomputable def se_ml (e u : V) : V :=
  sep (prod (sUnion (sUnion (dom u))) (ran u)) fun z => opair (opair e (pfst z)) (psnd z) ∈ u

@[defnu] theorem se_ut_mg {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => se_mg (f A c) (g A c) := by unfold Woodin2019.se_mg; prove_up

@[defnu] theorem se_ut_ml {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => se_ml (f A c) (g A c) := by unfold Woodin2019.se_ml; prove_up

theorem se_mem_ml {e u x y : V} : opair x y ∈ se_ml e u ↔ opair (opair e x) y ∈ u := by
  rw [se_ml, mem_sep, pfst_opair, psnd_opair, and_iff_right_iff_imp]
  exact fun h => opair_mem_prod.2 ⟨mem_sUnion_sUnion_right (mem_dom.2 ⟨y, h⟩), mem_ran.2 ⟨_, h⟩⟩

theorem se_ml_subset {e u z : V} (hz : z ∈ se_ml e u) : ∃ x y, z = opair x y := by
  obtain ⟨x, y, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
  exact ⟨x, y, rfl⟩

variable (hs : IsFn s k) (ht : IsFn t l)

include hs ht

theorem se_mem_mg {e x y : V} : opair (opair e x) y ∈ se_mg s t ↔
    (e = ∅ ∧ opair x y ∈ s) ∨ (e = succ ∅ ∧ opair x y ∈ t) := by
  have key : ∀ {s k : V} (d : V), IsFn s k → (opair (opair e x) y ∈
      repl s (fun z => opair (opair d (pfst z)) (psnd z)) ↔ e = d ∧ opair x y ∈ s) := fun {s k} d hs => by
    rw [mem_repl]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (hs.1 z hz)
      rw [pfst_opair, psnd_opair] at h
      obtain ⟨h1, rfl⟩ := opair_inj.1 h
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
      exact ⟨rfl, hz⟩
    · rintro ⟨rfl, h⟩
      exact ⟨_, h, by rw [pfst_opair, psnd_opair]⟩
  rw [se_mg, mem_union, key ∅ hs, key (succ ∅) ht]

theorem se_ml_mg_left : se_ml ∅ (se_mg s t) = s := SetModel.ext fun z => by
  constructor
  · intro hz
    obtain ⟨x, y, rfl⟩ := se_ml_subset hz
    rw [se_mem_ml, se_mem_mg hs ht] at hz
    exact hz.elim (fun h => h.2) fun h => absurd h.1.symm se_succ_ne
  · intro hz
    obtain ⟨x, y, -, -, rfl⟩ := mem_prod.1 (hs.1 z hz)
    exact se_mem_ml.2 ((se_mem_mg hs ht).2 (.inl ⟨rfl, hz⟩))

theorem se_ml_mg_right : se_ml (succ ∅) (se_mg s t) = t := SetModel.ext fun z => by
  constructor
  · intro hz
    obtain ⟨x, y, rfl⟩ := se_ml_subset hz
    rw [se_mem_ml, se_mem_mg hs ht] at hz
    exact hz.elim (fun h => absurd h.1 se_succ_ne) fun h => h.2
  · intro hz
    obtain ⟨x, y, -, -, rfl⟩ := mem_prod.1 (ht.1 z hz)
    exact se_mem_ml.2 ((se_mem_mg hs ht).2 (.inr ⟨rfl, hz⟩))

end Merge

/-! ### Definability from sets of reals -/

section Definable

variable {V : Type u} [L.Structure V] [IsZF V] {z : V}

/-- The set `z` is definable from a set of reals and an ordinal. -/
def Se_ODS (z : V) : Prop := ∃ a, a ⊆ Rl V ∧ IsOD a z

@[defn] protected theorem DP.se_ODS {f : (Fin n → V) → V} (hf : DT f) : DP fun c => Se_ODS (f c) := by
  unfold Woodin2019.Se_ODS; prove_def

namespace Se_ODS

theorem of_isOD (h : ∀ P, IsOD P z) : Se_ODS z := ⟨∅, fun x hx => absurd hx (notMem_empty x), h ∅⟩

theorem exists_seed : ∀ {k : ℕ} {c : Fin k → V}, (∀ i, Se_ODS (c i)) → ∃ a, a ⊆ Rl V ∧ ∀ i, IsOD a (c i)
  | 0, _, _ => ⟨∅, fun x hx => absurd hx (notMem_empty x), fun i => i.elim0⟩
  | k + 1, c, h => by
      obtain ⟨a, ha, h1⟩ := exists_seed (c := Fin.init c) fun i => h i.castSucc
      obtain ⟨b, hb, h2⟩ := h (Fin.last k)
      have h3 : IsOD (se_jn a b) a := by
        have h := IsOD.op₁ (F := fun _ x => se_jl x) (by prove_up) (.self (se_jn a b))
        rwa [se_jl_jn ha] at h
      have h4 : IsOD (se_jn a b) b := by
        have h := IsOD.op₁ (F := fun _ x => se_jr x) (by prove_up) (.self (se_jn a b))
        rwa [se_jr_jn hb] at h
      exact ⟨se_jn a b, se_jn_subset a b, Fin.lastCases (h4.trans h2) fun i => h3.trans (h1 i)⟩

theorem of_UT {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {c : Fin k → V}
    (hc : ∀ i, Se_ODS (c i)) : Se_ODS (f ⟨V⟩ c) :=
  let ⟨a, ha, h⟩ := exists_seed hc; ⟨a, ha, .of_UT hf h⟩

theorem op₂ {F : ∀ A : ZModel.{u}, A → A → A} (hF : UT fun A (c : Fin 2 → A) => F A (c 0) (c 1)) {x y : V}
    (hx : Se_ODS x) (hy : Se_ODS y) : Se_ODS (F ⟨V⟩ x y) :=
  of_UT hF (c := ![x, y]) fun i => by fin_cases i <;> [exact hx; exact hy]

theorem of_real {x : V} (hx : x ∈ Rl V) : Se_ODS x := by
  refine ⟨upair x x, fun y hy => ?_, ?_⟩
  · obtain rfl : y = x := by simpa using hy
    exact hx
  · have h := IsOD.op₁ (F := fun _ x => sUnion x) (by prove_up) (.self (upair x x))
    rwa [se_sUnion_single] at h

theorem of_mem_FinSeq {N s : V} (hN : ∀ x, x ∈ N → Se_ODS x) (hs : s ∈ FinSeq N) : Se_ODS s :=
  FinSeq_induction (of_isOD fun _ => .empty)
    (fun _ _ hx ih => op₂ (F := fun _ s x => snoc s x) (by prove_up) ih (hN _ hx)) hs

end Se_ODS

/-- The elements of the transitive closure of `{(R, U)}`, for a set `R` of reals and a set `U` of subsets of `R`. -/
theorem se_tc_cases {R U : V} (hR : R ⊆ Rl V) (hU : ∀ A, A ∈ U → A ⊆ R)
    (hz : z ∈ tc (upair (opair R U) (opair R U))) : z = opair R U ∨ (z = upair R R ∨ z = upair R U) ∨
      (z = R ∨ z = U) ∨ z ∈ U ∨ z ∈ R ∨ z ∈ Vs (omega : V) := by
  let T : V := upair (opair R U) (opair R U) ∪ (opair R U ∪ (upair R U ∪ (U ∪ (R ∪ Vs omega))))
  have hT : ∀ z, z ∈ T ↔ z = opair R U ∨ (z = upair R R ∨ z = upair R U) ∨
      (z = R ∨ z = U) ∨ z ∈ U ∨ z ∈ R ∨ z ∈ Vs (omega : V) := fun z => by
    simp only [T, mem_union, mem_upair, or_self, opair]
  refine (hT z).1 (tc_subset (fun y hy w hw => ?_) (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz)
  rw [hT] at hy ⊢
  rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | hy | hy
  · unfold opair at hw; rw [mem_upair] at hw; tauto
  · rw [mem_upair, or_self] at hw; tauto
  · rw [mem_upair] at hw; tauto
  · exact .inr (.inr (.inr (.inr (.inl hw))))
  · exact .inr (.inr (.inr (.inl hw)))
  · exact .inr (.inr (.inr (.inr (.inl (hU y hy w hw)))))
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 (hR y hy)).1 w hw)
    exact .inr (.inr (.inr (.inr (.inr (opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha)
      (ord_mem_Vs isLim_omega hb))))))
  · exact .inr (.inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw)))))

/-- **Definability in `L(ℝ, P(ℝ))`.** If `V = L(X)` for the pair `X` of the set of the reals and the set of all sets
of reals, then every set is definable from a set of reals and an ordinal. -/
theorem se_ods_of_inL (h : InL (opair (Rl V) (power (Rl V))) z) : Se_ODS z := by
  let R := Rl V
  let U := power (Rl V)
  have hR : Se_ODS R := .of_isOD fun P => IsOD.of_UT (f := fun A (_ : Fin 0 → A) => Rl A) (by prove_up)
    (c := Fin.elim0) fun i => i.elim0
  have hU : Se_ODS U := .of_isOD fun P => IsOD.of_UT (f := fun A (_ : Fin 0 → A) => power (Rl A)) (by prove_up)
    (c := Fin.elim0) fun i => i.elim0
  have hX : Se_ODS (opair R U) := .op₂ (F := fun _ x y => opair x y) (by prove_up) hR hU
  have hbase : ∀ z, z ∈ tc (upair (opair R U) (opair R U)) → Se_ODS z := fun z hz => by
    rcases se_tc_cases (Subset.refl _) (fun A hA => mem_power.1 hA) hz with
      rfl | (rfl | rfl) | (rfl | rfl) | h | h | h
    · exact hX
    · exact .op₂ (F := fun _ x y => upair x y) (by prove_up) hR hR
    · exact .op₂ (F := fun _ x y => upair x y) (by prove_up) hR hU
    · exact hR
    · exact hU
    · exact ⟨z, mem_power.1 h, .self z⟩
    · exact .of_real h
    · exact .of_isOD fun _ => .of_mem_Vs_omega h
  obtain ⟨α, hα, hz⟩ := h
  refine IsOrd.induction (P := fun α => ∀ z, z ∈ Lv (opair R U) α → Se_ODS z)
    (fun α hα ih z hz => ?_) hα (by prove_def) z hz
  rcases mem_Lv.1 hz with hz | ⟨β, hβ, hz⟩
  · exact hbase z hz
  · obtain ⟨hzM, c, hc, s, hs, h1⟩ := mem_PDef.1 hz
    have h2 : z = sep (Lv (opair R U) β) fun x => snoc s x ∈ Sat (Lv (opair R U) β) c :=
      SetModel.ext fun x => by
      rw [mem_sep]
      exact ⟨fun hx => ⟨hzM x hx, (h1 x (hzM x hx)).1 hx⟩, fun hx => (h1 x hx.1).2 hx.2⟩
    rw [h2]
    refine Se_ODS.of_UT (f := fun _ d =>
      sep (Lv (d 0) (d 1)) fun x => snoc (d 2) x ∈ Sat (Lv (d 0) (d 1)) (d 3)) (by prove_up)
      (c := ![opair R U, β, s, c]) fun i => ?_
    fin_cases i
    · exact hX
    · exact .of_isOD fun _ => .ord (hα.mem hβ)
    · exact .of_mem_FinSeq (ih β hβ) hs
    · exact .of_isOD fun _ => .of_mem_Vs_omega hc

end Definable

/-! ### Finite sequences from a class -/

section Hull

variable {M : Type u} [L.Structure M] [IsZF M] {C : M → Prop}

/-- `s` is a function on a hereditarily finite set, with values in the class `C`. -/
def Se_Sq (C : M → Prop) (s : M) : Prop := ∃ k, k ∈ Vs (omega : M) ∧ IsFn s k ∧ ∀ i, i ∈ k → C (app s i)

theorem Se_Sq.empty : Se_Sq C ∅ := by
  refine ⟨∅, ord_mem_Vs isLim_omega empty_mem_omega, ⟨fun z hz => absurd hz (notMem_empty z), fun x hx =>
    absurd hx (notMem_empty x)⟩, fun i hi => absurd hi (notMem_empty i)⟩

/-- The function with one argument. -/
theorem se_isFn_single (r t : M) : IsFn (upair (opair r t) (opair r t)) (upair r r) :=
  isFn_of (fun p hp => ⟨r, t, by simp, by simpa using hp⟩) fun a ha => by
    obtain rfl : a = r := by simpa using ha
    exact ⟨t, by simp, fun b hb => by simpa [opair_inj] using hb⟩

theorem Se_Sq.single {r t : M} (hr : r ∈ Vs (omega : M)) (ht : C t) :
    Se_Sq C (upair (opair r t) (opair r t)) := by
  refine ⟨upair r r, upair_mem_Vs isLim_omega hr hr, se_isFn_single r t, fun i hi => ?_⟩
  have h1 : opair i t ∈ upair (opair r t) (opair r t) := by simpa [opair_inj] using hi
  rwa [← ((se_isFn_single r t).opair_mem_iff hi).1 h1]

theorem Se_Sq.isFn {s : M} (hs : Se_Sq C s) : ∃ k, IsFn s k := let ⟨k, _, h, _⟩ := hs; ⟨k, h⟩

theorem Se_Sq.mg {s t : M} (hs : Se_Sq C s) (ht : Se_Sq C t) : Se_Sq C (se_mg s t) := by
  obtain ⟨k, hk, hs, hsC⟩ := hs
  obtain ⟨l, hl, ht, htC⟩ := ht
  have hω : IsLim (omega : M) := isLim_omega
  have h0 : (∅ : M) ∈ Vs omega := ord_mem_Vs hω empty_mem_omega
  have h1 : (succ ∅ : M) ∈ Vs omega := ord_mem_Vs hω (succ_mem_omega empty_mem_omega)
  let d : M := prod (upair ∅ ∅) k ∪ prod (upair (succ ∅) (succ ∅)) l
  have hd : ∀ e x, opair e x ∈ d ↔ (e = ∅ ∧ x ∈ k) ∨ (e = succ ∅ ∧ x ∈ l) := fun e x => by
    simp only [d, mem_union, opair_mem_prod, mem_upair, or_self]
  have hsk : ∀ {s k x y : M}, IsFn s k → opair x y ∈ s → x ∈ k := fun hs h =>
    (opair_mem_prod.1 (hs.1 _ h)).1
  have hfn : IsFn (se_mg s t) d := isFn_of (fun p hp => by
    rcases mem_union.1 hp with hp | hp <;> obtain ⟨z, hz, rfl⟩ := (mem_repl).1 hp
    · obtain ⟨x, y, hx, -, rfl⟩ := mem_prod.1 (hs.1 z hz)
      exact ⟨_, _, by rw [pfst_opair]; exact (hd _ _).2 (.inl ⟨rfl, hx⟩), rfl⟩
    · obtain ⟨x, y, hx, -, rfl⟩ := mem_prod.1 (ht.1 z hz)
      exact ⟨_, _, by rw [pfst_opair]; exact (hd _ _).2 (.inr ⟨rfl, hx⟩), rfl⟩) fun a ha => by
    obtain ⟨e, x, rfl⟩ : ∃ e x, a = opair e x := by
      rcases mem_union.1 ha with ha | ha <;> obtain ⟨e, x, -, -, rfl⟩ := mem_prod.1 ha <;> exact ⟨e, x, rfl⟩
    rcases (hd e x).1 ha with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · refine ⟨app s x, (se_mem_mg hs ht).2 (.inl ⟨rfl, hs.opair_app_mem hx⟩), fun b hb => ?_⟩
      rcases (se_mem_mg hs ht).1 hb with ⟨-, h⟩ | ⟨h, -⟩
      · exact (hs.opair_mem_iff hx).1 h
      · exact absurd h.symm se_succ_ne
    · refine ⟨app t x, (se_mem_mg hs ht).2 (.inr ⟨rfl, ht.opair_app_mem hx⟩), fun b hb => ?_⟩
      rcases (se_mem_mg hs ht).1 hb with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h se_succ_ne
      · exact (ht.opair_mem_iff hx).1 h
  refine ⟨d, union_mem_Vs hω (prod_mem_Vs hω (upair_mem_Vs hω h0 h0) hk)
    (prod_mem_Vs hω (upair_mem_Vs hω h1 h1) hl), hfn, fun i hi => ?_⟩
  have h2 := hfn.opair_app_mem hi
  obtain ⟨e, x, rfl⟩ : ∃ e x, i = opair e x := by
    rcases mem_union.1 hi with ha | ha <;> obtain ⟨e, x, -, -, rfl⟩ := mem_prod.1 ha <;> exact ⟨e, x, rfl⟩
  rcases (se_mem_mg hs ht).1 h2 with ⟨-, h⟩ | ⟨-, h⟩
  · rw [(hs.opair_mem_iff (hsk hs h)).1 h]; exact hsC x (hsk hs h)
  · rw [(ht.opair_mem_iff (hsk ht h)).1 h]; exact htC x (hsk ht h)

/-! ### The hull -/

/-- The set that the formula with the number `n` defines in `V_θ` from `a` and `s`. -/
noncomputable def se_dv (a n θ s : M) : M := odc (opair a s) θ ∅ n

@[defnu] theorem se_ut_dv {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂)
    (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => se_dv (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold Woodin2019.se_dv; prove_up

/-- The class of the sets that are definable in a set `V_θ`, for `θ ∈ C`, from a set of reals and a finite sequence
of elements of `C`. -/
def Se_Hull (C : M → Prop) (z : M) : Prop :=
  ∃ a n θ s, a ⊆ Rl M ∧ n ∈ (omega : M) ∧ C θ ∧ Se_Sq C s ∧ z = se_dv a n θ s

/-- For every operation on the ordinals that is definable in `M` there are arbitrarily large elements of `C` that
are closed under the operation. -/
structure Se_Club (C : M → Prop) : Prop where
  lim : ∀ θ, C θ → IsLim θ
  unb : ∀ G : M → M, (DT fun c : Fin 1 → M => G (c 0)) → (∀ α, IsOrd α → IsOrd (G α)) → ∀ α, IsOrd α →
    ∃ θ, C θ ∧ α ∈ θ ∧ ∀ β, β ∈ θ → G β ∈ θ

theorem Se_Club.exists_mem (hC : Se_Club C) {α : M} (hα : IsOrd α) : ∃ θ, C θ ∧ α ∈ θ :=
  let ⟨θ, h1, h2, _⟩ := hC.unb (fun x => x) (.var 0) (fun _ h => h) α hα; ⟨θ, h1, h2⟩

theorem se_ut_comp₂ {f : ∀ A : ZModel.{u}, A → A → A} (hf : UT fun A (c : Fin 2 → A) => f A (c 0) (c 1))
    {g₁ g₂ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT g₁) (h₂ : UT g₂) :
    UT fun A c => f A (g₁ A c) (g₂ A c) :=
  hf.subst (t := ![g₁, g₂]) fun i => by fin_cases i <;> [exact h₁; exact h₂]

/-- The set `z` is given by one formula, in all models of ZF, from a set of reals and a finite sequence of elements
of `C`. -/
def Se_Dfn (C : M → Prop) (z : M) : Prop :=
  ∃ a s, a ⊆ Rl M ∧ Se_Sq C s ∧ ∃ f : ∀ A : ZModel.{u}, A → A → A,
    (UT fun A (c : Fin 2 → A) => f A (c 0) (c 1)) ∧ z = f ⟨M⟩ a s

namespace Se_Dfn

theorem of_real {a : M} (ha : a ⊆ Rl M) : Se_Dfn C a := ⟨a, ∅, ha, .empty, fun _ x _ => x, .var 0, rfl⟩

theorem of_sq {s : M} (hs : Se_Sq C s) : Se_Dfn C s :=
  ⟨∅, s, fun z hz => absurd hz (notMem_empty z), hs, fun _ _ y => y, .var 1, rfl⟩

theorem of_C {θ : M} (hθ : C θ) : Se_Dfn C θ :=
  ⟨∅, _, fun z hz => absurd hz (notMem_empty z), .single (r := ∅) (ord_mem_Vs isLim_omega empty_mem_omega) hθ,
    fun _ _ y => psnd (sUnion y), by prove_up, by beta_reduce; rw [se_sUnion_single, psnd_opair]⟩

theorem of_fin (hC : Se_Club C) {r : M} (hr : r ∈ Vs (omega : M)) : Se_Dfn C r := by
  obtain ⟨θ, hθ, -⟩ := hC.exists_mem isOrd_empty
  exact ⟨∅, _, fun z hz => absurd hz (notMem_empty z), .single hr hθ,
    fun _ _ y => pfst (sUnion y), by prove_up, by beta_reduce; rw [se_sUnion_single, pfst_opair]⟩

/-- One set of reals and one finite sequence serve for finitely many sets. -/
theorem exists_seed : ∀ {k : ℕ} {c : Fin k → M}, (∀ i, Se_Dfn C (c i)) → ∃ a s, a ⊆ Rl M ∧ Se_Sq C s ∧
    ∀ i, ∃ f : ∀ A : ZModel.{u}, A → A → A, (UT fun A (c : Fin 2 → A) => f A (c 0) (c 1)) ∧ c i = f ⟨M⟩ a s
  | 0, _, _ => ⟨∅, ∅, fun z hz => absurd hz (notMem_empty z), .empty, fun i => i.elim0⟩
  | k + 1, c, h => by
      obtain ⟨a, s, ha, hs, h1⟩ := exists_seed (c := Fin.init c) fun i => h i.castSucc
      obtain ⟨b, t, hb, ht, g, hg, h2⟩ := h (Fin.last k)
      obtain ⟨k₁, hs'⟩ := hs.isFn
      obtain ⟨k₂, ht'⟩ := ht.isFn
      refine ⟨se_jn a b, se_mg s t, se_jn_subset a b, hs.mg ht, Fin.lastCases ?_ fun i => ?_⟩
      · refine ⟨fun A x y => g A (se_jr x) (se_ml (succ ∅) y), se_ut_comp₂ hg (by prove_up) (by prove_up), ?_⟩
        beta_reduce; rw [se_jr_jn hb, se_ml_mg_right hs' ht', h2]
      · obtain ⟨f, hf, h3⟩ := h1 i
        refine ⟨fun A x y => f A (se_jl x) (se_ml ∅ y), se_ut_comp₂ hf (by prove_up) (by prove_up), ?_⟩
        beta_reduce; rw [se_jl_jn ha, se_ml_mg_left hs' ht', ← h3]; rfl

/-- Closure under the functions that are given by one formula. -/
theorem of_ut {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {c : Fin k → M}
    (hc : ∀ i, Se_Dfn C (c i)) : Se_Dfn C (f ⟨M⟩ c) := by
  obtain ⟨a, s, ha, hs, h⟩ := exists_seed hc
  choose g hg h using h
  exact ⟨a, s, ha, hs, fun A x y => f A fun i => g i A x y, hf.subst hg, congrArg _ (funext h)⟩

end Se_Dfn

theorem Se_Hull.dfn (hC : Se_Club C) {z : M} (hz : Se_Hull C z) : Se_Dfn C z := by
  obtain ⟨a, n, θ, s, ha, hn, hθ, hs, rfl⟩ := hz
  refine .of_ut (f := fun _ c => se_dv (c 0) (c 1) (c 2) (c 3)) (by prove_up) (c := ![a, n, θ, s]) fun i => ?_
  fin_cases i
  · exact .of_real ha
  · exact .of_fin hC (ord_mem_Vs isLim_omega hn)
  · exact .of_C hθ
  · exact .of_sq hs

theorem Se_Dfn.hull (hC : Se_Club C) {z : M} (hz : Se_Dfn C z) : Se_Hull C z := by
  obtain ⟨a, s, ha, hs, f, hf, rfl⟩ := hz
  obtain ⟨ψ, hψ⟩ : UP fun A (c : Fin 3 → A) => c 2 = f A (pfst (c 0)) (psnd (c 0)) :=
    .eq (.var 2) (se_ut_comp₂ hf (by prove_up) (by prove_up))
  obtain ⟨G, hG, hGo, h1⟩ := exists_reflecting_op (V := M) ψ
  obtain ⟨α, hα, hc⟩ := exists_Vs_bound ![opair a s, ∅, f ⟨M⟩ a s]
  obtain ⟨θ, hθ, hαθ, h2⟩ := hC.unb G hG hGo α hα
  have hl := hC.lim θ hθ
  have h3 := Vs_mono hα hl.1 (hl.1.1 _ hαθ)
  obtain ⟨n, hn, h4⟩ := exists_hfe (code_mem_Vs (V := M) ψ)
  have hP := h3 _ (hc 0); have h0 := h3 _ (hc 1); have hz := h3 _ (hc 2)
  have h5 : IsDefAt θ ∅ n (opair a s) (f ⟨M⟩ a s) := by
    refine ⟨hP, hz, h0, fun y hy => ?_⟩
    have h6 : ∀ i, (![opair a s, ∅, y] : Fin 3 → M) i ∈ Vs θ := fun i => by
      fin_cases i <;> [exact hP; exact h0; exact hy]
    rw [h4, sq_mem_Sat ψ h6, h1 θ hl h2 _ h6, ← hψ ⟨M⟩]
    change _ ↔ y = f ⟨M⟩ (pfst (opair a s)) (psnd (opair a s))
    rw [pfst_opair, psnd_opair]
  exact ⟨a, n, θ, s, ha, hn, hθ, hs, h5.odc_eq.symm⟩

namespace Se_Hull

variable (hC : Se_Club C)

include hC

/-- The hull is closed under the functions that are given by one formula. -/
theorem of_ut {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {c : Fin k → M}
    (hc : ∀ i, Se_Hull C (c i)) : Se_Hull C (f ⟨M⟩ c) :=
  (Se_Dfn.of_ut hf fun i => (hc i).dfn hC).hull hC

theorem of_real {a : M} (ha : a ⊆ Rl M) : Se_Hull C a := (Se_Dfn.of_real ha).hull hC

theorem of_C {θ : M} (hθ : C θ) : Se_Hull C θ := (Se_Dfn.of_C hθ).hull hC

theorem of_fin {r : M} (hr : r ∈ Vs (omega : M)) : Se_Hull C r := (Se_Dfn.of_fin hC hr).hull hC

/-- **The Tarski–Vaught criterion for the hull.** -/
theorem exists_mem (hOD : ∀ z : M, Se_ODS z) (φ : L.BoundedFormula Empty (n + 1)) {c : Fin n → M}
    (hc : ∀ i, Se_Hull C (c i)) {b : M} (hb : φ.Realize Empty.elim (Fin.snoc c b : Fin (n + 1) → M)) :
    ∃ b', Se_Hull C b' ∧ φ.Realize Empty.elim (Fin.snoc c b' : Fin (n + 1) → M) := by
  obtain ⟨a, ha, hab⟩ := hOD b
  let 𝒜 : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop := fun A c y =>
    φ.Realize Empty.elim (Fin.snoc c y : Fin (n + 1) → A)
  have h𝒜 : UP fun A (d : Fin (n + 1) → A) => 𝒜 A (Fin.init d) (d (Fin.last n)) :=
    ⟨φ, fun A d => by simp only [𝒜, Fin.snoc_init_self]⟩
  have h1 : UT fun A (d : Fin (n + 1) → A) => pick (d 0) (𝒜 A fun i => d i.succ) :=
    .pick (𝒜 := fun A (d : Fin (n + 1) → A) => 𝒜 A fun i => d i.succ) (.var 0)
      (UP.closed₁ h𝒜 (t := fun i A c => c i.succ.castSucc) (fun i => .var _) (.var (Fin.last _)))
  have h2 := of_ut hC h1 (c := Fin.cons a c) (Fin.cases (of_real hC ha) hc)
  exact ⟨_, h2, (pick_spec (P := a) (𝒜 := 𝒜 ⟨M⟩ c) ⟨b, hab, hb⟩ ((h𝒜.dp ⟨M⟩).fix c)).1⟩

/-- **The hull is an elementary submodel.** -/
theorem rc_iff (hOD : ∀ z : M, Se_ODS z) (φ : L.BoundedFormula Empty n) :
    ∀ c : Fin n → M, (∀ i, Se_Hull C (c i)) → (RC (Se_Hull C) φ c ↔ φ.Realize Empty.elim c) := by
  induction φ with
  | falsum => exact fun _ _ => Iff.rfl
  | equal s t => exact fun c _ => (realize_equal' s t c).symm
  | rel r ts => exact fun c _ => (realize_rel' r ts c).symm
  | imp φ ψ ih₁ ih₂ => exact fun c hc => (imp_congr (ih₁ c hc) (ih₂ c hc)).trans BoundedFormula.realize_imp.symm
  | @all n φ ih =>
    intro c hc
    have h1 : ∀ x, Se_Hull C x → ∀ i, Se_Hull C ((Fin.snoc c x : Fin (n + 1) → M) i) := fun x hx =>
      Fin.lastCases (by simpa using hx) fun i => by simpa using hc i
    rw [BoundedFormula.realize_all]
    constructor
    · intro h b
      by_contra hb
      obtain ⟨b', hb', h2⟩ := exists_mem hC hOD φ.not hc (BoundedFormula.realize_not.2 hb)
      exact BoundedFormula.realize_not.1 h2 ((ih _ (h1 b' hb')).1 (h b' hb'))
    · exact fun h x hx => (ih _ (h1 x hx)).2 (h x)

end Se_Hull

end Hull

end Woodin2019
