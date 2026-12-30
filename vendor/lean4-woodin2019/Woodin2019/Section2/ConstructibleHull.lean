module

public import Woodin2019.Defs
public import SetModel.SetTheory.ConstructibleCodes
public import SetModel.SetTheory.LeastLevel
public import SetModel.OrdinalDefinability.InL
public import SetModel.StationaryTower.HullPair
public import SetModel.Determinacy.CopyMaps

/-!
# Sets of reals that are coded by ordinals of a given class

Let `D` be a set of ordinals. `UbCoded R Γ D z` says that `z` is the value of a code (`cval`) at a
finite sequence of elements of `Γ` and a finite sequence of elements of `D`. Let `θ ∈ D` be
inaccessible and `D ∩ θ` unbounded in `θ`. Then every set of reals in a level below `θ` of
`L(A, ℝ)` is coded by elements of `{A, ℝ}`, singletons of reals and elements of `D`
(`ub_coded_of_mem`). So the ordinals in the definition of a set of reals can be taken from any class
of ordinals of this kind.

For the proof let `M` be the level `θ`. The coded elements of `M` form an elementary submodel `H` of
`M`, because each nonempty definable class has a canonical element that is definable from a real.
The collapse of `H` is a level of the hierarchy that contains the given levels below `θ`, and it is
the identity on the sets of reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {R Γ D z θ : V} {n : ℕ}

/-- The set `z` is the value of a code in `V_ω`, for all finite sequences that enumerate at least
the elements of a finite subset of `Γ` and of a finite subset of `D`. -/
def UbCoded (R Γ D z : V) : Prop :=
  ∃ a, a ∈ fins Γ ∧ ∃ b, b ∈ fins D ∧ ∀ A ζ,
    (∀ B, B ∈ a → ∃ i, i ∈ (omega : V) ∧ app A i = B) →
    (∀ ξ, ξ ∈ b → ∃ i, i ∈ (omega : V) ∧ app ζ i = ξ) →
    ∃ c, c ∈ Vs (omega : V) ∧ cval R Γ A ζ c = z

@[defn] theorem DP.ubCoded {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => UbCoded (f c) (g c) (h c) (k c) := by unfold UbCoded; prove_def

/-- A set that is defined over a level `L_θ`, `θ ∈ D`, from a finite sequence of coded elements is
coded. -/
theorem UbCoded.of_sat (hθ : θ ∈ D) {N s t : V} (hN : N ∈ (omega : V))
    (hs : IsFunc s N (Lv (opair R Γ) θ)) (hc : ∀ j, j ∈ N → UbCoded R Γ D (app s j))
    (ht : t ∈ Vs (omega : V)) (hz : z ⊆ Lv (opair R Γ) θ)
    (h : ∀ u, u ∈ Lv (opair R Γ) θ → (u ∈ z ↔ snoc s u ∈ Sat (Lv (opair R Γ) θ) t)) :
    UbCoded R Γ D z := by
  have h0 : (∅ : V) ∈ Vs (omega : V) := ord_mem_Vs isLim_omega empty_mem_omega
  have hp : ∀ {x y : V}, x ∈ Vs omega → y ∈ Vs omega → opair x y ∈ Vs omega :=
    opair_mem_Vs isLim_omega
  have hNf : N ∈ fins (omega : V) := mem_fins_of_subset (self_mem_fins hN) (isOrd_omega.1 N hN)
  obtain ⟨f, hf, hf'⟩ :=
    exists_fn_of_mem_omega (R := fun j p =>
      pfst p ∈ fins Γ ∧ psnd p ∈ fins D ∧
        ∀ A ζ, (∀ B, B ∈ pfst p → ∃ i, i ∈ (omega : V) ∧ app A i = B) →
          (∀ ξ, ξ ∈ psnd p → ∃ i, i ∈ (omega : V) ∧ app ζ i = ξ) →
            ∃ c, c ∈ Vs (omega : V) ∧ cval R Γ A ζ c = app s j) hN fun j hj => by
    obtain ⟨a, ha, b, hb, h2⟩ := hc j hj
    exact ⟨opair a b, by simpa using ha, by simpa using hb, by simpa using h2⟩
  refine ⟨bigU N fun j => pfst (app f j), fins_bigU (by prove_def) hNf fun j hj => (hf' j hj).1,
    (bigU N fun j => psnd (app f j)) ∪ upair θ θ,
    union_mem_fins (fins_bigU (by prove_def) hNf fun j hj => (hf' j hj).2.1)
      (singleton_mem_fins hθ), fun A ζ hA hζ => ?_⟩
  obtain ⟨g, hg, hg'⟩ :=
      exists_fn_of_mem_omega (R := fun j c => c ∈ Vs (omega : V) ∧ cval R Γ A ζ c = app s j)
        hN fun j hj =>
    (hf' j hj).2.2 A ζ (fun B hB => hA B ((mem_bigU).2 ⟨j, hj, hB⟩)) fun ξ hξ =>
      hζ ξ (mem_union.2 (.inl ((mem_bigU).2 ⟨j, hj, hξ⟩)))
  obtain ⟨i, hi, hiβ⟩ := hζ θ (by simp)
  have hgV : g ∈ Vs (omega : V) :=
    FinSeq_subset_Vs_omega (mem_FinSeq.2 ⟨N, hN, hg.isFunc fun j hj => (hg' j hj).1⟩)
  refine ⟨opair (opair ∅ ∅) (opair i (opair t g)),
    hp (hp h0 h0) (hp (ord_mem_Vs isLim_omega hi) (hp ht hgV)), ?_⟩
  rw [cval_eq hg, hiβ,
    show lam N (fun j => cval R Γ A ζ (app g j)) = s
      from (isFn_lam N).ext hs.isFn fun j hj => by rw [app_lam hj]; exact (hg' j hj).2]
  refine SetModel.ext fun u => ?_
  rw [mem_union, mem_sep, mem_cbase]
  constructor
  · rintro (⟨-, h2⟩ | ⟨h2, h3⟩)
    · have h4 : ∀ k : ℕ, (∅ : V) = succ (num k) → False :=
        fun k h => notMem_empty (num k) (h ▸ mem_succ.2 (.inr rfl))
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact (notMem_empty _ h2.2).elim
      · exact (h4 0 h2.1).elim
      · exact (h4 1 h2.1).elim
      · exact (h4 2 h2.1).elim
      · exact (h4 3 h2.1).elim
      · exact (h4 4 h2.1).elim
      · exact (h4 5 h2.1).elim
    · exact (h u h2).2 h3
  · exact fun h2 => .inr ⟨hz u h2, (h u (hz u h2)).1 h2⟩

/-- A subset of a level `L_θ`, `θ ∈ D`, that a formula defines in this level from coded elements is
coded. -/
theorem UbCoded.of_formula (hθ : θ ∈ D) (φ : L.BoundedFormula Empty (n + 1)) {c : Fin n → V}
    (hcM : ∀ i, c i ∈ Lv (opair R Γ) θ) (hc : ∀ i, UbCoded R Γ D (c i))
    (hz : z ⊆ Lv (opair R Γ) θ)
    (h : ∀ u, u ∈ Lv (opair R Γ) θ → (u ∈ z ↔ RIn (Lv (opair R Γ) θ) φ (Fin.snoc c u))) :
    UbCoded R Γ D z := by
  refine .of_sat hθ (num_mem_omega n) (isFunc_sq hcM) (fun j hj => ?_) (code_mem_Vs φ) hz
    fun u hu => ?_
  · have key : ∀ k : ℕ, ∀ i : V, i ∈ (num k : V) → ∃ j : Fin k, i = num j := fun k => by
      induction k with
      | zero => exact fun i h => (notMem_empty _ h).elim
      | succ k ih =>
        intro i h
        rcases mem_succ.1 h with h | h
        · obtain ⟨j, rfl⟩ := ih i h; exact ⟨j.castSucc, rfl⟩
        · exact ⟨Fin.last k, h⟩
    obtain ⟨j, rfl⟩ := key n j hj
    rw [app_sq hcM]; exact hc j
  · rw [h u hu, ← sq_mem_Sat φ fun i => ?_]
    · rw [SetModel.sq]; simp
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hu
      · simpa using hcM i

/-- The elements of the base of the hierarchy are coded. -/
theorem UbCoded.of_base (h : IsCodeBase R Γ)
    (hz : z ∈ tc (upair (opair R Γ) (opair R Γ))) : UbCoded R Γ D z := by
  have h0 : (∅ : V) ∈ Vs (omega : V) := ord_mem_Vs isLim_omega empty_mem_omega
  have hp : ∀ {x y : V}, x ∈ Vs omega → y ∈ Vs omega → opair x y ∈ Vs omega :=
    opair_mem_Vs isLim_omega
  obtain ⟨B, hB, h1⟩ := exists_base_code h hz
  refine ⟨upair B B, singleton_mem_fins hB, ∅, empty_mem_fins _, fun A ζ hA _ => ?_⟩
  obtain ⟨i, hi, h2⟩ := hA B (by simp)
  obtain ⟨k, i', hk, hi', h3⟩ := h1 A i (ord_mem_Vs isLim_omega hi) h2
  exact ⟨_, hp (hp hk hi') (hp h0 (hp h0 h0)), cval_base.trans h3⟩

section Model

variable [IsZF (setSub (Lv (opair R Γ) θ))]

/-- The sets that are defined in the level `L_θ`, `θ ∈ D`, from coded elements by one formula in all
models are coded. -/
theorem UbCoded.of_UP (hθ : θ ∈ D) {P : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hP : UP P)
    {c : Fin n → setSub (Lv (opair R Γ) θ)} (hc : ∀ i, UbCoded R Γ D (c i : V))
    {z : setSub (Lv (opair R Γ) θ)} (h : ∀ u, u ∈ z ↔ P ⟨_⟩ (Fin.snoc c u)) :
    UbCoded R Γ D (z : V) := by
  obtain ⟨φ, hφ⟩ := hP
  refine .of_formula hθ φ (fun i => (c i).property) hc
    (isTrans_Lv _ _ _ z.property) fun u hu => ?_
  rw [show (u ∈ (z : V)) ↔ ((⟨u, hu⟩ : setSub (Lv (opair R Γ) θ)) ∈ z) from
    coe_mem_coe (x := (⟨u, hu⟩ : setSub (Lv (opair R Γ) θ))) (y := z), h, hφ,
    ← rIn_iff]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- The coded elements of the level `L_θ` form an elementary submodel, if each element of the level
is ordinal definable, in the level, from a coded element. -/
noncomputable def ubHull (R Γ D θ : V) [IsZF (setSub (Lv (opair R Γ) θ))] (hθ : θ ∈ D)
    (hod : ∀ x : setSub (Lv (opair R Γ) θ), ∃ r : setSub (Lv (opair R Γ) θ),
      UbCoded R Γ D (r : V) ∧ IsOD r x) :
    L.ElementarySubstructure (setSub (Lv (opair R Γ) θ)) :=
  Substructure.toElementarySubstructure ⟨{x | UbCoded R Γ D (x : V)}, fun f => f.elim⟩
    fun n φ x a ha => by
    have hd : (default : Empty → setSub (Lv (opair R Γ) θ)) = Empty.elim := Subsingleton.elim _ _
    rw [hd] at ha ⊢
    obtain ⟨r, hr, hra⟩ := hod a
    let c : Fin n → setSub (Lv (opair R Γ) θ) := fun i => x i
    let 𝒜 : setSub (Lv (opair R Γ) θ) → Prop := fun y => φ.Realize Empty.elim (Fin.snoc c y)
    have hφ : UP.{u} fun A (d : Fin (n + 1) → A) => φ.Realize Empty.elim d := ⟨φ, fun _ _ => Iff.rfl⟩
    have h1 := pick_spec (𝒜 := 𝒜) ⟨a, hra, ha⟩ (by
      have := hφ.dp ⟨setSub (Lv (opair R Γ) θ)⟩
      refine DP.congr (this.subst (t := Fin.snoc (fun i _ => c i) fun d => d 0) fun i => ?_)
        fun d => ?_
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using DT.var 0
        · simpa using DT.const _
      · refine iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp)
    refine ⟨⟨pick r 𝒜, ?_⟩, h1.1⟩
    have hP : UP.{u} fun A (d : Fin (n + 1 + 1) → A) => d (Fin.last _) ∈
        pick (d (Fin.castSucc (Fin.last n))) fun y =>
          φ.Realize Empty.elim (Fin.snoc (fun i : Fin n => d i.castSucc.castSucc) y) := by
      refine .mem (.var _) (.pick (.var _) (𝒜 := fun A d y =>
        φ.Realize Empty.elim (Fin.snoc (fun i : Fin n => d i.castSucc.castSucc) y)) ?_)
      refine (hφ.subst (t := Fin.snoc (fun i A d => d i.castSucc.castSucc.castSucc)
        fun A d => d (Fin.last _)) fun i => ?_).congr fun A d => ?_
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using UT.var _
        · simpa using UT.var _
      · refine iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
    refine UbCoded.of_UP hθ hP (c := Fin.snoc c r) (fun i => ?_) fun u => ?_
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hr
      · simpa using show UbCoded R Γ D (c i : V) from (x i).property
    · simp [𝒜]

end Model

/-! ### The base -/

/-- The set of the sets `A` and `R` and of the singletons of the elements of `R`. -/
noncomputable def ubGam (R A : V) : V := upair A R ∪ repl R fun x => upair x x

@[defn] theorem DT.ubGam {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => ubGam (f c) (g c) := by unfold Woodin2019.ubGam; prove_def

theorem mem_ubGam {R A z : V} : z ∈ ubGam R A ↔ z = A ∨ z = R ∨ ∃ x, x ∈ R ∧ z = upair x x := by
  rw [ubGam, mem_union, mem_upair, mem_repl, or_assoc]

theorem isCodeBase_ubGam {A : V} (hA : A ⊆ Rl V) : IsCodeBase (Rl V) (ubGam (Rl V) A) where
  sub B hB := by
    rcases mem_ubGam.1 hB with rfl | rfl | ⟨x, hx, rfl⟩
    · exact hA
    · exact Subset.refl _
    · exact fun z hz => (mem_upair.1 hz).elim (· ▸ hx) (· ▸ hx)
  univ := mem_ubGam.2 (.inr (.inl rfl))
  sing x hx := mem_ubGam.2 (.inr (.inr ⟨x, hx, rfl⟩))
  fin x hx z hz := by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hx).1 z hz)
    exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)

@[simp] theorem map_ubGam {W : Type*} [L.Structure W] [IsZF W] (e : EndEmb W V) (R A : W) :
    e (ubGam R A) = ubGam (e R) (e A) := by
  rw [ubGam, ubGam, e.map_union, e.map_upair, e.map_repl (F' := fun x => upair x x) fun w _ => by simp]

/-- The base of the codes belongs to `L(A, R)`. -/
theorem inL_ubGam (R A : V) : InL (opair A R) (opair R (ubGam R A)) := by
  let a : classSub (InL (opair A R)) := ⟨A, inL_left _ _⟩
  let r : classSub (InL (opair A R)) := ⟨R, inL_right _ _⟩
  have h : InL.emb (opair A R) (opair r (ubGam r a)) = opair R (ubGam R A) := by
    rw [(InL.emb (opair A R)).map_opair, map_ubGam]; rfl
  rw [← h]
  exact (opair r (ubGam r a)).property

/-! ### Levels and ordinals -/

/-- Different ordinals give different levels. -/
theorem ub_Lv_inj {X α β : V} (hα : IsOrd α) (hβ : IsOrd β) (h : Lv X α = Lv X β) : α = β := by
  have key : ∀ {α β : V}, IsOrd α → IsOrd β → α ∈ β → Lv X α ≠ Lv X β := fun {α β} hα hβ hαβ h => by
    have h1 := Lv_mono (X := X) (α := succ α) (β := β) (fun z hz =>
      (mem_succ.1 hz).elim (hβ.1 α hαβ z) (· ▸ hαβ)) _ (Lv_mem_Lv_succ hα)
    exact mem_irrefl _ (h ▸ h1)
  rcases hα.trichotomy hβ with h1 | h1 | h1
  · exact (key hα hβ h1 h).elim
  · exact h1
  · exact (key hβ hα h1 h.symm).elim

/-- The elements of `D` below `θ ∈ D` are coded. -/
theorem UbCoded.of_ord [IsZF (setSub (Lv (opair R Γ) θ))] (h : IsCodeBase R Γ) (hθo : IsOrd θ)
    (hθ : θ ∈ D) {ν : V} (hν : ν ∈ D) (hνθ : ν ∈ θ) : UbCoded R Γ D ν := by
  have hνo := hθo.mem hνθ
  have ht : IsTrans (Lv (opair R Γ) θ) := isTrans_Lv _ _
  have hs : succ ν ⊆ θ := fun z hz => (mem_succ.1 hz).elim (hθo.1 ν hνθ z) (· ▸ hνθ)
  have h1 : UbCoded R Γ D (Lv (opair R Γ) ν) :=
    .of_formula hν (n := 0) (⊥ ⟹ ⊥) (c := fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (Subset.refl _) fun u hu => iff_of_true hu fun h => h
  let p : setSub (Lv (opair R Γ) θ) := ⟨opair R Γ, self_mem_Lv _ _⟩
  let l : setSub (Lv (opair R Γ) θ) := ⟨Lv (opair R Γ) ν, Lv_mono hs _ (Lv_mem_Lv_succ hνo)⟩
  let ν' : setSub (Lv (opair R Γ) θ) := ⟨ν, ord_subset_Lv _ hθo ν hνθ⟩
  have hν' : IsOrd ν' := (setEmb ht).isOrd_iff.1 hνo
  have hl : Lv p ν' = l := (setEmb ht).inj ((setEmb ht).map_Lv p ν')
  refine UbCoded.of_UP hθ (n := 2) (P := fun _ c => ∃ ξ, IsOrd ξ ∧ Lv (c 0) ξ = c 1 ∧ c 2 ∈ ξ)
    (by prove_up) (c := ![p, l]) (z := ν') (fun i => ?_) fun u => ?_
  · fin_cases i
    · exact .of_base h (mem_tc.2 (.inl (mem_upair.2 (.inl rfl))))
    · exact h1
  · change _ ↔ ∃ ξ, IsOrd ξ ∧ Lv p ξ = l ∧ u ∈ ξ
    exact ⟨fun hu => ⟨ν', hν', hl, hu⟩, fun ⟨ξ, hξ, h2, h3⟩ =>
      ub_Lv_inj hξ hν' (h2.trans hl.symm) ▸ h3⟩

end ZF

section ZFC

variable [IsZFC V] {A D B θ β : V}

/-- **Sets of reals from ordinals of a given class.** Let `θ ∈ D` be inaccessible and `D ∩ θ`
unbounded in `θ`, for a set `D` of ordinals. Every set of reals in a level below `θ` of `L(A, ℝ)`
is the value of a code at finitely many elements of `D` and elements of `{A, ℝ}` and singletons of
reals. -/
theorem ub_coded_of_mem (hA : A ⊆ Rl V) (hθ : IsInacc θ) (hθD : θ ∈ D)
    (hDu : ∀ ξ, ξ ∈ θ → ∃ ν, ν ∈ D ∧ ν ∈ θ ∧ ξ ∈ ν) (hβ : β ∈ θ)
    (hB : B ∈ Lv (opair (Rl V) (ubGam (Rl V) A)) β) (hBR : B ⊆ Rl V) :
    UbCoded (Rl V) (ubGam (Rl V) A) D B := by
  set p : V := opair (Rl V) (ubGam (Rl V) A) with hp
  have hcb := isCodeBase_ubGam hA
  have hθo : IsOrd θ := hθ.1.1.1
  have hθl : IsLim θ := hθ.1.1
  -- the level `θ` is a model of ZF
  have hRθ : Rl V ∈ Vs θ := isTrans_mem_Vs hθl (fun x hx => mem_power.2 (mem_Rl.1 hx).1)
    (power_mem_Vs hθl (prod_mem_Vs hθl (ord_mem_Vs hθl hθ.2.1) (ord_mem_Vs hθl hθ.2.1)))
  have hpθ : p ∈ Vs θ := opair_mem_Vs hθl hRθ
    (isTrans_mem_Vs hθl (fun x hx => mem_power.2 (hcb.sub x hx)) (power_mem_Vs hθl hRθ))
  have hzf : IsZFs (Lv p θ) := hθ.isZFs_Lv hpθ
  have : IsZF (setSub (Lv (opair (Rl V) (ubGam (Rl V) A)) θ)) := hzf.isZF
  have ht : IsTrans (Lv p θ) := isTrans_Lv _ _
  let e : EndEmb (setSub (Lv p θ)) V := setEmb ht
  have hpM : p ∈ Lv p θ := self_mem_Lv _ _
  obtain ⟨hRM, hΓM⟩ := ht.of_opair_mem hpM
  have hAM : A ∈ Lv p θ := ht _ hΓM _ (mem_ubGam.2 (.inl rfl))
  let R' : setSub (Lv p θ) := ⟨Rl V, hRM⟩
  let A' : setSub (Lv p θ) := ⟨A, hAM⟩
  have hR' : Rl (setSub (Lv p θ)) = R' := SetModel.ext fun x => by
    rw [← e.mem_Rl_iff, ← e.mem_iff]; exact Iff.rfl
  have hp' : (⟨p, hpM⟩ : setSub (Lv p θ)) = opair R' (ubGam R' A') := e.inj (by
    rw [e.map_opair, map_ubGam]; rfl)
  have hall : ∀ x : setSub (Lv p θ), InL (opair A' (Rl _)) x := fun x => by
    have h1 := IsZFs.inL hθo hzf hpM x
    rw [hp'] at h1
    rw [hR']
    exact InL.trans (inL_ubGam R' A') h1
  have hAR' : A' ⊆ Rl (setSub (Lv p θ)) := by rw [hR']; exact e.subset_iff.1 hA
  -- the base is coded
  have hbase : ∀ {z}, z ∈ tc (upair p p) → UbCoded (Rl V) (ubGam (Rl V) A) D z :=
    fun hz => .of_base hcb hz
  have hpt : p ∈ tc (upair p p) := mem_tc.2 (.inl (by simp))
  have hTt := isTrans_tc (upair p p)
  obtain ⟨hRt, hΓt⟩ := hTt.of_opair_mem hpt
  have hod : ∀ x : setSub (Lv p θ), ∃ r : setSub (Lv p θ),
      UbCoded (Rl V) (ubGam (Rl V) A) D (r : V) ∧ IsOD r x := fun x => by
    obtain ⟨r, hr, h1⟩ := isODR_of_inL hAR' (hall x)
    refine ⟨opair A' r, UbCoded.of_UP hθD (n := 2) (P := fun _ c => c 2 ∈ opair (c 0) (c 1))
      (by prove_up) (c := ![A', r]) (fun i => ?_) fun u => Iff.rfl, h1⟩
    fin_cases i
    · exact hbase (hTt _ hΓt _ (mem_ubGam.2 (.inl rfl)))
    · exact hbase (hTt _ hRt _ (e.mem_Rl_iff.2 hr))
  let X := ubHull (Rl V) (ubGam (Rl V) A) D θ hθD hod
  let x : V := sep (Lv p θ) (UbCoded (Rl V) (ubGam (Rl V) A) D)
  have hx : ∀ z, z ∈ x ↔ z ∈ Lv p θ ∧ UbCoded (Rl V) (ubGam (Rl V) A) D z := fun z => mem_sep
  have hm : ∀ y : setSub (Lv p θ), e y ∈ x ↔ y ∈ X := fun y =>
    (hx _).trans ⟨fun h => h.2, fun h => ⟨y.property, h⟩⟩
  have hr : ∀ u, u ∈ x → ∃ y, u = e y := fun u hu => ⟨⟨u, ((hx u).1 hu).1⟩, rfl⟩
  have hext : IsExt x := fun a b ha hb h => by
    obtain ⟨a, rfl⟩ := hr a ha
    obtain ⟨b, rfl⟩ := hr b hb
    exact congrArg e (Sub.ext ((hm a).1 ha) ((hm b).1 hb) fun z hz => by
      simpa using h (e z) ((hm z).2 hz))
  let cX : EndEmb X V := e.colEmb X.toSubstructure x hm hr hext
  have hcX : ∀ z : X, cX z = col x (z : setSub (Lv p θ)) := fun _ => rfl
  have hTx : tc (upair p p) ⊆ x := fun z hz => (hx z).2 ⟨by
    rw [Lv_eq]; exact mem_union.2 (.inl hz), hbase hz⟩
  have hfix : ∀ {y : V}, y ⊆ tc (upair p p) → col x y = y := fun h => col_eq_self hTt hTx h
  -- the ordinals of `D` below `θ`
  have hDx : ∀ {ν}, ν ∈ D → ν ∈ θ → ν ∈ x := fun {ν} h1 h2 =>
    (hx ν).2 ⟨ord_subset_Lv _ hθo ν h2, .of_ord hcb hθo hθD h1 h2⟩
  have hcO : ∀ {ν}, ν ∈ D → ν ∈ θ → IsOrd (col x ν) := fun {ν} h1 h2 => by
    let ν' : X := ⟨⟨ν, ord_subset_Lv _ hθo ν h2⟩, (hm _).1 (hDx h1 h2)⟩
    have h3 : IsOrd (ν' : setSub (Lv p θ)) := e.isOrd_iff.1 (hθo.mem h2)
    have h4 : IsOrd ν' := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc X)
      ![ν']).1 h3
    exact cX.isOrd_iff.2 h4
  have key : ∃ ν, ν ∈ D ∧ ν ∈ θ ∧ β ⊆ col x ν := by
    by_contra hcon
    obtain ⟨β, hβo, h1, h2⟩ := (hθo.mem hβ).exists_least
      (P := fun β => β ∈ θ ∧ ¬ ∃ ν, ν ∈ D ∧ ν ∈ θ ∧ β ⊆ col x ν) ⟨hβ, hcon⟩
    obtain ⟨hβ, hcon⟩ := h1
    obtain ⟨f, hf, hf'⟩ := exists_fn_ord (R := fun a ν => ν ∈ D ∧ ν ∈ θ ∧ a ⊆ col x ν) β
      (fun a ha => by
        by_contra h3
        refine h2 a ha ⟨hθo.trans ha hβ, fun ⟨ν, h4, h5, h6⟩ => h3 ⟨ν, hθo.mem h5, h4, h5, h6⟩⟩)
      (by prove_def)
    obtain ⟨γ, hγ, h3⟩ := hθ.1.2 β hβ f (hf.isFunc fun a ha => (hf' a ha).2.1.2.1)
    obtain ⟨ν, hν, hνθ, hγν⟩ := hDu γ hγ
    refine hcon ⟨ν, hν, hνθ, fun a ha => ?_⟩
    obtain ⟨-, ⟨h4, h5, h6⟩, -⟩ := hf' a ha
    have h7 : col x (app f a) ∈ col x ν :=
      col_mem_col ((hθo.mem hνθ).trans (h3 a ha) hγν) (hDx h4 h5)
    exact (hβo.mem ha).mem_of_subset_of_mem (hcO hν hνθ) h6 h7
  obtain ⟨ν, hν, hνθ, hβν⟩ := key
  let ν' : X := ⟨⟨ν, ord_subset_Lv _ hθo ν hνθ⟩, (hm _).1 (hDx hν hνθ)⟩
  let p' : X := ⟨⟨p, hpM⟩, (hm _).1 (hTx _ hpt)⟩
  let r' : X := ⟨R', (hm _).1 (hTx _ hRt)⟩
  have hcp : cX p' = p := hfix (hTt _ hpt)
  have hcr : cX r' = Rl V := hfix (hTt _ hRt)
  have h1 : B ∈ cX (Lv p' ν') := by
    rw [cX.map_Lv, hcp]; exact Lv_mono hβν _ hB
  obtain ⟨b, -, hb⟩ := cX.mem_map.1 h1
  have h2 : b ⊆ r' := cX.subset_iff.1 (by rw [← hb, hcr]; exact hBR)
  have h3 : (b : setSub (Lv p θ)) ⊆ R' :=
    (UP.map_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) (Sub.inc X) ![b, r']).2 h2
  have h4 : ((b : setSub (Lv p θ)) : V) ⊆ Rl V := e.subset_iff.2 h3
  have h5 : cX b = ((b : setSub (Lv p θ)) : V) := hfix fun z hz => hTt _ hRt _ (h4 z hz)
  rw [hb, h5]
  exact b.property

end ZFC

end Woodin2019
