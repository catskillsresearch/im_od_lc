module

public import ImOdLc.Scott1961

/-!
# Reflection, ordinal definability, and hereditary ordinal definability

The Lévy reflection theorem, the class OD of sets definable over some V_α from finitely many
ordinals, and the transitive class HOD.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-! ## Reflection -/

/-- Lévy reflection: above any ordinal there is a limit stage V_λ reflecting a finite set of
formulas. -/
theorem V_reflection (fs : Finset ReflFormula) (α : Ordinal.{u}) :
    ∃ lam : Ordinal.{u}, α < lam ∧ IsLimitOrd lam ∧
      ∀ f ∈ fs, ∀ (v : Option (Fin f.1) → ↥(V lam : ZFSet.{u}))
        (xs : Fin f.2.1 → ↥(V lam : ZFSet.{u})),
        f.2.2.Realize (V_isHierarchy.incl lam ∘ v) (V_isHierarchy.incl lam ∘ xs) ↔
          f.2.2.Realize v xs := by
  obtain ⟨lam, hα, hl, h⟩ := hierarchy_reflection V_isHierarchy fs.toList α
  exact ⟨lam, hα, hl, fun f hf => h f (Finset.mem_toList.2 hf)⟩

/-- Reflection for a finite set of formulas with free variables indexed by Fin n. -/
theorem V_reflection_fin {n : ℕ} (fs : Finset (SetFormula (Fin n))) (α : Ordinal.{u}) :
    ∃ lam : Ordinal.{u}, α < lam ∧ IsLimitOrd lam ∧
      ∀ φ ∈ fs, ∀ a : Fin n → ↥(V lam : ZFSet.{u}),
        ClassSatisfies (Set.univ : ZFClass.{u}) φ (fun i => ⟨(a i).1, Set.mem_univ _⟩) ↔
          Satisfies (V lam) φ a := by
  let lift : SetFormula (Fin n) → SetFormula (Option (Fin n)) :=
    fun φ => φ.relabel some
  obtain ⟨lam, hα, hl, h⟩ :=
    hierarchy_reflection V_isHierarchy.{u} (fs.toList.map fun φ => ⟨n, 0, lift φ⟩) α
  refine ⟨lam, hα, hl, ?_⟩
  intro φ hφ a
  have hmem : (⟨n, 0, lift φ⟩ : ReflFormula) ∈
      fs.toList.map (fun φ => (⟨n, 0, lift φ⟩ : ReflFormula)) :=
    List.mem_map.2 ⟨φ, Finset.mem_toList.2 hφ, rfl⟩
  have hpos : (0 : Ordinal.{u}) < lam := lt_of_le_of_lt (by simp) hα
  have hempty : (∅ : ZFSet.{u}) ∈ (V lam : ZFSet.{u}) := by
    rw [mem_V_iff, ZFSet.rank_empty]
    exact hpos
  let v : Option (Fin n) → ↥(V lam : ZFSet.{u}) := assign ⟨∅, hempty⟩ a
  have hv := h ⟨n, 0, lift φ⟩ hmem v default
  have hd : (V_isHierarchy.incl lam ∘ (default : Fin 0 → ↥(V lam : ZFSet.{u}))) =
      (default : Fin 0 → ↥(Set.univ : ZFClass.{u})) := Subsingleton.elim _ _
  dsimp only at hv
  rw [hd] at hv
  change (lift φ).Realize (V_isHierarchy.incl lam ∘ v) ↔ (lift φ).Realize v at hv
  simp only [lift, Formula.realize_relabel] at hv
  exact hv

/-! ## Ordinal definability -/

/-- A description of a set by a stage, a formula, and finitely many ordinal parameters. -/
structure ODDescription where
  stage : Ordinal.{u}
  arity : ℕ
  formula : SetFormula (Option (Fin arity))
  params : Fin arity → Ordinal.{u}

/-- The ordinal parameters lie below the stage. -/
def ODDescription.Valid (d : ODDescription.{u}) : Prop :=
  ∀ i, d.params i < d.stage

/-- The description uniquely defines x as an element of its stage. -/
def ODDescription.Defines (d : ODDescription.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ h : d.Valid, x ∈ (V d.stage : ZFSet.{u}) ∧
    ∀ y : ↥(V d.stage : ZFSet.{u}),
      Satisfies (V d.stage) d.formula
        (assign y (fun i => ⟨(d.params i).toZFSet, toZFSet_mem_V_iff.2 (h i)⟩)) ↔
      y.1 = x

/-- x is ordinal definable at stage α. -/
def IsODAt (α : Ordinal.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ d : ODDescription.{u}, d.stage = α ∧ d.Defines x

/-- The class of ordinal definable sets. -/
def OD : ZFClass.{u} := {x | ∃ α : Ordinal.{u}, IsODAt α x}

theorem mem_OD {x : ZFSet.{u}} :
    x ∈ OD ↔ ∃ (α : Ordinal.{u}) (n : ℕ) (φ : SetFormula (Option (Fin n)))
      (β : Fin n → Ordinal.{u}) (hβ : ∀ i, β i < α),
      x ∈ (V α : ZFSet.{u}) ∧
      ∀ y : ↥(V α : ZFSet.{u}),
        Satisfies (V α) φ
          (assign y (fun i => ⟨(β i).toZFSet, toZFSet_mem_V_iff.2 (hβ i)⟩)) ↔ y.1 = x := by
  constructor
  · rintro ⟨α, ⟨d, rfl, h, hx, hd⟩⟩
    exact ⟨d.stage, d.arity, d.formula, d.params, h, hx, hd⟩
  · rintro ⟨α, n, φ, β, hβ, hx, hd⟩
    exact ⟨α, ⟨α, n, φ, β⟩, rfl, hβ, hx, hd⟩

theorem ODDescription.Defines.unique {d : ODDescription.{u}} {x y : ZFSet.{u}}
    (hx : d.Defines x) (hy : d.Defines y) : x = y := by
  obtain ⟨h, hxm, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  exact (hy ⟨x, hxm⟩).1 ((hx ⟨x, hxm⟩).2 rfl)

theorem OD_subset_universe : (OD : ZFClass.{u}) ⊆ Set.univ :=
  Set.subset_univ _

/-- Every ordinal is ordinal definable. -/
theorem ordinal_mem_OD (α : Ordinal.{u}) : α.toZFSet ∈ OD := by
  rw [mem_OD]
  refine ⟨α + 1, 1, eqFormula none (some 0), fun _ => α, fun _ => lt_add_one α,
    toZFSet_mem_V_iff.2 (lt_add_one α), ?_⟩
  intro y
  simp only [satisfies_eq, assign_none, assign_some]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The empty set is ordinal definable without parameters. -/
theorem empty_mem_OD : (∅ : ZFSet.{u}) ∈ OD := by
  have h := ordinal_mem_OD (0 : Ordinal.{u})
  simpa using h

/-! ## Transitive closure and hereditary ordinal definability -/

/-- Iterated unions: x, ⋃ x, ⋃ ⋃ x, and so on. -/
def iteratedUnion (x : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => x
  | n + 1 => ZFSet.sUnion (iteratedUnion x n)

/-- The transitive closure of x. -/
noncomputable def transClosure (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion (fun n : ULift.{u} ℕ => iteratedUnion x n.down)

theorem mem_transClosure {x y : ZFSet.{u}} :
    y ∈ transClosure x ↔ ∃ n : ℕ, y ∈ iteratedUnion x n := by
  rw [transClosure, ZFSet.mem_iUnion]
  exact ⟨fun ⟨n, h⟩ => ⟨n.down, h⟩, fun ⟨n, h⟩ => ⟨⟨n⟩, h⟩⟩

theorem subset_transClosure (x : ZFSet.{u}) : x ⊆ transClosure x :=
  fun _ hy => mem_transClosure.2 ⟨0, hy⟩

theorem transClosure_transitive (x : ZFSet.{u}) : (transClosure x).IsTransitive := by
  intro y hy z hz
  obtain ⟨n, hn⟩ := mem_transClosure.1 hy
  exact mem_transClosure.2 ⟨n + 1, ZFSet.mem_sUnion.2 ⟨y, hn, hz⟩⟩

theorem transClosure_subset {x t : ZFSet.{u}} (ht : t.IsTransitive) (hx : x ⊆ t) :
    transClosure x ⊆ t := by
  have h : ∀ n, iteratedUnion x n ⊆ t := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      intro z hz
      obtain ⟨y, hy, hz⟩ := ZFSet.mem_sUnion.1 hz
      exact ht y (ih hy) hz
  intro y hy
  obtain ⟨n, hn⟩ := mem_transClosure.1 hy
  exact h n hn

theorem transClosure_mono {x y : ZFSet.{u}} (h : x ⊆ y) :
    transClosure x ⊆ transClosure y :=
  transClosure_subset (transClosure_transitive y) (h.trans (subset_transClosure y))

theorem transClosure_mem {x y : ZFSet.{u}} (hy : y ∈ x) :
    transClosure y ⊆ transClosure x := by
  apply transClosure_subset (transClosure_transitive x)
  intro z hz
  exact transClosure_transitive x y (subset_transClosure x hy) hz

/-- The class of hereditarily ordinal definable sets. -/
def HOD : ZFClass.{u} :=
  {x | x ∈ OD ∧ ∀ y ∈ transClosure x, y ∈ OD}

theorem mem_HOD {x : ZFSet.{u}} :
    x ∈ HOD ↔ x ∈ OD ∧ ∀ y ∈ transClosure x, y ∈ OD :=
  Iff.rfl

theorem HOD_subset_OD : (HOD : ZFClass.{u}) ⊆ OD :=
  fun _ h => h.1

theorem HOD_subset_universe : (HOD : ZFClass.{u}) ⊆ Set.univ :=
  Set.subset_univ _

/-- HOD is transitive. -/
theorem HOD_transitive {x y : ZFSet.{u}} (hx : x ∈ HOD) (hy : y ∈ x) : y ∈ HOD :=
  ⟨hx.2 y (subset_transClosure x hy),
    fun z hz => hx.2 z (transClosure_mem hy hz)⟩

theorem mem_HOD_iff_hereditarily {x : ZFSet.{u}} :
    x ∈ HOD ↔ ZFSet.Hereditarily (fun y => y ∈ OD) x := by
  constructor
  · intro hx
    -- Every element of the transitive closure is hereditarily ordinal definable.
    have aux : ∀ z : ZFSet.{u}, z ∈ HOD → ZFSet.Hereditarily (fun y => y ∈ OD) z := by
      intro z
      induction z using ZFSet.inductionOn with
      | h z ih =>
        intro hz
        exact ZFSet.hereditarily_iff.2 ⟨hz.1, fun y hy => ih y hy (HOD_transitive hz hy)⟩
    exact aux x hx
  · intro hx
    refine ⟨hx.self, ?_⟩
    have aux : ∀ n : ℕ, ∀ y ∈ iteratedUnion x n,
        ZFSet.Hereditarily (fun y => y ∈ OD) y := by
      intro n
      induction n with
      | zero => exact fun y hy => hx.mem hy
      | succ n ih =>
        intro y hy
        obtain ⟨z, hz, hyz⟩ := ZFSet.mem_sUnion.1 hy
        exact (ih z hz).mem hyz
    intro y hy
    obtain ⟨n, hn⟩ := mem_transClosure.1 hy
    exact (aux n y hn).self

/-- An ordinal definable set whose elements are hereditarily ordinal definable is itself
hereditarily ordinal definable. -/
theorem mem_HOD_of_forall_mem {x : ZFSet.{u}} (hx : x ∈ OD)
    (h : ∀ y ∈ x, y ∈ HOD) : x ∈ HOD := by
  rw [mem_HOD_iff_hereditarily, ZFSet.hereditarily_iff]
  exact ⟨hx, fun y hy => mem_HOD_iff_hereditarily.1 (h y hy)⟩

theorem ordinal_mem_HOD (α : Ordinal.{u}) : α.toZFSet ∈ HOD := by
  induction α using Ordinal.lt_wf.induction with
  | ind α ih =>
    apply mem_HOD_of_forall_mem (ordinal_mem_OD α)
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    exact ih β hβ

theorem empty_mem_HOD : (∅ : ZFSet.{u}) ∈ HOD :=
  mem_HOD_of_forall_mem empty_mem_OD (fun y hy => (ZFSet.notMem_empty y hy).elim)

theorem HOD_infinity : (ZFSet.omega : ZFSet.{u}) ∈ HOD ∧
    (∅ : ZFSet.{u}) ∈ ZFSet.omega ∧
    ∀ y ∈ (ZFSet.omega : ZFSet.{u}), insert y y ∈ ZFSet.omega := by
  refine ⟨?_, ZFSet.omega_zero, fun _ hy => ZFSet.omega_succ hy⟩
  rw [← toZFSet_omega0]
  exact ordinal_mem_HOD _

theorem HOD_foundation {x : ZFSet.{u}} (hx : x ∈ HOD) (hne : x ≠ ∅) :
    ∃ y ∈ x, y ∈ HOD ∧ ∀ z ∈ y, z ∉ x := by
  obtain ⟨y, hy, hdisj⟩ := ZFSet.regularity x hne
  refine ⟨y, hy, HOD_transitive hx hy, fun z hzy hzx => ?_⟩
  have : z ∈ x ∩ y := ZFSet.mem_inter.2 ⟨hzx, hzy⟩
  rw [hdisj] at this
  exact ZFSet.notMem_empty z this

/-! ## Canonical well-ordering of OD -/

/-- Keys (α, code of φ, β₁, …, βₙ) for ordinal definitions. -/
abbrev ODKey := Ordinal.{u} × DescKey.{u}

/-- Lexicographic comparison of ordinal-definition keys. -/
def ODKeyLT : ODKey.{u} → ODKey.{u} → Prop :=
  Prod.Lex (· < ·) DescKeyLT

instance ODKeyLT_isWellOrder : IsWellOrder ODKey.{u} ODKeyLT := by
  unfold ODKeyLT
  infer_instance

/-- The key of an ordinal definition. -/
def ODDescription.key (d : ODDescription.{u}) : ODKey.{u} :=
  (d.stage, (formulaCode d.formula, ⟨d.arity, d.params⟩))

theorem ODDescription.key_injective :
    Function.Injective (ODDescription.key : ODDescription.{u} → ODKey.{u}) := by
  rintro ⟨α, n, φ, β⟩ ⟨α', m, ψ, γ⟩ h
  simp only [ODDescription.key, Prod.mk.injEq] at h
  obtain ⟨rfl, hφ, hp⟩ := h
  have he := formulaCode_injective hφ
  cases he
  cases hp
  rfl

/-- Every nonempty collection of ordinal-definition keys has a least key. -/
theorem ODKey_exists_least {S : Set ODKey.{u}} (hS : S.Nonempty) :
    ∃ k ∈ S, ∀ l ∈ S, ¬ ODKeyLT l k :=
  (IsWellOrder.wf (r := ODKeyLT.{u})).has_min S hS

theorem exists_ODDescription {x : ZFSet.{u}} (hx : x ∈ OD) :
    ∃ d : ODDescription.{u}, d.Defines x := by
  obtain ⟨_, d, _, hd⟩ := hx
  exact ⟨d, hd⟩

theorem exists_least_ODDescription {x : ZFSet.{u}} (hx : x ∈ OD) :
    ∃ d : ODDescription.{u}, d.Defines x ∧
      ∀ e : ODDescription.{u}, e.Defines x → ¬ ODKeyLT e.key d.key := by
  obtain ⟨d, hd⟩ := exists_ODDescription hx
  obtain ⟨k, ⟨e, he, rfl⟩, hmin⟩ :=
    ODKey_exists_least (S := {k | ∃ e : ODDescription.{u}, e.Defines x ∧ e.key = k})
      ⟨d.key, d, hd, rfl⟩
  exact ⟨e, he, fun f hf => hmin f.key ⟨f, hf, rfl⟩⟩

/-- The lexicographically least description of an ordinal definable set. -/
noncomputable def canonicalODDescription {x : ZFSet.{u}} (hx : x ∈ OD) :
    ODDescription.{u} :=
  Classical.choose (exists_least_ODDescription hx)

theorem canonicalODDescription_spec {x : ZFSet.{u}} (hx : x ∈ OD) :
    (canonicalODDescription hx).Defines x ∧
      ∀ e : ODDescription.{u}, e.Defines x →
        ¬ ODKeyLT e.key (canonicalODDescription hx).key :=
  Classical.choose_spec (exists_least_ODDescription hx)

/-- The canonical key of an ordinal definable set. -/
noncomputable def canonicalODKey (x : ZFSet.{u}) : ODKey.{u} :=
  open Classical in
  if hx : x ∈ OD then (canonicalODDescription hx).key else (0, (0, ⟨0, Fin.elim0⟩))

theorem canonicalODKey_eq {x : ZFSet.{u}} (hx : x ∈ OD) :
    canonicalODKey x = (canonicalODDescription hx).key := by
  simp [canonicalODKey, hx]

theorem canonicalODKey_injective {x y : ZFSet.{u}} (hx : x ∈ OD) (hy : y ∈ OD)
    (h : canonicalODKey x = canonicalODKey y) : x = y := by
  rw [canonicalODKey_eq hx, canonicalODKey_eq hy] at h
  have he := ODDescription.key_injective h
  have hdx := (canonicalODDescription_spec hx).1
  have hdy := (canonicalODDescription_spec hy).1
  rw [he] at hdx
  exact hdx.unique hdy

/-- The canonical ordering of ordinal definable sets. -/
def ODOrder (x y : ZFSet.{u}) : Prop :=
  ODKeyLT (canonicalODKey x) (canonicalODKey y)

instance ODOrder_isWellOrder :
    IsWellOrder ↥(OD : ZFClass.{u}) (fun x y => ODOrder x.1 y.1) where
  wf := InvImage.wf (fun x : ↥(OD : ZFClass.{u}) => canonicalODKey x.1)
    (IsWellOrder.wf (r := ODKeyLT))
  trichotomous x y hxy hyx := by
    apply Subtype.ext
    apply canonicalODKey_injective x.2 y.2
    exact Std.Trichotomous.trichotomous (r := ODKeyLT) _ _ hxy hyx

instance ODOrder_HOD_isWellOrder :
    IsWellOrder ↥(HOD : ZFClass.{u}) (fun x y => ODOrder x.1 y.1) where
  wf := InvImage.wf (fun x : ↥(HOD : ZFClass.{u}) => canonicalODKey x.1)
    (IsWellOrder.wf (r := ODKeyLT))
  trichotomous x y hxy hyx := by
    apply Subtype.ext
    apply canonicalODKey_injective x.2.1 y.2.1
    exact Std.Trichotomous.trichotomous (r := ODKeyLT) _ _ hxy hyx

theorem exists_least_OD {y : ZFSet.{u}} (h : ∃ z, z ∈ y ∧ z ∈ OD) :
    ∃ z, z ∈ y ∧ z ∈ OD ∧ ∀ w ∈ y, w ∈ OD → ¬ ODOrder w z := by
  obtain ⟨z, hz, hzOD⟩ := h
  obtain ⟨k, ⟨w, hw, hwOD, rfl⟩, hmin⟩ :=
    ODKey_exists_least
      (S := {k | ∃ w, w ∈ y ∧ w ∈ OD ∧ canonicalODKey w = k})
      ⟨canonicalODKey z, z, hz, hzOD, rfl⟩
  exact ⟨w, hw, hwOD, fun v hv hvOD => hmin _ ⟨v, hv, hvOD, rfl⟩⟩

/-- The canonically least ordinal definable element of a set, or the empty set if none exists. -/
noncomputable def odChoice (y : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if h : ∃ z, z ∈ y ∧ z ∈ OD then Classical.choose (exists_least_OD h) else ∅

theorem odChoice_spec {y : ZFSet.{u}} (h : ∃ z, z ∈ y ∧ z ∈ OD) :
    odChoice y ∈ y ∧ odChoice y ∈ OD ∧
      ∀ w ∈ y, w ∈ OD → ¬ ODOrder w (odChoice y) := by
  classical
  unfold odChoice
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_least_OD h)

/-- Choice on OD: every nonempty set of ordinal definable sets has a canonically least element. -/
theorem OD_choice {y : ZFSet.{u}} (hy : ∀ z ∈ y, z ∈ OD) (hne : y ≠ ∅) :
    odChoice y ∈ y ∧ ∀ w ∈ y, odChoice y = w ∨ ODOrder (odChoice y) w := by
  have hex : ∃ z, z ∈ y ∧ z ∈ OD := by
    by_contra hn
    push Not at hn
    apply hne
    ext z
    simp only [ZFSet.notMem_empty, iff_false]
    intro hz
    exact hn z hz (hy z hz)
  obtain ⟨h1, h2, h3⟩ := odChoice_spec hex
  refine ⟨h1, fun w hw => ?_⟩
  by_cases he : odChoice y = w
  · exact Or.inl he
  · right
    by_contra hn
    have hk : canonicalODKey (odChoice y) = canonicalODKey w :=
      Std.Trichotomous.trichotomous (r := ODKeyLT) _ _ hn (h3 w hw (hy w hw))
    exact he (canonicalODKey_injective h2 (hy w hw) hk)

/-- The assertion V = HOD. -/
def VEqualsHOD : Prop :=
  ∀ x : ZFSet.{u}, x ∈ HOD

/-- If V = HOD, the canonical ordering well-orders the whole universe. -/
theorem VEqualsHOD_wellOrder (h : VEqualsHOD.{u}) :
    IsWellOrder ZFSet.{u} ODOrder where
  wf := InvImage.wf canonicalODKey (IsWellOrder.wf (r := ODKeyLT))
  trichotomous x y hxy hyx :=
    canonicalODKey_injective (h x).1 (h y).1
      (Std.Trichotomous.trichotomous (r := ODKeyLT) _ _ hxy hyx)

/-- If V = HOD, every set has a canonical choice function. -/
theorem VEqualsHOD_choice (h : VEqualsHOD.{u}) (x : ZFSet.{u}) :
    ∃ c : ZFSet.{u} → ZFSet.{u}, ∀ y ∈ x, y ≠ ∅ →
      c y ∈ y ∧ ∀ z ∈ y, c y = z ∨ ODOrder (c y) z :=
  by
  refine ⟨odChoice, ?_⟩
  intro y _ hy
  exact OD_choice (y := y) (fun z _ => (h z).1) hy

end ImOdLc
