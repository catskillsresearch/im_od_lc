module

public import ImOdLc.Scott1961

/-!
# Reflection, ordinal definability, and hereditary ordinal definability

The Lévy reflection theorem, the class OD of sets definable over some V_α from finitely many
ordinals, and the transitive class HOD.

Union is proved for all of OD and HOD. Pairing is proved for definitions at a common limit
stage, and for arbitrary sets definable over the whole universe. The inclusion L ⊆ HOD is
reduced to the assertion that every constructible set is ordinal definable.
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

/-! ## Closure under definable operations at a common stage -/

/-- The ordinal parameters of a description, as elements of its stage. -/
noncomputable def ordinalParams {α : Ordinal.{u}} {n : ℕ} (β : Fin n → Ordinal.{u})
    (hβ : ∀ i, β i < α) : Fin n → ↥(V α : ZFSet.{u}) :=
  fun i => ⟨(β i).toZFSet, toZFSet_mem_V_iff.2 (hβ i)⟩

/-- A unary operation described by a first-order formula preserves ordinal definability
at the same stage. -/
theorem IsODAt.unary {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : IsODAt α x)
    (R : SetFormula (Fin 2)) (w : ZFSet.{u}) (hw : w ∈ (V α : ZFSet.{u}))
    (hR : ∀ y z : ↥(V α : ZFSet.{u}), z.1 = x →
      (Satisfies (V α) R ![y, z] ↔ y.1 = w)) :
    IsODAt α w := by
  obtain ⟨⟨γ, n, φ, β⟩, hγ, hβ, hxm, hφ⟩ := hx
  dsimp only at hγ hβ hxm hφ
  subst γ
  let r : Option (Fin n) → Option (Fin n) ⊕ Unit :=
    fun i => i.elim (Sum.inr ()) (fun k => Sum.inl (some k))
  let s : Fin 2 → Option (Fin n) ⊕ Unit :=
    ![Sum.inl none, Sum.inr ()]
  let ψ : SetFormula (Option (Fin n)) :=
    exFormula (φ.relabel r ⊓ R.relabel s)
  refine ⟨⟨α, n, ψ, β⟩, rfl, hβ, hw, ?_⟩
  intro y
  let p := ordinalParams β hβ
  change Satisfies (V α) ψ (assign y p) ↔ y.1 = w
  have hr : ∀ z : ↥(V α : ZFSet.{u}),
      (Sum.elim (assign y p) (fun _ : Unit => z)) ∘ r = assign z p := by
    intro z
    funext i
    cases i <;> rfl
  have hs : ∀ z : ↥(V α : ZFSet.{u}),
      (Sum.elim (assign y p) (fun _ : Unit => z)) ∘ s = ![y, z] := by
    intro z
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  simp only [ψ, Satisfies, realize_exFormula, Formula.realize_inf, Formula.realize_relabel,
    hr, hs]
  constructor
  · rintro ⟨z, hz, hRz⟩
    exact (hR y z ((hφ z).1 hz)).1 hRz
  · intro hy
    exact ⟨⟨x, hxm⟩, (hφ ⟨x, hxm⟩).2 rfl, (hR y ⟨x, hxm⟩ rfl).2 hy⟩

/-- Concatenation of two finite tuples of ordinal parameters. -/
def joinParams {n m : ℕ} (β : Fin n → Ordinal.{u}) (γ : Fin m → Ordinal.{u}) :
    Fin (n + m) → Ordinal.{u} :=
  Fin.append β γ

/-- A binary operation described by a first-order formula preserves ordinal definability
when both inputs are ordinal definable at the same stage. -/
theorem IsODAt.binary {α : Ordinal.{u}} {x₁ x₂ : ZFSet.{u}}
    (hx₁ : IsODAt α x₁) (hx₂ : IsODAt α x₂)
    (R : SetFormula (Fin 3)) (w : ZFSet.{u}) (hw : w ∈ (V α : ZFSet.{u}))
    (hR : ∀ y z₁ z₂ : ↥(V α : ZFSet.{u}), z₁.1 = x₁ → z₂.1 = x₂ →
      (Satisfies (V α) R ![y, z₁, z₂] ↔ y.1 = w)) :
    IsODAt α w := by
  obtain ⟨⟨γ₁, n, φ₁, β₁⟩, hγ₁, hβ₁, hx₁m, hφ₁⟩ := hx₁
  obtain ⟨⟨γ₂, m, φ₂, β₂⟩, hγ₂, hβ₂, hx₂m, hφ₂⟩ := hx₂
  dsimp only at hγ₁ hβ₁ hx₁m hφ₁ hγ₂ hβ₂ hx₂m hφ₂
  subst γ₁
  subst γ₂
  let β := joinParams β₁ β₂
  have hβ : ∀ i, β i < α := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [β, joinParams] using hβ₁ j
    · simpa [β, joinParams] using hβ₂ j
  let A := Option (Fin (n + m))
  let B := (A ⊕ Unit) ⊕ Unit
  let r₁ : Option (Fin n) → B :=
    fun i => i.elim (Sum.inl (Sum.inr ())) (fun k => Sum.inl (Sum.inl (some (Fin.castAdd m k))))
  let r₂ : Option (Fin m) → B :=
    fun i => i.elim (Sum.inr ()) (fun k => Sum.inl (Sum.inl (some (Fin.natAdd n k))))
  let s : Fin 3 → B :=
    ![Sum.inl (Sum.inl none), Sum.inl (Sum.inr ()), Sum.inr ()]
  let ψ : SetFormula A :=
    exFormula (exFormula (φ₁.relabel r₁ ⊓ φ₂.relabel r₂ ⊓ R.relabel s))
  refine ⟨⟨α, n + m, ψ, β⟩, rfl, hβ, hw, ?_⟩
  intro y
  let p := ordinalParams β hβ
  change Satisfies (V α) ψ (assign y p) ↔ y.1 = w
  let env : ↥(V α : ZFSet.{u}) → ↥(V α : ZFSet.{u}) → B → ↥(V α : ZFSet.{u}) :=
    fun z₁ z₂ => Sum.elim (Sum.elim (assign y p) (fun _ : Unit => z₁)) (fun _ : Unit => z₂)
  have hr₁ : ∀ z₁ z₂, env z₁ z₂ ∘ r₁ = assign z₁ (ordinalParams β₁ hβ₁) := by
    intro z₁ z₂
    funext i
    cases i with
    | none => rfl
    | some k =>
      apply Subtype.ext
      simp [env, r₁, p, ordinalParams, β, joinParams]
  have hr₂ : ∀ z₁ z₂, env z₁ z₂ ∘ r₂ = assign z₂ (ordinalParams β₂ hβ₂) := by
    intro z₁ z₂
    funext i
    cases i with
    | none => rfl
    | some k =>
      apply Subtype.ext
      simp [env, r₂, p, ordinalParams, β, joinParams]
  have hs : ∀ z₁ z₂, env z₁ z₂ ∘ s = ![y, z₁, z₂] := by
    intro z₁ z₂
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  simp only [ψ, Satisfies, realize_exFormula, Formula.realize_inf, Formula.realize_relabel]
  change (∃ z₁ z₂, ((φ₁.Realize (env z₁ z₂ ∘ r₁) ∧ φ₂.Realize (env z₁ z₂ ∘ r₂)) ∧
    R.Realize (env z₁ z₂ ∘ s))) ↔ y.1 = w
  simp only [hr₁, hr₂, hs]
  constructor
  · rintro ⟨z₁, z₂, ⟨h1, h2⟩, h3⟩
    exact (hR y z₁ z₂ ((hφ₁ z₁).1 h1) ((hφ₂ z₂).1 h2)).1 h3
  · intro hy
    exact ⟨⟨x₁, hx₁m⟩, ⟨x₂, hx₂m⟩,
      ⟨(hφ₁ _).2 rfl, (hφ₂ _).2 rfl⟩, (hR y _ _ rfl rfl).2 hy⟩

/-- The formula asserting that variable 0 is the union of variable 1. -/
noncomputable def unionFormula : SetFormula (Fin 2) :=
  allFormula ((memFormula (Sum.inr ()) (Sum.inl 0)).iff
    (exFormula (memFormula (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊓
      memFormula (Sum.inr ()) (Sum.inl (Sum.inl 1)))))

/-- The formula asserting that variable 0 is the unordered pair of variables 1 and 2. -/
noncomputable def pairFormula : SetFormula (Fin 3) :=
  allFormula ((memFormula (Sum.inr ()) (Sum.inl 0)).iff
    (eqFormula (Sum.inr ()) (Sum.inl 1) ⊔ eqFormula (Sum.inr ()) (Sum.inl 2)))

/-- The formula asserting that variable 0 is the power set of variable 1. -/
noncomputable def powerFormula : SetFormula (Fin 2) :=
  allFormula ((memFormula (Sum.inr ()) (Sum.inl 0)).iff
    (subsetFormula (Sum.inr ()) (Sum.inl 1)))

theorem realize_unionFormula {M : ZFSet.{u}} (hM : M.IsTransitive) (y z : M) :
    Satisfies M unionFormula ![y, z] ↔ y.1 = ZFSet.sUnion z.1 := by
  simp only [Satisfies, unionFormula, realize_allFormula, realize_exFormula,
    Formula.realize_iff, Formula.realize_inf, realize_memFormula,
    Sum.elim_inl, Sum.elim_inr]
  change (∀ w : M, w.1 ∈ y.1 ↔ ∃ t : M, w.1 ∈ t.1 ∧ t.1 ∈ z.1) ↔ _
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hw
      obtain ⟨t, ht1, ht2⟩ := (h ⟨w, hM _ y.2 hw⟩).1 hw
      exact ⟨t.1, ht2, ht1⟩
    · rintro ⟨t, ht, hw⟩
      have htM := hM _ z.2 ht
      exact (h ⟨w, hM _ htM hw⟩).2 ⟨⟨t, htM⟩, hw, ht⟩
  · intro h w
    rw [h, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨t, ht, hw⟩
      exact ⟨⟨t, hM _ z.2 ht⟩, hw, ht⟩
    · rintro ⟨t, hw, ht⟩
      exact ⟨t.1, ht, hw⟩

theorem realize_pairFormula {M : ZFSet.{u}} (hM : M.IsTransitive) (y z₁ z₂ : M) :
    Satisfies M pairFormula ![y, z₁, z₂] ↔ y.1 = ({z₁.1, z₂.1} : ZFSet.{u}) := by
  simp only [Satisfies, pairFormula, realize_allFormula, Formula.realize_iff,
    Formula.realize_sup, realize_memFormula, realize_eqFormula,
    Sum.elim_inl, Sum.elim_inr]
  change (∀ w : M, w.1 ∈ y.1 ↔ w = z₁ ∨ w = z₂) ↔ _
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_pair]
    constructor
    · intro hw
      rcases (h ⟨w, hM _ y.2 hw⟩).1 hw with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h1)
    · rintro (rfl | rfl)
      · exact (h z₁).2 (Or.inl rfl)
      · exact (h z₂).2 (Or.inr rfl)
  · intro h w
    rw [h, ZFSet.mem_pair]
    exact or_congr ⟨Subtype.ext, congrArg Subtype.val⟩ ⟨Subtype.ext, congrArg Subtype.val⟩

theorem realize_powerFormula {M : ZFSet.{u}} (hM : M.IsTransitive) (y z : M) :
    Satisfies M powerFormula ![y, z] ↔
      ∀ w : M, w.1 ∈ y.1 ↔ w.1 ⊆ z.1 := by
  simp only [Satisfies, powerFormula, realize_allFormula, Formula.realize_iff,
    realize_memFormula, realize_subsetFormula hM, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- OD is closed under union. -/
theorem OD_union {x : ZFSet.{u}} (hx : x ∈ OD) : ZFSet.sUnion x ∈ OD := by
  obtain ⟨α, hα⟩ := hx
  have hxm : x ∈ (V α : ZFSet.{u}) := by
    obtain ⟨d, rfl, _, h, _⟩ := hα
    exact h
  refine ⟨α, hα.unary unionFormula _ (union_mem_V hxm) ?_⟩
  intro y z hz
  rw [realize_unionFormula (ZFSet.isTransitive_vonNeumann α), hz]

/-- HOD is closed under union. -/
theorem HOD_union {x : ZFSet.{u}} (hx : x ∈ HOD) : ZFSet.sUnion x ∈ HOD := by
  apply mem_HOD_of_forall_mem (OD_union hx.1)
  intro y hy
  obtain ⟨z, hz, hyz⟩ := ZFSet.mem_sUnion.1 hy
  exact HOD_transitive (HOD_transitive hx hz) hyz

/-- Pairing preserves ordinal definability for sets defined at a common limit stage. -/
theorem IsODAt.pair {α : Ordinal.{u}} (hα : IsLimitOrd α) {x y : ZFSet.{u}}
    (hx : IsODAt α x) (hy : IsODAt α y) : IsODAt α ({x, y} : ZFSet.{u}) := by
  have mem : ∀ {a : ZFSet.{u}}, IsODAt α a → a ∈ (V α : ZFSet.{u}) := by
    rintro a ⟨d, rfl, _, h, _⟩
    exact h
  apply hx.binary hy pairFormula _ (limit_pair_mem hα (mem hx) (mem hy))
  intro w z₁ z₂ h1 h2
  rw [realize_pairFormula (ZFSet.isTransitive_vonNeumann α), h1, h2]

theorem HOD_pair_of_common_stage {α : Ordinal.{u}} (hα : IsLimitOrd α)
    {x y : ZFSet.{u}} (hx : x ∈ HOD) (hy : y ∈ HOD)
    (hxα : IsODAt α x) (hyα : IsODAt α y) : ({x, y} : ZFSet.{u}) ∈ HOD := by
  apply mem_HOD_of_forall_mem ⟨α, hxα.pair hα hyα⟩
  intro z hz
  rcases ZFSet.mem_pair.1 hz with rfl | rfl
  · exact hx
  · exact hy

/-- The full power set of an ordinal definable set is ordinal definable whenever it belongs
to the stage at which the set is defined. -/
theorem OD_powerset_of_stage {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : IsODAt α x)
    (hp : ZFSet.powerset x ∈ (V α : ZFSet.{u})) : ZFSet.powerset x ∈ OD := by
  refine ⟨α, hx.unary powerFormula _ hp ?_⟩
  intro y z hz
  rw [realize_powerFormula (ZFSet.isTransitive_vonNeumann α), hz]
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_powerset]
    constructor
    · intro hw
      exact (h ⟨w, V_transitive y.2 hw⟩).1 hw
    · intro hw
      have hwm : w ∈ (V α : ZFSet.{u}) :=
        V_transitive hp (ZFSet.mem_powerset.2 hw)
      exact (h ⟨w, hwm⟩).2 hw
  · intro h w
    rw [h, ZFSet.mem_powerset]

/-! ## Definitions over the whole universe -/

/-- The universal class of sets. -/
abbrev UniverseClass : ZFClass.{u} := Set.univ

/-- A set viewed as an element of the universal class. -/
def univElem (x : ZFSet.{u}) : ↥(UniverseClass : ZFClass.{u}) :=
  ⟨x, Set.mem_univ _⟩

/-- x is uniquely definable over the whole universe from finitely many ordinals. -/
def IsGloballyOD (x : ZFSet.{u}) : Prop :=
  ∃ (n : ℕ) (φ : SetFormula (Option (Fin n))) (β : Fin n → Ordinal.{u}),
    ∀ y : ZFSet.{u},
      ClassSatisfies UniverseClass φ
        (assign (univElem y) (fun i => univElem (β i).toZFSet)) ↔ y = x

/-- By reflection, every set uniquely definable over the universe from ordinals is ordinal
definable. -/
theorem IsGloballyOD.mem_OD {x : ZFSet.{u}} (hx : IsGloballyOD x) : x ∈ OD := by
  obtain ⟨n, φ, β, hφ⟩ := hx
  let α : Ordinal.{u} :=
    max (x.rank + 1) (⨆ i : ULift.{u} (Fin n), β i.down + 1)
  obtain ⟨lam, hα, _, href⟩ := hierarchy_reflection_single V_isHierarchy.{u} φ α
  have hxlam : x ∈ (V lam : ZFSet.{u}) := by
    rw [mem_V_iff]
    exact (lt_add_one _).trans_le ((le_max_left _ _).trans hα.le)
  have hβ : ∀ i, β i < lam := by
    intro i
    have h1 : β i + 1 ≤ ⨆ j : ULift.{u} (Fin n), β j.down + 1 :=
      Ordinal.le_iSup (fun j : ULift.{u} (Fin n) => β j.down + 1) ⟨i⟩
    exact (lt_add_one _).trans_le (h1.trans ((le_max_right _ _).trans hα.le))
  apply ImOdLc.mem_OD.2
  refine ⟨lam, n, φ, β, hβ, hxlam, ?_⟩
  intro y
  have h := href (assign y (ordinalParams β hβ))
  have he : V_isHierarchy.incl lam ∘ assign y (ordinalParams β hβ) =
      assign (univElem y.1) (fun i => univElem (β i).toZFSet) := by
    funext i
    cases i <;> rfl
  rw [he] at h
  exact h.symm.trans (hφ y.1)

/-- Every ordinal is uniquely definable over the universe. -/
theorem ordinal_isGloballyOD (α : Ordinal.{u}) : IsGloballyOD α.toZFSet := by
  refine ⟨1, eqFormula none (some 0), fun _ => α, ?_⟩
  intro y
  simp only [ClassSatisfies, realize_eqFormula, assign_none, assign_some]
  exact ⟨fun h => congrArg Subtype.val h, fun h => congrArg univElem h⟩

/-- A unary operation expressed by a formula preserves global ordinal definability. -/
theorem IsGloballyOD.unary {x : ZFSet.{u}} (hx : IsGloballyOD x)
    (R : SetFormula (Fin 2)) (w : ZFSet.{u})
    (hR : ∀ y : ZFSet.{u},
      ClassSatisfies UniverseClass R ![univElem y, univElem x] ↔ y = w) :
    IsGloballyOD w := by
  obtain ⟨n, φ, β, hφ⟩ := hx
  let r : Option (Fin n) → Option (Fin n) ⊕ Unit :=
    fun i => i.elim (Sum.inr ()) (fun k => Sum.inl (some k))
  let s : Fin 2 → Option (Fin n) ⊕ Unit := ![Sum.inl none, Sum.inr ()]
  refine ⟨n, exFormula (φ.relabel r ⊓ R.relabel s), β, ?_⟩
  intro y
  let p : Fin n → ↥(UniverseClass : ZFClass.{u}) := fun i => univElem (β i).toZFSet
  have hr : ∀ z : ↥(UniverseClass : ZFClass.{u}),
      (Sum.elim (assign (univElem y) p) (fun _ : Unit => z)) ∘ r = assign z p := by
    intro z
    funext i
    cases i <;> rfl
  have hs : ∀ z : ↥(UniverseClass : ZFClass.{u}),
      (Sum.elim (assign (univElem y) p) (fun _ : Unit => z)) ∘ s = ![univElem y, z] := by
    intro z
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  change (exFormula (φ.relabel r ⊓ R.relabel s)).Realize (assign (univElem y) p) ↔ _
  simp only [realize_exFormula, Formula.realize_inf, Formula.realize_relabel, hr, hs]
  constructor
  · rintro ⟨z, hz, hRz⟩
    have he : z.1 = x := (hφ z.1).1 hz
    have hz' : z = univElem x := Subtype.ext he
    rw [hz'] at hRz
    exact (hR y).1 hRz
  · intro hy
    exact ⟨univElem x, (hφ x).2 rfl, (hR y).2 hy⟩

/-- A binary operation expressed by a formula preserves global ordinal definability. -/
theorem IsGloballyOD.binary {x₁ x₂ : ZFSet.{u}}
    (hx₁ : IsGloballyOD x₁) (hx₂ : IsGloballyOD x₂)
    (R : SetFormula (Fin 3)) (w : ZFSet.{u})
    (hR : ∀ y : ZFSet.{u},
      ClassSatisfies UniverseClass R ![univElem y, univElem x₁, univElem x₂] ↔ y = w) :
    IsGloballyOD w := by
  obtain ⟨n, φ₁, β₁, hφ₁⟩ := hx₁
  obtain ⟨m, φ₂, β₂, hφ₂⟩ := hx₂
  let β := joinParams β₁ β₂
  let A := Option (Fin (n + m))
  let B := (A ⊕ Unit) ⊕ Unit
  let r₁ : Option (Fin n) → B :=
    fun i => i.elim (Sum.inl (Sum.inr ())) (fun k => Sum.inl (Sum.inl (some (Fin.castAdd m k))))
  let r₂ : Option (Fin m) → B :=
    fun i => i.elim (Sum.inr ()) (fun k => Sum.inl (Sum.inl (some (Fin.natAdd n k))))
  let s : Fin 3 → B :=
    ![Sum.inl (Sum.inl none), Sum.inl (Sum.inr ()), Sum.inr ()]
  refine ⟨n + m, exFormula (exFormula (φ₁.relabel r₁ ⊓ φ₂.relabel r₂ ⊓ R.relabel s)), β, ?_⟩
  intro y
  let U := ↥(UniverseClass : ZFClass.{u})
  let p : Fin (n + m) → U := fun i => univElem (β i).toZFSet
  let p₁ : Fin n → U := fun i => univElem (β₁ i).toZFSet
  let p₂ : Fin m → U := fun i => univElem (β₂ i).toZFSet
  let env : U → U → B → U := fun z₁ z₂ =>
    Sum.elim (Sum.elim (assign (univElem y) p) (fun _ : Unit => z₁)) (fun _ : Unit => z₂)
  have hr₁ : ∀ z₁ z₂, env z₁ z₂ ∘ r₁ = assign z₁ p₁ := by
    intro z₁ z₂
    funext i
    cases i with
    | none => rfl
    | some k =>
      apply Subtype.ext
      simp [env, r₁, p, p₁, β, joinParams, univElem]
  have hr₂ : ∀ z₁ z₂, env z₁ z₂ ∘ r₂ = assign z₂ p₂ := by
    intro z₁ z₂
    funext i
    cases i with
    | none => rfl
    | some k =>
      apply Subtype.ext
      simp [env, r₂, p, p₂, β, joinParams, univElem]
  have hs : ∀ z₁ z₂, env z₁ z₂ ∘ s = ![univElem y, z₁, z₂] := by
    intro z₁ z₂
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  change (exFormula (exFormula (φ₁.relabel r₁ ⊓ φ₂.relabel r₂ ⊓ R.relabel s))).Realize
    (assign (univElem y) p) ↔ _
  simp only [realize_exFormula, Formula.realize_inf, Formula.realize_relabel]
  change (∃ z₁ z₂, (φ₁.Realize (env z₁ z₂ ∘ r₁) ∧ φ₂.Realize (env z₁ z₂ ∘ r₂)) ∧
    R.Realize (env z₁ z₂ ∘ s)) ↔ _
  simp only [hr₁, hr₂, hs]
  constructor
  · rintro ⟨z₁, z₂, ⟨h1, h2⟩, h3⟩
    have e1 : z₁ = univElem x₁ := Subtype.ext ((hφ₁ z₁.1).1 h1)
    have e2 : z₂ = univElem x₂ := Subtype.ext ((hφ₂ z₂.1).1 h2)
    rw [e1, e2] at h3
    exact (hR y).1 h3
  · intro hy
    exact ⟨univElem x₁, univElem x₂, ⟨(hφ₁ _).2 rfl, (hφ₂ _).2 rfl⟩, (hR y).2 hy⟩

/-- Globally ordinal definable sets are closed under unordered pairing. -/
theorem IsGloballyOD.pair {x y : ZFSet.{u}} (hx : IsGloballyOD x) (hy : IsGloballyOD y) :
    IsGloballyOD ({x, y} : ZFSet.{u}) := by
  apply hx.binary hy pairFormula
  intro w
  simp only [ClassSatisfies, pairFormula, realize_allFormula, Formula.realize_iff,
    Formula.realize_sup, realize_memFormula, realize_eqFormula, Sum.elim_inl, Sum.elim_inr]
  change (∀ z : ↥(UniverseClass : ZFClass.{u}),
    z.1 ∈ w ↔ z = univElem x ∨ z = univElem y) ↔ _
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      rcases (h (univElem z)).1 hz with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h1)
    · rintro (rfl | rfl)
      · exact (h _).2 (Or.inl rfl)
      · exact (h _).2 (Or.inr rfl)
  · rintro rfl z
    rw [ZFSet.mem_pair]
    have aux : ∀ a : ZFSet.{u}, z.1 = a ↔ z = univElem a :=
      fun a => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    exact or_congr (aux x) (aux y)

/-- Globally ordinal definable sets are closed under union. -/
theorem IsGloballyOD.union {x : ZFSet.{u}} (hx : IsGloballyOD x) :
    IsGloballyOD (ZFSet.sUnion x) := by
  apply hx.unary unionFormula
  intro w
  simp only [ClassSatisfies, unionFormula, realize_allFormula, realize_exFormula,
    Formula.realize_iff, Formula.realize_inf, realize_memFormula,
    Sum.elim_inl, Sum.elim_inr]
  change (∀ z : ↥(UniverseClass : ZFClass.{u}), z.1 ∈ w ↔
    ∃ t : ↥(UniverseClass : ZFClass.{u}), z.1 ∈ t.1 ∧ t.1 ∈ x) ↔ _
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      obtain ⟨t, h1, h2⟩ := (h (univElem z)).1 hz
      exact ⟨t.1, h2, h1⟩
    · rintro ⟨t, h1, h2⟩
      exact (h (univElem z)).2 ⟨univElem t, h2, h1⟩
  · rintro rfl z
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨t, h1, h2⟩ => ⟨univElem t, h2, h1⟩,
      fun ⟨t, h1, h2⟩ => ⟨t.1, h2, h1⟩⟩

/-- Globally ordinal definable sets are closed under power sets. -/
theorem IsGloballyOD.powerset {x : ZFSet.{u}} (hx : IsGloballyOD x) :
    IsGloballyOD (ZFSet.powerset x) := by
  apply hx.unary powerFormula
  intro w
  simp only [ClassSatisfies, powerFormula, subsetFormula, realize_allFormula,
    Formula.realize_iff, Formula.realize_imp, realize_memFormula,
    Sum.elim_inl, Sum.elim_inr]
  change (∀ z : ↥(UniverseClass : ZFClass.{u}), z.1 ∈ w ↔
    ∀ t : ↥(UniverseClass : ZFClass.{u}), t.1 ∈ z.1 → t.1 ∈ x) ↔ _
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_powerset]
    constructor
    · intro hz t ht
      exact (h (univElem z)).1 hz (univElem t) ht
    · intro hz
      exact (h (univElem z)).2 (fun t ht => hz ht)
  · rintro rfl z
    rw [ZFSet.mem_powerset]
    exact ⟨fun h t ht => h ht, fun h t ht => h (univElem t) ht⟩

/-- The unordered pair of any two globally ordinal definable sets belongs to OD. -/
theorem pair_mem_OD_of_globally {x y : ZFSet.{u}}
    (hx : IsGloballyOD x) (hy : IsGloballyOD y) : ({x, y} : ZFSet.{u}) ∈ OD :=
  (hx.pair hy).mem_OD


/-- The transitive closure of a constructible set consists of constructible sets. -/
theorem transClosure_subset_L {x y : ZFSet.{u}} (hx : x ∈ L) (hy : y ∈ transClosure x) :
    y ∈ L := by
  have hc : ∀ n : ℕ, ∀ z ∈ iteratedUnion x n, z ∈ L := by
    intro n
    induction n with
    | zero => exact fun z hz => L_transitive hx hz
    | succ n ih =>
      intro z hz
      obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.1 hz
      exact L_transitive (ih w hw) hzw
  obtain ⟨n, hn⟩ := mem_transClosure.1 hy
  exact hc n y hn

/-- If every constructible set is ordinal definable, then L is contained in HOD. -/
theorem L_subset_HOD_of_subset_OD (h : (L : ZFClass.{u}) ⊆ OD) :
    (L : ZFClass.{u}) ⊆ HOD :=
  fun _ hx => ⟨h hx, fun _ hy => h (transClosure_subset_L hx hy)⟩

/-- V_0 and the empty constructible stage belong to HOD. -/
theorem Lstage_zero_mem_HOD : (Lstage 0 : ZFSet.{u}) ∈ HOD := by
  rw [Lstage_zero]
  exact empty_mem_HOD

/-- The first successor stage of the constructible hierarchy belongs to HOD. -/
theorem Lstage_one_mem_HOD : (Lstage 1 : ZFSet.{u}) ∈ HOD := by
  have h : (Lstage 1 : ZFSet.{u}) = {∅} := by
    ext x
    rw [show (1 : Ordinal.{u}) = 0 + 1 by simp, Lstage_add_one, Lstage_zero, mem_Def]
    constructor
    · rintro ⟨n, φ, a, rfl⟩
      rw [ZFSet.mem_singleton]
      ext z
      simp only [definableSubset, ZFSet.mem_sep, ZFSet.notMem_empty, false_and]
    · intro hx
      rw [ZFSet.mem_singleton] at hx
      subst x
      exact mem_Def.1 (empty_mem_Def _)
  rw [h]
  have hp : IsGloballyOD ({∅, ∅} : ZFSet.{u}) := by
    have he : IsGloballyOD (∅ : ZFSet.{u}) := by
      simpa using ordinal_isGloballyOD (0 : Ordinal.{u})
    exact he.pair he
  have hs : ({∅, ∅} : ZFSet.{u}) = {∅} := by simp
  rw [hs] at hp
  apply mem_HOD_of_forall_mem hp.mem_OD
  intro y hy
  rw [ZFSet.mem_singleton] at hy
  exact hy ▸ empty_mem_HOD

end ImOdLc
