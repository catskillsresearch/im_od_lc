module

public import ImOdLc.MeasurableDefinability

/-!
# Transitive class models of ZF

The axioms of ZF and ZFC for a transitive class, with Separation and Replacement ranging over
first-order formulas interpreted in the class. Derived closure properties of such classes,
including transfinite recursion, and the theorem that L models ZF.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc


/-- The extension of a formula with one distinguished variable and parameters. -/
abbrev SepSat (C : ZFClass.{u}) {n : ℕ} (φ : SetFormula (Option (Fin n)))
    (a : Fin n → ZFSet.{u}) (z : ZFSet.{u}) : Prop :=
  CSat C φ (assign z a)

/-- The binary relation defined by a formula with parameters. -/
abbrev RelSat (C : ZFClass.{u}) {n : ℕ} (φ : SetFormula (Option (Fin (n + 1))))
    (a : Fin n → ZFSet.{u}) (x y : ZFSet.{u}) : Prop :=
  CSat C φ (assign x (Fin.cons y a))

/-- A transitive class satisfies the axioms of ZF. -/
structure ModelsZFClass (C : ZFClass.{u}) : Prop where
  transitive : ClassTransitive C
  extensionality : ∀ x ∈ C, ∀ y ∈ C, (∀ z ∈ C, z ∈ x ↔ z ∈ y) → x = y
  empty : (∅ : ZFSet.{u}) ∈ C
  pairing : ∀ x ∈ C, ∀ y ∈ C, ({x, y} : ZFSet.{u}) ∈ C
  union : ∀ x ∈ C, ZFSet.sUnion x ∈ C
  powerset : ∀ x ∈ C, ∃ p ∈ C, ∀ y, y ∈ p ↔ y ∈ C ∧ y ⊆ x
  infinity : ∃ w ∈ C, (∅ : ZFSet.{u}) ∈ w ∧ ∀ y ∈ w, insert y y ∈ w
  foundation : ∀ x ∈ C, x ≠ ∅ → ∃ y ∈ x, y ∈ C ∧ ∀ z ∈ C, z ∈ y → z ∉ x
  separation : ∀ {n : ℕ} (φ : SetFormula (Option (Fin n))) (a : Fin n → ZFSet.{u}),
    (∀ i, a i ∈ C) → ∀ x ∈ C, ZFSet.sep (SepSat C φ a) x ∈ C
  replacement : ∀ {n : ℕ} (φ : SetFormula (Option (Fin (n + 1)))) (a : Fin n → ZFSet.{u}),
    (∀ i, a i ∈ C) → ∀ x ∈ C,
      (∀ z ∈ x, ∃! w, w ∈ C ∧ RelSat C φ a z w) →
      ∃ y ∈ C, ∀ w, w ∈ y ↔ w ∈ C ∧ ∃ z ∈ x, RelSat C φ a z w

/-- f is a choice function on x. -/
def IsChoiceFunction (x f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ y ∈ x, ∃ z ∈ y, p = ZFSet.pair y z) ∧
  (∀ y ∈ x, y ≠ ∅ → ∃ z ∈ y, ZFSet.pair y z ∈ f) ∧
  (∀ y z₁ z₂, ZFSet.pair y z₁ ∈ f → ZFSet.pair y z₂ ∈ f → z₁ = z₂)

/-- A transitive class satisfies the axioms of ZFC; choice functions lie in the class. -/
structure ModelsZFCClass (C : ZFClass.{u}) : Prop extends ModelsZFClass C where
  choice : ∀ x ∈ C, ∃ f ∈ C, IsChoiceFunction x f

/-- The collection consisting of a single class. -/
def OnlyClass (C : ZFClass.{u}) (D : ZFClass.{u}) : Prop := D = C

theorem onlyClass_transitive {C : ZFClass.{u}} (h : ClassTransitive C) :
    TransitiveCollection (OnlyClass C) :=
  ⟨fun hD => hD ▸ h⟩

/-- A predicate definable in the single class C. -/
abbrev DefIn (C : ZFClass.{u}) {α : Type} (P : (α → ZFSet.{u}) → Prop) : Prop :=
  UniformDef (OnlyClass C) (fun _ a => P a)

theorem classTransitive_of {M : ZFSet.{u}} (h : M.IsTransitive) :
    ClassTransitive (asClass M) := fun x hx _ hy => h x hx hy

/-- A predicate uniformly definable over a collection transfers along elementary embeddings. -/
theorem UniformDef.transfer {𝒞 : ZFClass.{u} → Prop} {α : Type}
    {P : ZFClass.{u} → (α → ZFSet.{u}) → Prop} (h : UniformDef 𝒞 P) {M N : ZFSet.{u}}
    (hM : 𝒞 (asClass M)) (hN : 𝒞 (asClass N)) (j : ElemEmbedding M N) (a : α → ↥M) :
    P (asClass N) (fun i => (j (a i)).1) ↔ P (asClass M) (fun i => (a i).1) := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ _ hM _ (fun i => (a i).2), ← hφ _ hN _ (fun i => (j (a i)).2),
    csat_asClass φ a, csat_asClass φ (fun i => j (a i))]
  exact j.map_formula φ a

/-- Some stage bounds all elements of a set contained in a hierarchy. -/
theorem IsHierarchy.bound {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) {x : ZFSet.{u}} (hx : ∀ z ∈ x, z ∈ C) :
    ∃ α, x ⊆ H α := by
  refine ⟨⨆ z : ↥x, firstStage H z.1, fun z hz => ?_⟩
  exact hH.mono (Ordinal.le_iSup (fun z : ↥x => firstStage H z.1) ⟨z, hz⟩)
    (hH.mem_firstStage (hx z hz))

theorem IsHierarchy.bound_params {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) {n : ℕ} {a : Fin n → ZFSet.{u}} (ha : ∀ i, a i ∈ C)
    (β : Ordinal.{u}) : ∃ α, β ≤ α ∧ ∀ i, a i ∈ H α := by
  refine ⟨max β (⨆ i : ULift.{u} (Fin n), firstStage H (a i.down)), le_max_left _ _, ?_⟩
  intro i
  exact hH.mono ((Ordinal.le_iSup (fun i : ULift.{u} (Fin n) => firstStage H (a i.down))
    ⟨i⟩).trans (le_max_right _ _)) (hH.mem_firstStage (ha i))

theorem UniformDef.toOnly {𝒞 : ZFClass.{u} → Prop} {C : ZFClass.{u}} {α : Type}
    {P : ZFClass.{u} → (α → ZFSet.{u}) → Prop} (h : UniformDef 𝒞 P) (hC : 𝒞 C) :
    UniformDef (OnlyClass C) (fun _ v => P C v) :=
  (h.mono (𝒞' := OnlyClass C) (fun _ e => e ▸ hC)).congr (by rintro D (rfl : D = C) _ _; rfl)

/-- Membership of an extended tuple. -/
theorem some_assign_mem {α : Type*} {P : α → Prop} {n : ℕ} {x : α} {a : Fin n → α}
    (hx : P x) (ha : ∀ i, P (a i)) : ∀ i, P ((Fin.cons x a : Fin (n + 1) → α) i) :=
  fun i => Fin.cases (motive := fun i => P ((Fin.cons x a : Fin (n + 1) → α) i)) hx ha i

theorem assign_mem {α : Type*} {P : α → Prop} {n : ℕ} {x : α} {a : Fin n → α}
    (hx : P x) (ha : ∀ i, P (a i)) : ∀ i, P (assign x a i)
  | none => hx
  | some k => ha k

theorem csat_asClass' {M : ZFSet.{u}} {α : Type} (φ : SetFormula α) {a : α → ZFSet.{u}}
    (ha : ∀ i, a i ∈ asClass M) :
    CSat (asClass M) φ a ↔ φ.Realize (fun i => (⟨a i, ha i⟩ : ↥M)) :=
  csat_asClass φ (fun i => ⟨a i, ha i⟩)

/-- Reflection stated for satisfaction in classes. -/
theorem IsHierarchy.reflect {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) {m : ℕ} (φ : SetFormula (Option (Fin m))) (α : Ordinal.{u}) :
    ∃ lam : Ordinal.{u}, α < lam ∧ IsLimitOrd lam ∧
      ∀ v : Option (Fin m) → ZFSet.{u}, (∀ i, v i ∈ H lam) →
        (CSat C φ v ↔ CSat (asClass (H lam)) φ v) := by
  obtain ⟨lam, h1, h2, h3⟩ := hierarchy_reflection_single hH φ α
  refine ⟨lam, h1, h2, fun v hv => ?_⟩
  rw [csat_asClass' φ hv, csat_eq_realize (D := C) (fun i => hH.subset lam _ (hv i))]
  exact h3 (fun i => ⟨v i, hv i⟩)

/-- A type that can be embedded into the variables of a separation formula. -/
theorem exists_embedding (α : Type) [Finite α] :
    ∃ m : ℕ, Nonempty (α ↪ Option (Fin m)) := by
  have := Fintype.ofFinite α
  exact ⟨Fintype.card α, ⟨(Fintype.equivFin α).toEmbedding.trans ⟨some, Option.some_injective _⟩⟩⟩

/-- A single formula reflecting down to a limit stage of a hierarchy. -/
theorem UniformDef.reflect_stage {𝒞 : ZFClass.{u} → Prop} {α : Type} [Finite α]
    {P : ZFClass.{u} → (α → ZFSet.{u}) → Prop} (h : UniformDef 𝒞 P)
    {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}} (hH : IsHierarchy H C)
    (hC : 𝒞 C) (hHs : ∀ lam, IsLimitOrd lam → 𝒞 (asClass (H lam)))
    (β : Ordinal.{u}) (hne : ∃ e, e ∈ H β) :
    ∃ lam : Ordinal.{u}, β < lam ∧ IsLimitOrd lam ∧
      ∀ v : α → ZFSet.{u}, (∀ i, v i ∈ H lam) → (P C v ↔ P (asClass (H lam)) v) := by
  classical
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨m, ⟨e⟩⟩ := exists_embedding α
  obtain ⟨lam, h1, h2, h3⟩ := hH.reflect (φ.relabel e) β
  refine ⟨lam, h1, h2, fun v hv => ?_⟩
  obtain ⟨d, hd0⟩ := hne
  have hd : d ∈ H lam := hH.mono h1.le hd0
  let w : Option (Fin m) → ZFSet.{u} := Function.extend e v (fun _ => d)
  have hw : ∀ i, w i ∈ H lam := by
    intro i
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      simp only [w, e.injective.extend_apply]; exact hv k
    · simp only [w]; rw [Function.extend_apply' _ _ _ hi]; exact hd
  have hwe : w ∘ e = v := funext fun k => Function.Injective.extend_apply e.injective v (fun _ => d) k
  have hvC : ∀ i, v i ∈ C := fun i => hH.subset _ _ (hv i)
  have hwC : ∀ i, w i ∈ C := fun i => hH.subset _ _ (hw i)
  have := h3 w hw
  rw [csat_eq_realize hwC, csat_eq_realize (D := asClass (H lam)) hw,
    Formula.realize_relabel, Formula.realize_relabel] at this
  rw [← hφ C hC v hvC, ← hφ _ (hHs lam h2) v hv, ← hwe, csat_eq_realize (D := C)
    (a := w ∘ e) (fun i => hwC _), csat_eq_realize (D := asClass (H lam)) (a := w ∘ e)
    (fun i => hw _)]
  exact this

/-- Extract the image set of a functional relation on a set. -/
theorem exists_image_set (x : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hR : ∀ z ∈ x, ∃! w, R z w) :
    ∃ y : ZFSet.{u}, ∀ w, w ∈ y ↔ ∃ z ∈ x, R z w := by
  refine ⟨ZFSet.range (fun z : ↥x => (hR z.1 z.2).exists.choose), fun w => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, (hR z.1 z.2).exists.choose_spec⟩
  · rintro ⟨z, hz, hw⟩
    exact ⟨⟨z, hz⟩, (hR z hz).unique (hR z hz).exists.choose_spec hw⟩

theorem funcGraph_isFunctionOn (x : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) :
    IsFunctionOn (funcGraph x f) x := by
  refine ⟨fun p hp => ?_, fun y hy => ⟨_, graphMem_funcGraph.2 ⟨hy, rfl⟩⟩,
    fun y z h => (graphMem_funcGraph.1 h).1, fun y z₁ z₂ h₁ h₂ => ?_⟩
  · obtain ⟨a, rfl⟩ := ZFSet.mem_range.1 hp
    exact ⟨_, _, rfl⟩
  · exact (graphMem_funcGraph.1 h₁).2.symm.trans (graphMem_funcGraph.1 h₂).2

@[simp] theorem funcValue_funcGraph {x : ZFSet.{u}} (f : ZFSet.{u} → ZFSet.{u})
    {a : ZFSet.{u}} (ha : a ∈ x) : funcValue (funcGraph x f) a = f a := by
  have h : ∃ y, GraphMem (funcGraph x f) a y := ⟨_, graphMem_funcGraph.2 ⟨ha, rfl⟩⟩
  rw [funcValue, dite_eq_left h]
  exact (graphMem_funcGraph.1 h.choose_spec).2.symm

theorem graphMem_value {f x y : ZFSet.{u}} (h : GraphMem f x y) :
    GraphMem f x (funcValue f x) := by
  have h' : ∃ y, GraphMem f x y := ⟨y, h⟩
  rw [funcValue, dite_eq_left h']
  exact h'.choose_spec

theorem IsFunctionOn.graph {f x z : ZFSet.{u}} (hf : IsFunctionOn f x) (hz : z ∈ x) :
    GraphMem f z (funcValue f z) := by
  obtain ⟨w, hw⟩ := hf.2.1 z hz; exact graphMem_value hw

theorem IsFunctionOn.eq_value {f x z w : ZFSet.{u}} (hf : IsFunctionOn f x)
    (h : GraphMem f z w) : funcValue f z = w :=
  hf.2.2.2 z _ _ (graphMem_value h) h

theorem isFunctionOn_of_isFunc {x y f : ZFSet.{u}} (hf : ZFSet.IsFunc x y f) :
    IsFunctionOn f x := by
  obtain ⟨hsub, hfun⟩ := hf
  refine ⟨?_, fun z hz => (hfun z hz).exists,
    fun s t h => (ZFSet.pair_mem_prod.1 (hsub h)).1, fun s t₁ t₂ h₁ h₂ => ?_⟩
  · intro p hp
    obtain ⟨s, _, t, _, he⟩ := ZFSet.mem_prod.1 (hsub hp)
    exact ⟨s, t, he⟩
  · obtain ⟨w, _, hw⟩ := hfun s (ZFSet.pair_mem_prod.1 (hsub h₁)).1
    exact (hw t₁ h₁).trans (hw t₂ h₂).symm

/-- Replacement follows from separation and the existence of bounding sets. -/
theorem replacement_of_bound {C : ZFClass.{u}} (hT : ClassTransitive C)
    (hS : ∀ {n : ℕ} (φ : SetFormula (Option (Fin n))) (a : Fin n → ZFSet.{u}),
      (∀ i, a i ∈ C) → ∀ x ∈ C, ZFSet.sep (SepSat C φ a) x ∈ C)
    (hB : ∀ y : ZFSet.{u}, (∀ w ∈ y, w ∈ C) → ∃ b ∈ C, y ⊆ b)
    {n : ℕ} (φ : SetFormula (Option (Fin (n + 1)))) (a : Fin n → ZFSet.{u})
    (ha : ∀ i, a i ∈ C) (x : ZFSet.{u}) (hx : x ∈ C)
    (hR : ∀ z ∈ x, ∃! w, w ∈ C ∧ RelSat C φ a z w) :
    ∃ y ∈ C, ∀ w, w ∈ y ↔ w ∈ C ∧ ∃ z ∈ x, RelSat C φ a z w := by
  have := onlyClass_transitive hT
  obtain ⟨y0, hy0⟩ := exists_image_set x _ hR
  obtain ⟨b, hb, hyb⟩ := hB y0 (fun w hw => by obtain ⟨_, _, h, _⟩ := (hy0 w).1 hw; exact h)
  let r : Option (Fin (n + 1)) → Option (Fin (n + 1)) ⊕ Unit :=
    assign (Sum.inr ()) (Fin.cons (Sum.inl none) (fun i => Sum.inl (some i.succ)))
  have hform : UniformDef (OnlyClass C) (fun D (v : Option (Fin (n + 1)) ⊕ Unit → ZFSet.{u}) =>
      RelSat D φ (fun i => v (Sum.inl (some i.succ))) (v (Sum.inr ())) (v (Sum.inl none))) := by
    refine ⟨φ.relabel r, fun D _ v hv => ?_⟩
    dsimp only [RelSat]
    rw [csat_eq_realize (D := D) (assign_mem (P := (· ∈ D)) (x := v (Sum.inr ()))
        (a := Fin.cons (v (Sum.inl none)) (fun i => v (Sum.inl (some i.succ)))) (hv _)
        (some_assign_mem (P := (· ∈ D)) (hv _) (fun _ => hv _))),
      csat_eq_realize hv, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _ | i
    · rfl
    · induction i using Fin.cases <;> rfl
  have hdef : UniformDef (OnlyClass C) (fun D (v : Option (Fin (n + 1)) → ZFSet.{u}) =>
      ∃ z ∈ v (some 0), RelSat D φ (fun i => v (some i.succ)) z (v none)) := by
    apply UniformDef.bmem_ex (some 0)
    exact hform
  obtain ⟨ψ, hψ⟩ := hdef
  let p : Fin (n + 1) → ZFSet.{u} := Fin.cons x a
  have hp : ∀ i, p i ∈ C := some_assign_mem (P := (· ∈ C)) hx ha
  refine ⟨_, hS ψ p hp b hb, fun w => ?_⟩
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨hwb, hs⟩
    have hwC := hT b hb w hwb
    exact ⟨hwC, (hψ C rfl _ (assign_mem (P := (· ∈ C)) hwC hp)).1 hs⟩
  · rintro ⟨hwC, hzw⟩
    refine ⟨hyb ((hy0 w).2 ?_), (hψ C rfl _ (assign_mem (P := (· ∈ C)) hwC hp)).2 hzw⟩
    obtain ⟨z, hz, h⟩ := hzw
    exact ⟨z, hz, hwC, h⟩

/-! ## Derived closure properties -/

namespace ModelsZFClass
variable {C : ZFClass.{u}} (hC : ModelsZFClass C)
include hC

theorem transitiveCollection : TransitiveCollection (OnlyClass C) :=
  onlyClass_transitive hC.transitive

theorem orderedPair {x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) : ZFSet.pair x y ∈ C :=
  hC.pairing _ (by simpa using hC.pairing _ hx _ hx) _ (hC.pairing _ hx _ hy)

theorem binaryUnion {x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) : x ∪ y ∈ C := by
  have := hC.union _ (hC.pairing _ hx _ hy)
  convert this using 1
  ext z; simp

theorem classSep {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ C)
    {x : ZFSet.{u}} (hx : x ∈ C) (P : (Option (Fin n) → ZFSet.{u}) → Prop)
    (hP : UniformDef (OnlyClass C) (fun _ v => P v)) :
    ZFSet.sep (fun z => P (assign z p)) x ∈ C := by
  obtain ⟨φ, hφ⟩ := hP
  convert hC.separation φ p hp x hx using 1
  ext z
  simp only [ZFSet.mem_sep]
  exact and_congr_right fun hz =>
    (hφ C rfl _ (assign_mem (P := (· ∈ C)) (hC.transitive x hx z hz) hp)).symm

/-- Separation in a more convenient form. -/
theorem sep {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ C)
    {x : ZFSet.{u}} (hx : x ∈ C) (Q : ZFSet.{u} → Prop)
    (P : (Option (Fin n) → ZFSet.{u}) → Prop)
    (hP : UniformDef (OnlyClass C) (fun _ v => P v)) (hQ : ∀ z ∈ x, P (assign z p) ↔ Q z) :
    ZFSet.sep Q x ∈ C := by
  convert hC.classSep p hp hx P hP using 1
  ext z
  simp only [ZFSet.mem_sep]
  exact and_congr_right fun hz => (hQ z hz).symm

/-- Replacement for a definable operation. -/
theorem image {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ C)
    {x : ZFSet.{u}} (hx : x ∈ C) (f : ZFSet.{u} → ZFSet.{u}) (hf : ∀ z ∈ x, f z ∈ C)
    (P : (Option (Fin (n + 1)) → ZFSet.{u}) → Prop)
    (hP : UniformDef (OnlyClass C) (fun _ v => P v))
    (hQ : ∀ z ∈ x, ∀ w ∈ C, P (assign z (Fin.cons w p)) ↔ w = f z) :
    ZFSet.range (fun z : ↥x => f z.1) ∈ C := by
  obtain ⟨φ, hφ⟩ := hP
  have key : ∀ z ∈ x, ∀ w, (w ∈ C ∧ RelSat C φ p z w) ↔ w = f z := by
    intro z hz w
    constructor
    · rintro ⟨hw, hs⟩
      exact (hQ z hz w hw).1 ((hφ C rfl _ (assign_mem (P := (· ∈ C)) (hC.transitive x hx z hz)
        (some_assign_mem (P := (· ∈ C)) hw hp))).1 hs)
    · rintro rfl
      refine ⟨hf z hz, ?_⟩
      exact (hφ C rfl _ (assign_mem (P := (· ∈ C)) (hC.transitive x hx z hz)
        (some_assign_mem (P := (· ∈ C)) (hf z hz) hp))).2 ((hQ z hz _ (hf z hz)).2 rfl)
  obtain ⟨y, hy, hyw⟩ := hC.replacement φ p hp x hx (fun z hz => ⟨f z,
    (key z hz _).2 rfl, fun w hw => (key z hz w).1 hw⟩)
  convert hy using 1
  ext w
  rw [ZFSet.mem_range, hyw]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨hf _ z.2, z.1, z.2, ((key _ z.2 _).2 rfl).2⟩
  · rintro ⟨hw, z, hz, hs⟩; exact ⟨⟨z, hz⟩, ((key z hz w).1 ⟨hw, hs⟩).symm⟩

end ModelsZFClass

/-- Relabelling indices for extracting the value of a definable function from a pair. -/
def pairRelabel {n : ℕ} : Option (Fin (n + 1)) → Option (Fin (n + 1)) ⊕ Unit :=
  assign (Sum.inl none) (Fin.cons (Sum.inr ()) (fun i => Sum.inl (some i.succ)))

/-- The graph of a definable operation belongs to a model of ZF. -/
theorem ModelsZFClass.graph {C : ZFClass.{u}} (hC : ModelsZFClass C)
    {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ C)
    {x : ZFSet.{u}} (hx : x ∈ C) (f : ZFSet.{u} → ZFSet.{u}) (hf : ∀ z ∈ x, f z ∈ C)
    (P : ZFSet.{u} → ZFSet.{u} → Prop)
    (hP : UniformDef (OnlyClass C) (fun _ (v : Option (Fin (n + 1)) → ZFSet.{u}) =>
      P (v none) (v (some 0))))
    (hQ : ∀ z ∈ x, ∀ w ∈ C, P z w ↔ w = f z) :
    funcGraph x f ∈ C := by
  have := hC.transitiveCollection
  have hrel := hP.relabel pairRelabel
  have hdef : UniformDef (OnlyClass C) (fun D (v : Option (Fin (n + 1)) → ZFSet.{u}) =>
      ∃ w ∈ D, P (v none) w ∧ v (some 0) = ZFSet.pair (v none) w) := by
    apply UniformDef.exists_of
    apply UniformDef.and
    · exact hrel.congr (fun _ _ _ _ => Iff.rfl)
    · definability
  exact hC.image p hp hx (fun z => ZFSet.pair z (f z))
    (fun z hz => hC.orderedPair (hC.transitive x hx z hz) (hf z hz))
    (fun v => ∃ w ∈ C, P (v none) w ∧ v (some 0) = ZFSet.pair (v none) w)
    (hdef.congr (by rintro D (rfl : D = C) _ _; rfl)) (fun z hz w _ => by
      constructor
      · rintro ⟨w', hw', h, e⟩; rw [(hQ z hz w' hw').1 h] at e; exact e
      · intro h; exact ⟨f z, hf z hz, (hQ z hz _ (hf z hz)).2 rfl, h⟩)

/-- The value of an ordinal-indexed function on a set. -/
noncomputable def ordFun (F : Ordinal.{u} → ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} := F x.rank

@[simp] theorem ordFun_toZFSet (F : Ordinal.{u} → ZFSet.{u}) (α : Ordinal.{u}) :
    ordFun F α.toZFSet = F α := by simp [ordFun]

/-- The initial segment of the function F on α. -/
noncomputable def ordGraph (F : Ordinal.{u} → ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  funcGraph α.toZFSet (ordFun F)

theorem graphMem_ordGraph {F : Ordinal.{u} → ZFSet.{u}} {α : Ordinal.{u}} {x y : ZFSet.{u}} :
    GraphMem (ordGraph F α) x y ↔ ∃ β < α, x = β.toZFSet ∧ y = F β := by
  rw [ordGraph, graphMem_funcGraph, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, rfl⟩; exact ⟨β, hβ, rfl, by simp⟩
  · rintro ⟨β, hβ, rfl, rfl⟩; exact ⟨⟨β, hβ, rfl⟩, by simp⟩

theorem self_mem_succ (α : Ordinal.{u}) : α.toZFSet ∈ (α + 1).toZFSet :=
  (toZFSet_mem_iff _ _).2 (lt_add_one _)

/-- c is at most the ordinal b. -/
def InSucc (b c : ZFSet.{u}) : Prop := c ∈ b ∨ c = b

/-- f computes a recursive function with step relation R on all ordinals up to b. -/
def IsComputation (R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (f b : ZFSet.{u}) : Prop :=
  b.IsOrdinal ∧ IsRelation f ∧ (∀ c w, GraphMem f c w → InSucc b c) ∧
    (∀ c w₁ w₂, GraphMem f c w₁ → GraphMem f c w₂ → w₁ = w₂) ∧
    ∀ c, InSucc b c → ∃ w, GraphMem f c w ∧ R f c w

theorem inSucc_iff {β : Ordinal.{u}} {c : ZFSet.{u}} :
    InSucc β.toZFSet c ↔ c ∈ (β + 1).toZFSet := by
  rw [toZFSet_succ, ZFSet.mem_insert_iff, InSucc, or_comm]

theorem InSucc.trans {b c e : ZFSet.{u}} (hb : b.IsOrdinal) (he : e ∈ c) (hc : InSucc b c) :
    InSucc b e := by
  left
  rcases hc with hc | rfl
  · exact hb.isTransitive c hc he
  · exact he

theorem exists_ord {b : ZFSet.{u}} (hb : b.IsOrdinal) : ∃ β : Ordinal.{u}, b = β.toZFSet :=
  ⟨_, hb.toZFSet_rank_eq.symm⟩

theorem InSucc.elim' {b c : ZFSet.{u}} (hb : b.IsOrdinal) (hc : InSucc b c) :
    ∃ γ : Ordinal.{u}, c = γ.toZFSet := by
  obtain ⟨β, rfl⟩ := exists_ord hb
  obtain ⟨γ, _, e⟩ := Ordinal.mem_toZFSet_iff.1 (inSucc_iff.1 hc)
  exact ⟨γ, e.symm⟩

/-- A recursive specification computing F. -/
structure RecSpec (F : Ordinal.{u} → ZFSet.{u})
    (R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) : Prop where
  sound : ∀ (f : ZFSet.{u}) (β : Ordinal.{u}) (w : ZFSet.{u}),
    (∀ γ < β, ∀ v, GraphMem f γ.toZFSet v ↔ v = F γ) →
    R f β.toZFSet w → w = F β
  complete : ∀ (β : Ordinal.{u}) (f : ZFSet.{u}),
    (∀ γ < β, ∀ v, GraphMem f γ.toZFSet v ↔ v = F γ) → R f β.toZFSet (F β)

theorem graphMem_ordGraph_at {F : Ordinal.{u} → ZFSet.{u}} {α γ : Ordinal.{u}} (h : γ < α)
    (v : ZFSet.{u}) : GraphMem (ordGraph F α) γ.toZFSet v ↔ v = F γ := by
  rw [ordGraph, graphMem_funcGraph, ordFun_toZFSet, toZFSet_mem_iff, eq_comm, and_iff_right h]

/-- Close a definability goal, using a supplied lemma where it applies. -/
macro "definabilityWith " t:term : tactic =>
  `(tactic| repeat' first | exact $t | def_normalize | def_dispatch)

namespace RecSpec
variable {F : Ordinal.{u} → ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
  (hs : RecSpec F R)
include hs

theorem sound' {f b : ZFSet.{u}}
    (hf : IsComputation R f b) {c w : ZFSet.{u}} (h : GraphMem f c w) :
    ∃ β : Ordinal.{u}, c = β.toZFSet ∧ w = F β := by
  obtain ⟨hb, _, hdom, huniq, hstep⟩ := hf
  have key := ordinal_induction (fun β : Ordinal.{u} => ∀ v, GraphMem f β.toZFSet v → v = F β) (by
    intro β ih v hv
    obtain ⟨v', hv', hr⟩ := hstep _ (hdom _ _ hv)
    rw [huniq _ _ _ hv hv']
    refine hs.sound f β v' (fun γ hγ u => ⟨ih γ hγ u, ?_⟩) hr
    rintro rfl
    obtain ⟨u, hu, _⟩ := hstep γ.toZFSet
      (InSucc.trans hb ((toZFSet_mem_iff _ _).2 hγ) (hdom _ _ hv))
    rwa [← ih γ hγ u hu])
  obtain ⟨β, rfl⟩ := (hdom _ _ h).elim' hb
  exact ⟨β, rfl, key β w h⟩

theorem sound_at {f b w : ZFSet.{u}}
    {β : Ordinal.{u}} (hf : IsComputation R f b) (h : GraphMem f β.toZFSet w) : w = F β := by
  obtain ⟨γ, e, rfl⟩ := hs.sound' hf h
  rw [Ordinal.toZFSet_injective e]

theorem ordGraph_computation (α : Ordinal.{u}) :
    IsComputation R (ordGraph F (α + 1)) α.toZFSet := by
  obtain ⟨h1, _, h3, h4⟩ := funcGraph_isFunctionOn (α + 1).toZFSet (ordFun F)
  refine ⟨ZFSet.isOrdinal_toZFSet _, h1, fun c w h => inSucc_iff.2 (h3 c w h), h4,
    fun c hc => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (inSucc_iff.1 hc)
  exact ⟨F β, (graphMem_ordGraph_at hβ _).2 rfl,
    hs.complete β _ (fun γ hγ => graphMem_ordGraph_at (hγ.trans hβ))⟩

end RecSpec

/-- w is certified inside C as the value at b of a recursive function. -/
def Certified (C : ZFClass.{u}) (R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (b w : ZFSet.{u}) : Prop :=
  ∃ f ∈ C, IsComputation R f b ∧ GraphMem f b w

theorem RecSpec.certified_sound {F : Ordinal.{u} → ZFSet.{u}}
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (hs : RecSpec F R) {C : ZFClass.{u}}
    {b w : ZFSet.{u}} (h : Certified C R b w) : ∃ β : Ordinal.{u}, b = β.toZFSet ∧ w = F β := by
  obtain ⟨f, _, hf, hw⟩ := h
  exact hs.sound' hf hw

theorem RecSpec.certified {F : Ordinal.{u} → ZFSet.{u}}
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (hs : RecSpec F R) {C : ZFClass.{u}}
    {β : Ordinal.{u}} (h : ordGraph F (β + 1) ∈ C) : Certified C R β.toZFSet (F β) :=
  ⟨_, h, hs.ordGraph_computation β, (graphMem_ordGraph_at (lt_add_one _) _).2 rfl⟩

theorem UniformDef.inSucc {𝒞 : ZFClass.{u} → Prop} {α : Type} (b c : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => InSucc (a b) (a c)) := by
  unfold InSucc; definability

theorem UniformDef.computation {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}
    (f b : α) {R : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : UniformDef 𝒞 (fun D (v : (α ⊕ Unit) ⊕ Unit → ZFSet.{u}) =>
      R D (fun i => v (Sum.inl (Sum.inl i))) (v (Sum.inl (Sum.inl f)))
        (v (Sum.inl (Sum.inr ()))) (v (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => IsComputation (R D a) (a f) (a b)) := by
  apply UniformDef.congr (P := fun D a => (a b).IsOrdinal ∧ IsRelation (a f) ∧
    (∀ c ∈ D, ∀ w ∈ D, GraphMem (a f) c w → InSucc (a b) c) ∧
    (∀ c ∈ D, ∀ w₁ ∈ D, ∀ w₂ ∈ D, GraphMem (a f) c w₁ → GraphMem (a f) c w₂ → w₁ = w₂) ∧
    ∀ c ∈ D, InSucc (a b) c → ∃ w ∈ D, GraphMem (a f) c w ∧ R D a (a f) c w)
  · definabilityWith h
  · intro D hD a ha
    have hT : ClassTransitive D := TransitiveCollection.transitive hD
    have cm := fun {c w : ZFSet.{u}} (g : GraphMem (a f) c w) => pair_components_mem hT (ha f) g
    have inmem : ∀ c, InSucc (a b) c → c ∈ D := by
      rintro c (hc | rfl)
      · exact hT _ (ha b) _ hc
      · exact ha b
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, fun c w g => h3 c (cm g).1 w (cm g).2 g,
        fun c w₁ w₂ g₁ g₂ => h4 c (cm g₁).1 w₁ (cm g₁).2 w₂ (cm g₂).2 g₁ g₂, fun c hc => ?_⟩
      obtain ⟨w, _, g⟩ := h5 c (inmem c hc) hc
      exact ⟨w, g⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, fun c _ w _ => h3 c w, fun c _ w₁ _ w₂ _ => h4 c w₁ w₂, fun c _ hc => ?_⟩
      obtain ⟨w, g, r⟩ := h5 c hc
      exact ⟨w, (cm g).2, g, r⟩

theorem UniformDef.certified {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}
    (b w : α) {R : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : UniformDef 𝒞 (fun D (v : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit → ZFSet.{u}) =>
      R D (fun i => v (Sum.inl (Sum.inl (Sum.inl i)))) (v (Sum.inl (Sum.inl (Sum.inr ()))))
        (v (Sum.inl (Sum.inr ()))) (v (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => Certified D (R D a) (a b) (a w)) := by
  unfold Certified
  apply UniformDef.exists_of
  apply UniformDef.and
  · exact UniformDef.computation (R := fun D v => R D (fun i => v (Sum.inl i)))
      (Sum.inr ()) (Sum.inl b) h
  · definability

/-- If the predecessor values are certified and the next value lies in the class, then the
computation up to α lies in the class. -/
theorem ModelsZFClass.recursion {C : ZFClass.{u}} (hC : ModelsZFClass C)
    (hO : ∀ α : Ordinal.{u}, α.toZFSet ∈ C)
    {F : Ordinal.{u} → ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hs : RecSpec F R) {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ C)
    (hdef : UniformDef (OnlyClass C) (fun D (v : Option (Fin (n + 1)) → ZFSet.{u}) =>
      Certified D R (v none) (v (some 0))))
    (next : ∀ α : Ordinal.{u}, ordGraph F α ∈ C → (∀ γ < α, F γ ∈ C) → F α ∈ C)
    (α : Ordinal.{u}) : ordGraph F (α + 1) ∈ C ∧ F α ∈ C := by
  have := hC.transitiveCollection
  have d1 := hdef.toOnly (C := C) rfl
  have soundc : ∀ (γ : Ordinal.{u}) w, Certified C R γ.toZFSet w → w = F γ := by
    rintro γ w ⟨f, _, hf, hw⟩; exact hs.sound_at hf hw
  refine ordinal_induction (fun α => ordGraph F (α + 1) ∈ C ∧ F α ∈ C) (fun α ih => ?_) α
  have below : ordGraph F α ∈ C := by
    refine hC.graph p hp (hO α) (ordFun F) ?_ (Certified C R) d1 ?_
    · intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      simpa using (ih γ hγ).2
    · intro z hz w _
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      rw [ordFun_toZFSet]
      exact ⟨soundc γ w, fun e => e ▸ hs.certified (ih γ hγ).1⟩
  have hF := next α below (fun γ hγ => (ih γ hγ).2)
  refine ⟨?_, hF⟩
  have : ordGraph F (α + 1) = ordGraph F α ∪ {ZFSet.pair α.toZFSet (F α)} := by
    ext q
    rw [ZFSet.mem_union, ZFSet.mem_singleton]
    simp only [ordGraph, funcGraph, ZFSet.mem_range]
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      rcases inSucc_iff.2 hz with hz' | e
      · exact Or.inl ⟨⟨z, hz'⟩, rfl⟩
      · subst e; right; simp
    · rintro (⟨⟨z, hz⟩, rfl⟩ | rfl)
      · exact ⟨⟨z, inSucc_iff.1 (Or.inl hz)⟩, rfl⟩
      · exact ⟨⟨_, self_mem_succ α⟩, by simp⟩
  rw [this]
  have q := hC.orderedPair (hO α) hF
  exact hC.binaryUnion below (by simpa using hC.pairing _ q _ q)

/-! ## L models ZF -/

theorem L_classTransitive : ClassTransitive (L : ZFClass.{u}) :=
  fun _ hx _ hy => L_transitive hx hy

instance : TransitiveCollection (OnlyClass (L : ZFClass.{u})) := ⟨fun e => e ▸ L_classTransitive⟩

theorem L_sepSat {n : ℕ} (φ : SetFormula (Option (Fin n))) (a : Fin n → ZFSet.{u})
    (ha : ∀ i, a i ∈ L) (x : ZFSet.{u}) (hx : x ∈ L) :
    ZFSet.sep (SepSat (L : ZFClass.{u}) φ a) x ∈ L := by
  convert L_separation hx φ (fun i => ⟨a i, ha i⟩) using 1
  ext z
  simp only [ZFSet.mem_sep]
  apply and_congr_right
  intro _
  have e : ∀ hz : z ∈ L, (fun i => (⟨assign z a i, assign_mem (P := (· ∈ L)) hz ha i⟩ :
      ↥(L : ZFClass.{u}))) = assign ⟨z, hz⟩ (fun i => ⟨a i, ha i⟩) := by
    intro hz; funext i; cases i <;> rfl
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨h none, by rwa [e (h none)] at hs⟩
  · rintro ⟨hz, hs⟩
    exact ⟨assign_mem (P := (· ∈ L)) hz ha, by rwa [e hz]⟩

/-- Replacement in L. -/
theorem L_replacement {n : ℕ} (φ : SetFormula (Option (Fin (n + 1)))) (a : Fin n → ZFSet.{u})
    (ha : ∀ i, a i ∈ L) (x : ZFSet.{u}) (hx : x ∈ L)
    (hR : ∀ z ∈ x, ∃! w, w ∈ L ∧ RelSat (L : ZFClass.{u}) φ a z w) :
    ∃ y ∈ (L : ZFClass.{u}), ∀ w, w ∈ y ↔ w ∈ L ∧ ∃ z ∈ x, RelSat L φ a z w := by
  refine replacement_of_bound L_classTransitive L_sepSat (fun y hy => ?_) φ a ha x hx hR
  obtain ⟨α, hα⟩ := L_isHierarchy.bound hy
  exact ⟨_, Lstage_mem_L α, hα⟩

theorem classFoundation {C : ZFClass.{u}} (hT : ClassTransitive C) :
    ∀ x ∈ C, x ≠ ∅ → ∃ y ∈ x, y ∈ C ∧ ∀ z ∈ C, z ∈ y → z ∉ x := by
  intro x hx hne
  obtain ⟨y, hy, hdisj⟩ := ZFSet.regularity x hne
  refine ⟨y, hy, hT x hx y hy, fun z _ hzy hzx => ?_⟩
  have : z ∈ x ∩ y := ZFSet.mem_inter.2 ⟨hzx, hzy⟩
  rw [hdisj] at this
  exact ZFSet.notMem_empty z this

/-- L satisfies every axiom of ZF. -/
theorem L_modelsZF : ModelsZFClass (L : ZFClass.{u}) where
  transitive := L_classTransitive
  extensionality := fun _ hx _ hy h => (eq_iff_transitive L_classTransitive hx hy).2 h
  empty := L_empty
  pairing := fun _ hx _ hy => L_pair hx hy
  union := fun _ hx => L_union hx
  powerset := fun x hx => ⟨powerL x, L_powerset hx, fun _ => by rw [mem_powerL, and_comm]⟩
  infinity := ⟨_, L_infinity⟩
  foundation := classFoundation L_classTransitive
  separation := L_sepSat
  replacement := L_replacement

end ImOdLc
