module

public import ImOdLc.OrdinalNames

/-!
# HOD is an inner model of ZFC

The class of hereditarily ordinal definable sets is defined by a first-order formula and
satisfies all axioms of ZFC, with choice functions taken from HOD itself.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- HOD membership expressed internally. -/
def HODDef (D : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  ODDef D x ∧ ∃ T ∈ D, T.IsTransitive ∧ x ⊆ T ∧ ∀ y ∈ T, ODDef D y

theorem hodIn_iff {x : ZFSet.{u}} : HODDef (Set.univ : ZFClass.{u}) x ↔ x ∈ HOD :=
  ⟨fun ⟨h, _, _, hT, hs, ho⟩ => ⟨odIn_iff.1 h, fun y hy => odIn_iff.1 (ho y (transClosure_subset hT hs hy))⟩,
    fun h => ⟨odIn_iff.2 h.1, _, trivial, transClosure_transitive x, subset_transClosure x,
      fun y hy => odIn_iff.2 (h.2 y hy)⟩⟩

theorem UniformDef.hodIn {α : Type} (x : α) : UniformDef (InV.{u}) (fun D (a : α → ZFSet.{u}) =>
    HODDef D (a x)) := by
  unfold HODDef; definability



/-- Relativize all quantifiers of a formula to a unary predicate. -/
noncomputable def relativizeTo {α : Type} (ψ : SetFormula Unit) :
    {n : ℕ} → setLanguage.BoundedFormula α n → setLanguage.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal a b => .equal a b
  | _, .rel R ts => .rel R ts
  | _, .imp φ χ => .imp (relativizeTo ψ φ) (relativizeTo ψ χ)
  | n, .all φ => .all (.imp (BoundedFormula.relabel (n := n + 1) (fun _ => Sum.inr (Fin.last n)) ψ)
      (relativizeTo ψ φ))

theorem realize_relativizeTo {α : Type} (C : ZFClass.{u}) (ψ : SetFormula Unit)
    (hψ : ∀ x (ys : Fin 0 → ↥(UniverseClass : ZFClass.{u})),
      BoundedFormula.Realize ψ (fun _ => univElem x) ys ↔ x ∈ C) {n : ℕ}
    (φ : setLanguage.BoundedFormula α n) (v : α → ↥C) (xs : Fin n → ↥C) :
    (relativizeTo ψ φ).Realize ((fun z : ↥C => univElem z.1) ∘ v) ((fun z : ↥C => univElem z.1) ∘ xs) ↔
      φ.Realize v xs := by
    induction φ with
  | falsum => rfl
  | equal a b =>
    obtain ⟨a, rfl⟩ := term_eq_var a; obtain ⟨b, rfl⟩ := term_eq_var b
    simp only [relativizeTo, BoundedFormula.Realize, Term.realize]
    have c1 : ∀ k : α ⊕ Fin _, Sum.elim ((fun z : ↥C => univElem z.1) ∘ v)
        ((fun z : ↥C => univElem z.1) ∘ xs) k = univElem (Sum.elim v xs k).1 := by
      rintro (k | k) <;> rfl
    rw [c1, c1]
    exact ⟨fun h => Subtype.ext (congrArg (fun z : ↥(UniverseClass : ZFClass.{u}) => z.1) h),
      fun h => congrArg (fun z : ↥C => univElem z.1) h⟩
  | rel R ts =>
    cases R
    obtain ⟨a, ha⟩ := term_eq_var (ts 0); obtain ⟨b, hb⟩ := term_eq_var (ts 1)
    have c1 : ∀ k : α ⊕ Fin _, Sum.elim ((fun z : ↥C => univElem z.1) ∘ v)
        ((fun z : ↥C => univElem z.1) ∘ xs) k = univElem (Sum.elim v xs k).1 := by
      rintro (k | k) <;> rfl
    change ((ts 0).realize _ : ↥(UniverseClass : ZFClass.{u})).1 ∈ ((ts 1).realize _ : ↥(UniverseClass : ZFClass.{u})).1 ↔
      ((ts 0).realize (Sum.elim v xs)).1 ∈ ((ts 1).realize (Sum.elim v xs)).1
    rw [ha, hb]
    exact Iff.of_eq (congrArg₂ (fun p q : ↥(UniverseClass : ZFClass.{u}) => p.1 ∈ q.1) (c1 a) (c1 b))
  | imp φ χ ih1 ih2 => exact imp_congr (ih1 xs) (ih2 xs)
  | all φ ih =>
    simp only [relativizeTo, BoundedFormula.Realize, BoundedFormula.realize_relabel]
    have g : ∀ z : ↥(UniverseClass : ZFClass.{u}), (Sum.elim ((fun z : ↥C => univElem z.1) ∘ v)
        (Fin.snoc (α := fun _ => ↥(UniverseClass : ZFClass.{u})) ((fun z : ↥C => univElem z.1) ∘ xs) z ∘
          Fin.castAdd 0) ∘ fun _ : Unit => Sum.inr (Fin.last _)) = fun _ => univElem z.1 := by
      intro z; funext; simp; rfl
    constructor
    · intro h z
      apply (ih _).1
      rw [Fin.comp_snoc]
      apply h
      rw [g]; exact (hψ _ _).2 z.2
    · intro h z hz
      rw [g] at hz
      have := (ih (Fin.snoc xs ⟨z.1, (hψ _ _).1 hz⟩)).2 (h _)
      rwa [Fin.comp_snoc] at this


def VDef {α : Type} (P : (α → ZFSet.{u}) → Prop) : Prop := UniformDef InV (fun _ a => P a)

theorem VDef.formula {α : Type} {P : (α → ZFSet.{u}) → Prop} (h : VDef P) :
    ∃ φ : SetFormula α, ∀ a, φ.Realize (univElem ∘ a) ↔ P a := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun a => (csat_univ φ a).symm.trans (hφ _ rfl a fun _ => trivial)⟩

theorem VDef.mk {α : Type} {P : (α → ZFSet.{u}) → Prop} (φ : SetFormula α)
    (h : ∀ a, φ.Realize (univElem ∘ a) ↔ P a) : VDef P :=
  ⟨φ, fun _ (e : _ = _) a _ => e ▸ (csat_univ φ a).trans (h a)⟩

/-- Satisfaction inside HOD is expressible in the universe. -/
theorem relHOD {α : Type} [Finite α] (φ : SetFormula α) :
    VDef (fun a : α → ZFSet.{u} => CSat (HOD : ZFClass.{u}) φ a) := by
  obtain ⟨ψ, hψ⟩ := VDef.formula (P := fun a : Unit → ZFSet.{u} => a () ∈ HOD)
    ((UniformDef.hodIn ()).congr (by rintro _ rfl _ _; exact hodIn_iff))
  have hψ' : ∀ x (ys : Fin 0 → ↥(UniverseClass : ZFClass.{u})),
      BoundedFormula.Realize ψ (fun _ => univElem x) ys ↔ x ∈ (HOD : ZFClass.{u}) := fun x ys => by
    rw [Subsingleton.elim ys default]; exact hψ fun _ => x
  refine VDef.mk (Formula.iInf (fun i => ψ.relabel fun _ => i) ⊓ relativizeTo ψ φ) fun a => ?_
  rw [Formula.realize_inf, Formula.realize_iInf]
  simp only [Formula.realize_relabel]
  have hi : ∀ i, ψ.Realize ((univElem ∘ a) ∘ fun _ => i) ↔ a i ∈ (HOD : ZFClass.{u}) :=
    fun i => hψ fun _ => a i
  simp only [hi]
  refine ⟨fun ⟨ha, h⟩ => ⟨ha, ?_⟩, fun ⟨ha, h⟩ => ⟨ha, ?_⟩⟩
  · have := realize_relativizeTo HOD ψ hψ' φ (fun i => ⟨a i, ha i⟩) default
    rw [Subsingleton.elim ((fun z : ↥(HOD : ZFClass.{u}) => univElem z.1) ∘ (default : Fin 0 → _)) default] at this
    exact this.1 h
  · have := realize_relativizeTo HOD ψ hψ' φ (fun i => ⟨a i, ha i⟩) default
    rw [Subsingleton.elim ((fun z : ↥(HOD : ZFClass.{u}) => univElem z.1) ∘ (default : Fin 0 → _)) default] at this
    exact this.2 h


/-- The (β, γ) coordinates of an ordinal definable set. -/
theorem exists_coords {x : ZFSet.{u}} (hx : x ∈ OD) : ∃ β i : Ordinal.{u},
    ∀ y, ODNth (Set.univ : ZFClass.{u}) β.toZFSet i.toZFSet y ↔ y = x :=
  (exists_gName hx).choose_spec.odNth

def IsNthOD (b i x : ZFSet.{u}) : Prop := ODNth (Set.univ : ZFClass.{u}) b i x

set_option maxHeartbeats 2000000 in
theorem UniformDef.isNthOD {α : Type} (b i x : α) :
    UniformDef (InV.{u}) (fun _ (a : α → ZFSet.{u}) => IsNthOD (a b) (a i) (a x)) :=
  (UniformDef.odNth (𝒞 := InV) b i x).congr (by rintro _ rfl _ _; rfl)

/-- A set uniquely defined in the universe from finitely many ordinal definable parameters is
ordinal definable. -/
theorem OD_of_def {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ OD) {x : ZFSet.{u}}
    (P : (Option (Fin n) → ZFSet.{u}) → Prop) (hP : VDef P)
    (hx : ∀ y, P (assign y p) ↔ y = x) : x ∈ OD := by
  choose β γ hc using fun i => exists_coords (hp i)
  let par : Fin (n + n) → Ordinal.{u} := Fin.append β γ
  obtain ⟨φ, hφ⟩ := hP.formula
  obtain ⟨χ, hχ⟩ := VDef.formula (P := fun a : Fin 3 → ZFSet.{u} => IsNthOD (a 0) (a 1) (a 2))
    (UniformDef.isNthOD 0 1 2)
  let T := Option (Fin (n + n)) ⊕ Fin n
  let c3 := fun i : Fin n => (![Sum.inl (some (Fin.castAdd n i)), Sum.inl (some (Fin.natAdd n i)),
    Sum.inr i] : Fin 3 → T)
  let rl : Option (Fin n) → T := assign (Sum.inl none) Sum.inr
  refine IsGloballyOD.mem_OD ⟨n + n, Formula.iExs (Fin n)
    (Formula.iInf (fun i => χ.relabel (c3 i)) ⊓ φ.relabel rl), par, fun y => ?_⟩
  let env := fun w : Fin n → ZFSet.{u} => (Sum.elim (assign y fun k => (par k).toZFSet) w : T → ZFSet.{u})
  have e0 : assign (univElem y) (fun k => univElem (par k).toZFSet) =
      univElem ∘ assign y (fun k => (par k).toZFSet) := by funext k; cases k <;> rfl
  have sem : ∀ w : Fin n → ↥(UniverseClass : ZFClass.{u}),
      (Formula.iInf (fun i => χ.relabel (c3 i)) ⊓ φ.relabel rl).Realize
        (Sum.elim (univElem ∘ assign y (fun k => (par k).toZFSet)) w) ↔
      (∀ i, (w i).1 = p i) ∧ P (assign y fun i => (w i).1) := by
    intro w
    have ew : Sum.elim (univElem ∘ assign y (fun k => (par k).toZFSet)) w =
        univElem ∘ env fun i => (w i).1 := by funext k; cases k <;> rfl
    rw [ew, Formula.realize_inf, Formula.realize_iInf]
    simp only [Formula.realize_relabel]
    refine and_congr (forall_congr' fun i => (hχ _).trans ?_) ((hφ _).trans ?_)
    · change IsNthOD (par _).toZFSet (par _).toZFSet _ ↔ _
      simp only [par, Fin.append_left, Fin.append_right]; exact hc i _
    · apply Iff.of_eq; congr 1; funext k; cases k <;> rfl
  rw [ClassSatisfies, e0, Formula.realize_iExs]
  simp only [sem]
  rw [← hx]
  exact ⟨fun ⟨w, hw, h⟩ => (funext hw) ▸ h, fun h => ⟨univElem ∘ p, fun _ => rfl, h⟩⟩


/-- Separation producing an ordinal definable set. -/
theorem VDef.congr' {α : Type} {P Q : (α → ZFSet.{u}) → Prop} (h : VDef P)
    (e : ∀ a, P a ↔ Q a) : VDef Q := UniformDef.congr h fun _ _ a _ => e a

/-- y consists of the members of x satisfying S. -/

def CutOut (D : ZFClass.{u}) (x : ZFSet.{u}) (S : ZFSet.{u} → Prop) (y : ZFSet.{u}) : Prop :=
  ∀ z ∈ D, z ∈ y ↔ z ∈ x ∧ S z

theorem cutOut_iff {x y : ZFSet.{u}} {S : ZFSet.{u} → Prop} : CutOut (Set.univ : ZFClass.{u}) x S y ↔ y = ZFSet.sep S x :=
  Iff.trans (forall_congr' fun _ => imp_iff_right trivial) (ext_iff fun _ => ZFSet.mem_sep)

/-- If membership is definable from OD parameters, the set cut out by it is in HOD. -/
theorem HOD_sep {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ OD) {x : ZFSet.{u}} (hx : x ∈ OD)
    (S : (Fin n → ZFSet.{u}) → ZFSet.{u} → Prop)
    (hS : VDef fun v : (Option (Fin (n + 1)) ⊕ Unit) → ZFSet.{u} =>
      S (fun i => v (Sum.inl (some i.succ))) (v (Sum.inr ())))
    (hH : ∀ z ∈ x, S p z → z ∈ HOD) : ZFSet.sep (S p) x ∈ HOD := by
  have := mem_HOD_of_forall_mem (x := ZFSet.sep (S p) x) (OD_of_def (Fin.cons x p)
    (some_assign_mem (P := (· ∈ OD)) hx hp)
    (fun v => CutOut (Set.univ : ZFClass.{u}) (v (some 0)) (S fun i => v (some i.succ)) (v none))
    (UniformDef.toOnly (C := (Set.univ : ZFClass.{u})) (P := fun D (v : Option (Fin (n + 1)) → ZFSet.{u}) =>
      ∀ z ∈ D, z ∈ v none ↔ z ∈ v (some 0) ∧ S (fun i => v (some i.succ)) z) (𝒞 := InV)
      (UniformDef.forall_of (UniformDef.iff (by definability)
        (UniformDef.and (by definability) hS))) rfl)
    fun _ => cutOut_iff) fun z hz => hH z (ZFSet.mem_sep.1 hz).1 (ZFSet.mem_sep.1 hz).2
  exact this



theorem VDef.of {α : Type} {P : ZFClass.{u} → (α → ZFSet.{u}) → Prop} (h : UniformDef InV P) :
    VDef (P Set.univ) := h.toOnly rfl

theorem vdef_hod {α : Type} (x : α) : UniformDef (InV.{u}) (fun _ (a : α → ZFSet.{u}) =>
    a x ∈ (HOD : ZFClass.{u})) :=
  (UniformDef.hodIn x).congr (by rintro _ rfl _ _; exact hodIn_iff)

/-- OD is closed under pairing. -/
theorem OD_pair {x y : ZFSet.{u}} (hx : x ∈ OD) (hy : y ∈ OD) : ({x, y} : ZFSet.{u}) ∈ OD :=
  ((isGloballyOD_of_mem_OD hx).pair (isGloballyOD_of_mem_OD hy)).mem_OD

/-- OD is closed under power sets. -/
theorem OD_powerset {x : ZFSet.{u}} (hx : x ∈ OD) : ZFSet.powerset x ∈ OD :=
  (isGloballyOD_of_mem_OD hx).powerset.mem_OD

/-- HOD is closed under pairing. -/
theorem HOD_pair {x y : ZFSet.{u}} (hx : x ∈ HOD) (hy : y ∈ HOD) : ({x, y} : ZFSet.{u}) ∈ HOD :=
  mem_HOD_of_forall_mem (OD_pair hx.1 hy.1) fun _ hz =>
    (ZFSet.mem_pair.1 hz).elim (fun e => e ▸ hx) (fun e => e ▸ hy)

/-- The power set of x inside HOD. -/
noncomputable def powerHOD (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (· ∈ HOD) (ZFSet.powerset x)

theorem mem_powerHOD {x y : ZFSet.{u}} : y ∈ powerHOD x ↔ y ∈ HOD ∧ y ⊆ x := by
  rw [powerHOD, ZFSet.mem_sep, ZFSet.mem_powerset, and_comm]

theorem V_mem_OD (α : Ordinal.{u}) : (V α : ZFSet.{u}) ∈ OD :=
  OD_of_def _ (par1 (C := OD) (ordinal_mem_OD α)) (fun v => VCert (Set.univ : ZFClass.{u}) (v (some 0)) (v none))
    (VDef.of (UniformDef.vCertD _ _)) fun _ => ⟨fun h => vSpec.certified_at h, fun e => e ▸ vCert α⟩

/-- HOD contains its internal power sets. -/
theorem HOD_powerset {x : ZFSet.{u}} (hx : x ∈ HOD) : powerHOD x ∈ HOD :=
  HOD_sep (n := 0) Fin.elim0 (fun i => i.elim0) (OD_powerset hx.1) (fun _ z => z ∈ HOD)
    (vdef_hod _) fun _ _ h => h

/-- Separation in HOD. -/
theorem HOD_separation {n : ℕ} (φ : SetFormula (Option (Fin n))) (a : Fin n → ZFSet.{u})
    (ha : ∀ i, a i ∈ HOD) (x : ZFSet.{u}) (hx : x ∈ HOD) :
    ZFSet.sep (SepSat (HOD : ZFClass.{u}) φ a) x ∈ HOD :=
  HOD_sep a (fun i => (ha i).1) hx.1 (fun p z => SepSat (HOD : ZFClass.{u}) φ p z)
    (VDef.congr' (UniformDef.relabel (relHOD φ) (assign (Sum.inr ()) fun i => Sum.inl (some i.succ)))
      fun v => by
        dsimp only
        rw [show v ∘ assign (Sum.inr ()) (fun i => Sum.inl (some i.succ)) =
          assign (v (Sum.inr ())) (fun i => v (Sum.inl (some i.succ))) from
            funext fun i => by cases i <;> rfl])
    fun z hz _ => HOD_transitive hx hz

theorem HOD_bound (y : ZFSet.{u}) (hy : ∀ w ∈ y, w ∈ HOD) : ∃ b ∈ (HOD : ZFClass.{u}), y ⊆ b := by
  have hα := ZFSet.subset_vonNeumann_self y
  exact ⟨_, HOD_sep (n := 0) Fin.elim0 (fun i => i.elim0) (V_mem_OD y.rank) (fun _ z => z ∈ HOD)
    (vdef_hod _) fun _ _ h => h, fun w hw => ZFSet.mem_sep.2 ⟨hα hw, hy w hw⟩⟩

theorem HOD_classTransitive : ClassTransitive (HOD : ZFClass.{u}) :=
  fun _ hx _ hy => HOD_transitive hx hy

/-- Replacement in HOD. -/
theorem HOD_replacement {n : ℕ} (φ : SetFormula (Option (Fin (n + 1)))) (a : Fin n → ZFSet.{u})
    (ha : ∀ i, a i ∈ HOD) (x : ZFSet.{u}) (hx : x ∈ HOD)
    (hR : ∀ z ∈ x, ∃! w, w ∈ HOD ∧ RelSat (HOD : ZFClass.{u}) φ a z w) :
    ∃ y ∈ (HOD : ZFClass.{u}), ∀ w, w ∈ y ↔ w ∈ HOD ∧ ∃ z ∈ x, RelSat HOD φ a z w :=
  replacement_of_bound HOD_classTransitive HOD_separation HOD_bound φ a ha x hx hR


/-- z is an r-minimal element of y. -/
def IsLeastIn (r : ZFSet.{u} → ZFSet.{u} → Prop) (y z : ZFSet.{u}) : Prop :=
  z ∈ y ∧ ∀ w ∈ y, ¬ r w z

/-- The function choosing r-minimal elements from the members of x. -/
noncomputable def leastChoice (r : ZFSet.{u} → ZFSet.{u} → Prop) (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (IsLeastIn r) x (ZFSet.sUnion x)

def LeastPair (r : ZFSet.{u} → ZFSet.{u} → Prop) (x p : ZFSet.{u}) : Prop :=
  ∃ y ∈ x, ∃ z ∈ y, p = ZFSet.pair y z ∧ IsLeastIn r y z

theorem mem_leastChoice {r : ZFSet.{u} → ZFSet.{u} → Prop} {x p : ZFSet.{u}} :
    p ∈ leastChoice r x ↔ LeastPair r x p := by
  rw [leastChoice, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨y, hy, z, _, e, h⟩
    exact ⟨y, hy, z, h.1, e, h⟩
  · rintro ⟨y, hy, z, hz, e, h⟩
    exact ⟨y, hy, z, ZFSet.mem_sUnion.2 ⟨y, hy, hz⟩, e, h⟩

theorem WellOrders.leastChoice {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}
    {K : ZFSet.{u} → Prop} (wo : WellOrders K r) (hK : ∀ y ∈ x, ∀ z ∈ y, K z) :
    IsChoiceFunction x (ImOdLc.leastChoice r x) := by
  have g : ∀ y z, ZFSet.pair y z ∈ ImOdLc.leastChoice r x ↔ y ∈ x ∧ IsLeastIn r y z := fun y z => by
    rw [mem_leastChoice]
    refine ⟨fun ⟨_, hy, _, _, e, h⟩ => ?_, fun h => ⟨y, h.1, z, h.2.1, rfl, h.2⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e; exact ⟨hy, h⟩
  refine ⟨fun p hp => (mem_leastChoice.1 hp).imp fun _ h => ⟨h.1, h.2.imp fun _ k => ⟨k.1, k.2.1⟩⟩,
    fun y hy hne => ?_, fun y z₁ z₂ h1 h2 => ?_⟩
  · obtain ⟨z, hz⟩ := (ZFSet.eq_empty_or_nonempty y).resolve_left hne
    obtain ⟨m, _, hm, l⟩ := wo.least (· ∈ y) ⟨z, hK y hy z hz, hz⟩
    exact ⟨m, hm, (g y m).2 ⟨hy, hm, fun w hw => l w (hK y hy w hw) hw⟩⟩
  · obtain ⟨hy, h1⟩ := (g _ _).1 h1
    obtain ⟨_, h2⟩ := (g _ _).1 h2
    exact (((wo.total (hK y hy _ h1.1) (hK y hy _ h2.1)).resolve_left (h2.2 _ h1.1)).resolve_right
      (h1.2 _ h2.1))

theorem HOD_orderedPair {x y : ZFSet.{u}} (hx : x ∈ HOD) (hy : y ∈ HOD) : ZFSet.pair x y ∈ HOD :=
  HOD_pair (by simpa using HOD_pair hx hx) (HOD_pair hx hy)

theorem wellOrders_OD : WellOrders (· ∈ (OD : ZFClass.{u})) (GODLT (Set.univ : ZFClass.{u})) :=
  (gODOrder_wo fun _ => exists_gName).congr fun _ _ _ _ => gODLT_iff.symm

def LeastODPair (x p : ZFSet.{u}) : Prop := LeastPair (GODLT (Set.univ : ZFClass.{u})) x p

set_option maxHeartbeats 4000000 in
theorem UniformDef.leastODPair {α : Type} (x p : α) : UniformDef (InV.{u})
    (fun _ (a : α → ZFSet.{u}) => LeastODPair (a x) (a p)) := by
  have h : UniformDef InV.{u} (fun D (a : α → ZFSet.{u}) => LeastPair (GODLT D) (a x) (a p)) := by
    unfold LeastPair IsLeastIn; definability
  exact h.toOnly rfl

theorem OD_prod {x y : ZFSet.{u}} (hx : x ∈ OD) (hy : y ∈ OD) : ZFSet.prod x y ∈ OD :=
  OD_of_def _ (par2 (C := OD) hx hy) (fun v => ∀ p ∈ (Set.univ : ZFClass.{u}), p ∈ v none ↔ ∃ a ∈ v (some 0), ∃ b ∈ v (some 1), p = ZFSet.pair a b)
    (VDef.of (P := fun D (v : Option (Fin 2) → ZFSet.{u}) =>
      ∀ p ∈ D, p ∈ v none ↔ ∃ a ∈ v (some 0), ∃ b ∈ v (some 1), p = ZFSet.pair a b) (by definability))
    fun _ => Iff.trans (forall_congr' fun _ => imp_iff_right trivial) (ext_iff fun _ => ZFSet.mem_prod)


/-- Choice holds in HOD, witnessed by a choice function inside HOD. -/
theorem HOD_choice {x : ZFSet.{u}} (hx : x ∈ HOD) :
    ∃ f ∈ (HOD : ZFClass.{u}), IsChoiceFunction x f := by
  have hK : ∀ y ∈ x, ∀ z ∈ y, z ∈ (OD : ZFClass.{u}) :=
    fun _ hy _ hz => (HOD_transitive (HOD_transitive hx hy) hz).1
  have ch := wellOrders_OD.leastChoice hK
  refine ⟨_, ?_, ch⟩
  rw [show leastChoice (GODLT (Set.univ : ZFClass.{u})) x =
      ZFSet.sep (LeastODPair x) (ZFSet.prod x (ZFSet.sUnion x)) from ZFSet.ext fun p => by
    rw [ZFSet.mem_sep, LeastODPair, ← mem_leastChoice]
    exact (and_iff_right_of_imp fun h => by
      obtain ⟨y, hy, z, hz, rfl, _⟩ := mem_leastChoice.1 h
      exact mem_prod_pair hy (ZFSet.mem_sUnion.2 ⟨y, hy, hz⟩)).symm]
  refine HOD_sep _ (par1 (C := OD) hx.1) (OD_prod hx.1 (OD_union hx.1))
    (fun p z => LeastODPair (p 0) z) (UniformDef.leastODPair _ _) fun z _ h => ?_
  obtain ⟨y, hy, w, hw, rfl⟩ := ch.1 z (mem_leastChoice.2 h)
  exact HOD_orderedPair (HOD_transitive hx hy) (HOD_transitive (HOD_transitive hx hy) hw)

theorem HOD_modelsZF : ModelsZFClass (HOD : ZFClass.{u}) where
  transitive := HOD_classTransitive
  extensionality := fun _ hx _ hy h => (eq_iff_transitive HOD_classTransitive hx hy).2 h
  empty := empty_mem_HOD
  pairing := fun _ hx _ hy => HOD_pair hx hy
  union := fun _ hx => HOD_union hx
  powerset := fun x hx => ⟨powerHOD x, HOD_powerset hx, fun _ => mem_powerHOD⟩
  infinity := ⟨_, HOD_infinity⟩
  foundation := classFoundation HOD_classTransitive
  separation := HOD_separation
  replacement := HOD_replacement

/-- **Myhill–Scott.** HOD satisfies all axioms of ZFC. -/
theorem HOD_modelsZFC : ModelsZFCClass (HOD : ZFClass.{u}) :=
  ⟨HOD_modelsZF, fun _ => HOD_choice⟩

end ImOdLc
