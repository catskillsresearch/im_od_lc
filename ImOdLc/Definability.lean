module

public import ImOdLc.Scott1961
public import Lean.Elab.Tactic

/-!
# A compositional library for first-order definability

Predicates on sets are shown to be first-order definable by combining simpler predicates.
A single formula defines the predicate uniformly over a collection of classes.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- Extend an assignment by a new quantified variable. -/
def ext {α : Type} {A : Type*} (a : α → A) (x : A) : α ⊕ Unit → A :=
  Sum.elim a (fun _ => x)

/-- Satisfaction in a class, for an assignment of arbitrary sets. -/
def CSat (D : ZFClass.{u}) {α : Type} (φ : SetFormula α) (a : α → ZFSet.{u}) : Prop :=
  ∃ h : ∀ i, a i ∈ D, φ.Realize (fun i => (⟨a i, h i⟩ : ↥D))

/-- The class of elements of a set. -/
def asClass (M : ZFSet.{u}) : ZFClass.{u} := {x | x ∈ M}

/-- A class is transitive. -/
def ClassTransitive (D : ZFClass.{u}) : Prop :=
  ∀ x ∈ D, ∀ y ∈ x, y ∈ D

theorem csats_class {D : ZFClass.{u}} {α : Type} (φ : SetFormula α) (a : α → ↥D) :
    CSat D φ (fun i => (a i).1) ↔ φ.Realize a := by
  constructor
  · rintro ⟨_, hs⟩
    exact hs
  · intro h
    exact ⟨fun i => (a i).2, h⟩

theorem csat_eq_realize {D : ZFClass.{u}} {α : Type} {a : α → ZFSet.{u}}
    (ha : ∀ i, a i ∈ D) (φ : SetFormula α) :
    CSat D φ a ↔ φ.Realize (fun i => (⟨a i, ha i⟩ : ↥D)) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨ha, h⟩⟩

theorem csat_asClass {M : ZFSet.{u}} {α : Type} (φ : SetFormula α) (a : α → ↥M) :
    CSat (asClass M) φ (fun i => (a i).1) ↔ φ.Realize a := by
  have hiso := Ultrapower.realize_of_iso
    (A := ↥M) (B := ↥(asClass M))
    (fun x => ⟨x.1, x.2⟩)
    (fun x y h => Subtype.ext (congrArg (fun z : ↥(asClass M) => z.1) h))
    (fun y => ⟨⟨y.1, y.2⟩, rfl⟩)
    (fun _ _ => Iff.rfl) φ a default
  have hd : ((fun x : ↥M => (⟨x.1, x.2⟩ : ↥(asClass M))) ∘ (default : Fin 0 → ↥M)) =
      (default : Fin 0 → ↥(asClass M)) := Subsingleton.elim _ _
  rw [hd] at hiso
  rw [csat_eq_realize (D := asClass M) (a := fun i => (a i).1) (fun i => (a i).2)]
  exact hiso

/-- A predicate is definable uniformly over a collection of classes. -/
def UniformDef (𝒞 : ZFClass.{u} → Prop) {α : Type}
    (P : ZFClass.{u} → (α → ZFSet.{u}) → Prop) : Prop :=
  ∃ φ : SetFormula α, ∀ D, 𝒞 D → ∀ a : α → ZFSet.{u},
    (∀ i, a i ∈ D) → (CSat D φ a ↔ P D a)

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} {α β : Type}
variable {P Q : ZFClass.{u} → (α → ZFSet.{u}) → Prop}

theorem congr (h : UniformDef 𝒞 P)
    (he : ∀ D, 𝒞 D → ∀ a : α → ZFSet.{u}, (∀ i, a i ∈ D) → (P D a ↔ Q D a)) :
    UniformDef 𝒞 Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun D hD a ha => (hφ D hD a ha).trans (he D hD a ha)⟩

theorem mono {𝒞' : ZFClass.{u} → Prop} (h : UniformDef 𝒞 P)
    (hs : ∀ D, 𝒞' D → 𝒞 D) : UniformDef 𝒞' P := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun D hD => hφ D (hs D hD)⟩

theorem mem (i j : α) : UniformDef 𝒞 (fun _ a => a i ∈ a j) := by
  refine ⟨memFormula i j, fun D _ a ha => ?_⟩
  rw [csat_eq_realize ha]
  exact realize_memFormula i j _

theorem eq (i j : α) : UniformDef 𝒞 (fun _ a => a i = a j) := by
  refine ⟨eqFormula i j, fun D _ a ha => ?_⟩
  rw [csat_eq_realize ha, realize_eqFormula]
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

theorem neg (h : UniformDef 𝒞 P) : UniformDef 𝒞 (fun D a => ¬ P D a) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.not, fun D hD a ha => ?_⟩
  rw [csat_eq_realize ha]
  exact not_congr ((csat_eq_realize ha φ).symm.trans (hφ D hD a ha))

theorem imp (h : UniformDef 𝒞 P) (k : UniformDef 𝒞 Q) :
    UniformDef 𝒞 (fun D a => P D a → Q D a) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := k
  refine ⟨φ.imp ψ, fun D hD a ha => ?_⟩
  rw [csat_eq_realize ha]
  exact imp_congr ((csat_eq_realize ha φ).symm.trans (hφ D hD a ha))
    ((csat_eq_realize ha ψ).symm.trans (hψ D hD a ha))

theorem and (h : UniformDef 𝒞 P) (k : UniformDef 𝒞 Q) :
    UniformDef 𝒞 (fun D a => P D a ∧ Q D a) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := k
  refine ⟨φ ⊓ ψ, fun D hD a ha => ?_⟩
  rw [csat_eq_realize ha, Formula.realize_inf]
  exact and_congr ((csat_eq_realize ha φ).symm.trans (hφ D hD a ha))
    ((csat_eq_realize ha ψ).symm.trans (hψ D hD a ha))

theorem or (h : UniformDef 𝒞 P) (k : UniformDef 𝒞 Q) :
    UniformDef 𝒞 (fun D a => P D a ∨ Q D a) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := k
  refine ⟨φ ⊔ ψ, fun D hD a ha => ?_⟩
  rw [csat_eq_realize ha, Formula.realize_sup]
  exact or_congr ((csat_eq_realize ha φ).symm.trans (hφ D hD a ha))
    ((csat_eq_realize ha ψ).symm.trans (hψ D hD a ha))

theorem iff (h : UniformDef 𝒞 P) (k : UniformDef 𝒞 Q) :
    UniformDef 𝒞 (fun D a => P D a ↔ Q D a) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := k
  refine ⟨φ.iff ψ, fun D hD a ha => ?_⟩
  rw [csat_eq_realize ha, Formula.realize_iff]
  exact iff_congr ((csat_eq_realize ha φ).symm.trans (hφ D hD a ha))
    ((csat_eq_realize ha ψ).symm.trans (hψ D hD a ha))

theorem relabel {R : ZFClass.{u} → (β → ZFSet.{u}) → Prop}
    (h : UniformDef 𝒞 R) (f : β → α) :
    UniformDef 𝒞 (fun D a => R D (a ∘ f)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.relabel f, fun D hD a ha => ?_⟩
  rw [csat_eq_realize ha, Formula.realize_relabel]
  exact (csat_eq_realize (D := D) (a := a ∘ f) (fun i => ha (f i)) φ).symm.trans
    (hφ D hD (a ∘ f) (fun i => ha (f i)))

theorem ex {R : ZFClass.{u} → (α ⊕ Unit → ZFSet.{u}) → Prop}
    (h : UniformDef 𝒞 R) :
    UniformDef 𝒞 (fun D a => ∃ x ∈ D, R D (ext a x)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨exFormula φ, fun D hD a ha => ?_⟩
  rw [csat_eq_realize ha, realize_exFormula]
  have hext : ∀ x (hx : x ∈ D), ∀ i, ext a x i ∈ D := by
    intro x hx i
    cases i with
    | inl i => exact ha i
    | inr i => exact hx
  have hrel : ∀ x (hx : x ∈ D),
      φ.Realize (Sum.elim (fun i => (⟨a i, ha i⟩ : ↥D)) (fun _ : Unit => ⟨x, hx⟩)) ↔
        R D (ext a x) := by
    intro x hx
    rw [← hφ D hD (ext a x) (hext x hx), csat_eq_realize (hext x hx)]
    have : (fun i => (⟨ext a x i, hext x hx i⟩ : ↥D)) =
        Sum.elim (fun i => (⟨a i, ha i⟩ : ↥D)) (fun _ : Unit => ⟨x, hx⟩) := by
      funext i
      cases i <;> rfl
    rw [this]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, x.2, (hrel x.1 x.2).1 hx⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨⟨x, hx⟩, (hrel x hx).2 hr⟩

theorem all {R : ZFClass.{u} → (α ⊕ Unit → ZFSet.{u}) → Prop}
    (h : UniformDef 𝒞 R) :
    UniformDef 𝒞 (fun D a => ∀ x ∈ D, R D (ext a x)) := by
  apply (neg (ex (neg h))).congr
  intro D _ a _
  push Not
  rfl

theorem truth : UniformDef 𝒞 (α := α) (fun _ _ => True) := by
  refine ⟨⊤, fun D _ a ha => ?_⟩
  rw [csat_eq_realize ha]
  simp

theorem falsity : UniformDef 𝒞 (α := α) (fun _ _ => False) := by
  refine ⟨⊥, fun D _ a ha => ?_⟩
  rw [csat_eq_realize ha]
  simp

end UniformDef

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} {α β : Type}

theorem bex (h𝒞 : ∀ D, 𝒞 D → ClassTransitive D) (i : α)
    {R : ZFClass.{u} → (α ⊕ Unit → ZFSet.{u}) → Prop} (h : UniformDef 𝒞 R) :
    UniformDef 𝒞 (fun D a => ∃ x ∈ a i, R D (ext a x)) := by
  apply (ex (and (mem (Sum.inr ()) (Sum.inl i)) h)).congr
  intro D hD a ha
  constructor
  · rintro ⟨x, _, hx, hr⟩
    exact ⟨x, hx, hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨x, h𝒞 D hD _ (ha i) x hx, hx, hr⟩

theorem ball (h𝒞 : ∀ D, 𝒞 D → ClassTransitive D) (i : α)
    {R : ZFClass.{u} → (α ⊕ Unit → ZFSet.{u}) → Prop} (h : UniformDef 𝒞 R) :
    UniformDef 𝒞 (fun D a => ∀ x ∈ a i, R D (ext a x)) := by
  apply (all (imp (mem (Sum.inr ()) (Sum.inl i)) h)).congr
  intro D hD a ha
  constructor
  · intro h x hx
    exact h x (h𝒞 D hD _ (ha i) x hx) hx
  · intro h x _ hx
    exact h x hx

end UniformDef

@[simp] theorem ext_inl {α : Type} {A : Type*} (a : α → A) (x : A) (i : α) :
    ext a x (Sum.inl i) = a i := rfl

@[simp] theorem ext_inr {α : Type} {A : Type*} (a : α → A) (x : A) (i : Unit) :
    ext a x (Sum.inr i) = x := rfl

/-- The collection of all transitive classes. -/
def TransitiveClasses (D : ZFClass.{u}) : Prop := ClassTransitive D


namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} {α β : Type}

theorem exists_of {Q : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → Prop}
    (h : UniformDef 𝒞 (fun D (b : α ⊕ Unit → ZFSet.{u}) =>
      Q D (fun i => b (Sum.inl i)) (b (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => ∃ x ∈ D, Q D a x) := h.ex

theorem forall_of {Q : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → Prop}
    (h : UniformDef 𝒞 (fun D (b : α ⊕ Unit → ZFSet.{u}) =>
      Q D (fun i => b (Sum.inl i)) (b (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => ∀ x ∈ D, Q D a x) := h.all

theorem bexists_of (h𝒞 : ∀ D, 𝒞 D → ClassTransitive D) (i : α)
    {Q : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → Prop}
    (h : UniformDef 𝒞 (fun D (b : α ⊕ Unit → ZFSet.{u}) =>
      Q D (fun j => b (Sum.inl j)) (b (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => ∃ x ∈ a i, Q D a x) := bex h𝒞 i h

theorem bforall_of (h𝒞 : ∀ D, 𝒞 D → ClassTransitive D) (i : α)
    {Q : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → Prop}
    (h : UniformDef 𝒞 (fun D (b : α ⊕ Unit → ZFSet.{u}) =>
      Q D (fun j => b (Sum.inl j)) (b (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => ∀ x ∈ a i, Q D a x) := ball h𝒞 i h

end UniformDef


/-- A collection of classes consisting entirely of transitive classes. -/
class TransitiveCollection (𝒞 : ZFClass.{u} → Prop) : Prop where
  transitive : ∀ {D : ZFClass.{u}}, 𝒞 D → ClassTransitive D

instance : TransitiveCollection (TransitiveClasses : ZFClass.{u} → Prop) :=
  ⟨fun h => h⟩

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} {α : Type}

theorem bmem_ex [TransitiveCollection 𝒞] (i : α)
    {Q : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → Prop}
    (h : UniformDef 𝒞 (fun D (b : α ⊕ Unit → ZFSet.{u}) =>
      Q D (fun j => b (Sum.inl j)) (b (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => ∃ x ∈ a i, Q D a x) :=
  bex (fun _ hD => TransitiveCollection.transitive hD) i h

theorem bmem_all [TransitiveCollection 𝒞] (i : α)
    {Q : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → Prop}
    (h : UniformDef 𝒞 (fun D (b : α ⊕ Unit → ZFSet.{u}) =>
      Q D (fun j => b (Sum.inl j)) (b (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => ∀ x ∈ a i, Q D a x) :=
  ball (fun _ hD => TransitiveCollection.transitive hD) i h

end UniformDef


open Lean Elab Tactic Meta in
/-- The head symbol of the proposition expressed by a definability predicate. -/
meta def definabilityHead (e : Expr) : Option Name :=
  let e := e.consumeMData
  if e.isAppOf ``ImOdLc.UniformDef then
    let p := e.appArg!.consumeMData
    match p with
    | .lam _ _ (.lam _ _ body _) _ => body.consumeMData.getAppFn.constName?
    | _ => none
  else none

open Lean Elab Tactic Meta in
/-- Apply a previously proved definability lemma with the same head symbol. -/
elab "def_atom" : tactic => do
  let g ← getMainGoal
  let env ← getEnv
  let target ← instantiateMVars (← g.getType)
  let some head := definabilityHead target | throwError "no head symbol"
  let mut candidates : Array Name := #[]
  let consider := fun (acc : Array Name) (ci : ConstantInfo) =>
    if (`ImOdLc.UniformDef).isPrefixOf ci.name && (ci.isTheorem || ci.isAxiom) then
      let rec conclusion : Expr → Expr
        | .forallE _ _ body _ => conclusion body
        | e => e
      if definabilityHead (conclusion ci.type) == some head then acc.push ci.name else acc
    else acc
  for i in [0:env.header.moduleNames.size] do
    if (`ImOdLc).isPrefixOf env.header.moduleNames[i]! then
      for n in env.header.moduleData[i]!.constNames do
        if (`ImOdLc.UniformDef).isPrefixOf n then
          if let some ci := env.find? n then
            candidates := consider candidates ci
  candidates := env.constants.map₂.foldl (fun acc _ ci => consider acc ci) candidates
  for n in candidates.reverse do
    let saved ← saveState
    try
      let rest ← g.withContext do
        let e ← mkConstWithFreshMVarLevels n
        g.apply e
      let mut ok := true
      for m in rest do
        let t ← instantiateMVars (← m.getType)
        if t.isAppOf ``ImOdLc.UniformDef then
          ok := false
      if ok then
        replaceMainGoal rest
        evalTactic (← `(tactic| all_goals (first | assumption | infer_instance)))
        if (← getGoals).isEmpty then
          return
      saved.restore
    catch _ =>
      saved.restore
  throwError "no definability lemma applies"

open Lean Elab Tactic Meta in
/-- Beta-reduce the current goal without unfolding definitions. -/
elab "def_normalize" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' := t.replace fun e =>
    match e with
    | Expr.app (Expr.lam _ _ b _) a => some (b.instantiate1 a)
    | _ => none
  if t' != t then
    replaceMainGoal [← g.replaceTargetDefEq t']
  else
    throwError "no beta redex"

open Lean Elab Tactic Meta in
/-- Apply the compositional rule matching the outer syntax of the goal. -/
elab "def_dispatch" : tactic => do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless target.isAppOf ``ImOdLc.UniformDef do
    throwError "not a definability goal"
  let .lam _ _ (.lam _ _ body _) _ := target.appArg!.consumeMData
    | throwError "expected a predicate"
  let body := body.consumeMData
  match body with
  | .forallE _ _ inner _ =>
    if !inner.hasLooseBVar 0 then
      evalTactic (← `(tactic| apply UniformDef.imp))
    else
    match inner with
    | .forallE _ dom _ _ =>
      if dom.isAppOf ``Membership.mem then
        let args := dom.getAppArgs
        let bound := args.back!
        if bound.isAppOfArity ``Set.univ 0 then
          evalTactic (← `(tactic| apply UniformDef.forall_of))
        else
          evalTactic (← `(tactic| first | apply UniformDef.bmem_all | apply UniformDef.forall_of))
      else
        throwError "unsupported universal quantifier"
    | _ => throwError "unsupported universal quantifier"
  | _ =>
    match body.getAppFn.constName? with
    | some n =>
      if n == ``Not then evalTactic (← `(tactic| apply UniformDef.neg))
      else if n == ``And then evalTactic (← `(tactic| apply UniformDef.and))
      else if n == ``Or then evalTactic (← `(tactic| apply UniformDef.or))
      else if n == ``Iff then evalTactic (← `(tactic| apply UniformDef.iff))
      else if n == ``Exists then
        evalTactic (← `(tactic| first | apply UniformDef.bmem_ex | apply UniformDef.exists_of))
      else if n == ``True then evalTactic (← `(tactic| exact UniformDef.truth))
      else if n == ``False then evalTactic (← `(tactic| exact UniformDef.falsity))
      else if n == ``Membership.mem then
        evalTactic (← `(tactic| first | exact UniformDef.mem _ _ | def_atom))
      else if n == ``Eq then
        evalTactic (← `(tactic| first | exact UniformDef.eq _ _ | def_atom))
      else evalTactic (← `(tactic| def_atom))
    | none => throwError "unsupported predicate"

/-- Close a uniform definability goal using the compositional rules. -/
macro "definability" : tactic => `(tactic| repeat' first | def_normalize | def_dispatch)

/-- The ordered pair of x and y belongs to f. -/
def GraphMem (f x y : ZFSet.{u}) : Prop := ZFSet.pair x y ∈ f

/-- A set consisting entirely of ordered pairs. -/
def IsRelation (f : ZFSet.{u}) : Prop :=
  ∀ p ∈ f, ∃ x y, p = ZFSet.pair x y

/-- Two sets are equal if they have the same elements, checked inside a transitive class. -/
theorem eq_iff_transitive {D : ZFClass.{u}} (hD : ClassTransitive D) {x y : ZFSet.{u}}
    (hx : x ∈ D) (hy : y ∈ D) :
    x = y ↔ ∀ z ∈ D, (z ∈ x ↔ z ∈ y) := by
  constructor
  · rintro rfl z _
    rfl
  · intro h
    ext z
    constructor
    · intro hz
      exact (h z (hD x hx z hz)).1 hz
    · intro hz
      exact (h z (hD y hy z hz)).2 hz

/-- Characterize a set by a property of its elements inside a transitive class. -/
theorem eq_iff_of_transitive {D : ZFClass.{u}} (hD : ClassTransitive D)
    {x y : ZFSet.{u}} (hx : x ∈ D) (hy : y ∈ D) (P : ZFSet.{u} → Prop)
    (hP : ∀ z ∈ D, (P z ↔ z ∈ y)) :
    x = y ↔ ∀ z ∈ D, (z ∈ x ↔ P z) := by
  rw [eq_iff_transitive hD hx hy]
  exact forall_congr' fun z => forall_congr' fun hz => iff_congr Iff.rfl (hP z hz).symm

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem subset (i j : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a i ⊆ a j) := by
  apply UniformDef.congr (P := fun _ a => ∀ x ∈ a i, x ∈ a j)
  · definability
  · intro D _ a _
    rfl

theorem empty (i : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a i = ∅) := by
  apply UniformDef.congr (P := fun _ a => ∀ x ∈ a i, False)
  · definability
  · intro D _ a _
    constructor
    · intro h
      ext x
      exact ⟨fun hx => (h x hx).elim, fun hx => (ZFSet.notMem_empty x hx).elim⟩
    · intro h x hx
      rw [h] at hx
      exact ZFSet.notMem_empty x hx

theorem unorderedPair (p i j : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a p = {a i, a j}) := by
  apply UniformDef.congr
    (P := fun D a => (a i ∈ a p ∧ a j ∈ a p) ∧ ∀ x ∈ a p, x = a i ∨ x = a j)
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨⟨hi, hj⟩, h⟩
      ext x
      rw [ZFSet.mem_pair]
      constructor
      · exact h x
      · rintro (rfl | rfl)
        · exact hi
        · exact hj
    · intro h
      rw [h]
      simp

theorem singleton (p i : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a p = {a i}) := by
  apply (unorderedPair (𝒞 := 𝒞) p i i).congr
  intro D _ a _
  rw [ZFSet.pair_eq_singleton]

theorem successor (p i : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a p = insert (a i) (a i)) := by
  apply UniformDef.congr
    (P := fun D a => a i ∈ a p ∧ a i ⊆ a p ∧ ∀ x ∈ a p, x = a i ∨ x ∈ a i)
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨hi, hs, h⟩
      ext x
      rw [ZFSet.mem_insert_iff]
      constructor
      · exact h x
      · rintro (rfl | hx)
        · exact hi
        · exact hs hx
    · intro h
      rw [h]
      refine ⟨ZFSet.mem_insert _ _, ?_, ?_⟩
      · intro x hx
        exact ZFSet.mem_insert_iff.2 (Or.inr hx)
      · intro x hx
        exact ZFSet.mem_insert_iff.1 hx

theorem orderedPair (p i j : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a p = ZFSet.pair (a i) (a j)) := by
  apply UniformDef.congr
    (P := fun D a => ∃ s ∈ a p, ∃ t ∈ a p,
      s = {a i} ∧ t = {a i, a j} ∧ a p = {s, t})
  · definability
  · intro D hD a ha
    constructor
    · rintro ⟨s, _, t, _, rfl, rfl, h⟩
      exact h
    · intro h
      refine ⟨{a i}, ?_, {a i, a j}, ?_, rfl, rfl, h⟩ <;>
        rw [h] <;> simp [ZFSet.pair]


theorem graphMem (f i j : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => GraphMem (a f) (a i) (a j)) := by
  apply UniformDef.congr
    (P := fun D a => ∃ p ∈ a f, p = ZFSet.pair (a i) (a j))
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro h
      exact ⟨_, h, rfl⟩

theorem relation (f : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => IsRelation (a f)) := by
  apply UniformDef.congr
    (P := fun D a => ∀ p ∈ a f, ∃ s ∈ p, ∃ x ∈ s, ∃ t ∈ p, ∃ y ∈ t,
      p = ZFSet.pair x y)
  · definability
  · intro D _ a _
    constructor
    · intro h p hp
      obtain ⟨s, _, x, _, t, _, y, _, he⟩ := h p hp
      exact ⟨x, y, he⟩
    · intro h p hp
      obtain ⟨x, y, rfl⟩ := h p hp
      exact ⟨{x}, by simp [ZFSet.pair], x, by simp,
        {x, y}, by simp [ZFSet.pair], y, by simp, rfl⟩

theorem transitiveSet (i : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => (a i).IsTransitive) := by
  apply UniformDef.congr (P := fun _ a => ∀ x ∈ a i, ∀ y ∈ x, y ∈ a i)
  · definability
  · intro D _ a _
    rfl

theorem ordinal (i : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => (a i).IsOrdinal) := by
  apply UniformDef.congr
    (P := fun _ a => (a i).IsTransitive ∧ ∀ x ∈ a i, x.IsTransitive)
  · definability
  · intro D _ a _
    exact ZFSet.isOrdinal_iff_forall_mem_isTransitive.symm

end UniformDef

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem sUnion (p i : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a p = ZFSet.sUnion (a i)) := by
  apply UniformDef.congr
    (P := fun D a => (∀ x ∈ a p, ∃ y ∈ a i, x ∈ y) ∧
      (∀ y ∈ a i, ∀ x ∈ y, x ∈ a p))
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      rw [ZFSet.mem_sUnion]
      exact ⟨h1 x, fun ⟨y, hy, hx⟩ => h2 y hy x hx⟩
    · intro h
      rw [h]
      constructor
      · intro x hx
        exact ZFSet.mem_sUnion.1 hx
      · intro y hy x hx
        exact ZFSet.mem_sUnion.2 ⟨y, hy, hx⟩

theorem inter (p i j : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a p = a i ∩ a j) := by
  apply UniformDef.congr
    (P := fun D a => (∀ x ∈ a p, x ∈ a i ∧ x ∈ a j) ∧
      (∀ x ∈ a i, x ∈ a j → x ∈ a p))
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      rw [ZFSet.mem_inter]
      exact ⟨h1 x, fun h => h2 x h.1 h.2⟩
    · intro h
      rw [h]
      simp only [ZFSet.mem_inter]
      exact ⟨fun _ h => h, fun _ h1 h2 => ⟨h1, h2⟩⟩

theorem diff (p i j : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a p = a i \ a j) := by
  apply UniformDef.congr
    (P := fun D a => (∀ x ∈ a p, x ∈ a i ∧ ¬ x ∈ a j) ∧
      (∀ x ∈ a i, ¬ x ∈ a j → x ∈ a p))
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      rw [ZFSet.mem_sdiff]
      exact ⟨h1 x, fun h => h2 x h.1 h.2⟩
    · intro h
      rw [h]
      simp only [ZFSet.mem_sdiff]
      exact ⟨fun _ h => h, fun _ h1 h2 => ⟨h1, h2⟩⟩

end UniformDef

/-- A transitive class closed under pairing and power sets. -/
def ClosedClass (D : ZFClass.{u}) : Prop :=
  ClassTransitive D ∧ (∅ : ZFSet.{u}) ∈ D ∧
    (∀ x ∈ D, ∀ y ∈ D, ({x, y} : ZFSet.{u}) ∈ D) ∧
    (∀ x ∈ D, ZFSet.powerset x ∈ D) ∧
    (∀ x ∈ D, ∀ y ⊆ x, y ∈ D) ∧
    (∀ x ∈ D, ZFSet.sUnion x ∈ D)

instance : TransitiveCollection (ClosedClass : ZFClass.{u} → Prop) :=
  ⟨fun h => h.1⟩

namespace ClosedClass

variable {D : ZFClass.{u}}

theorem singleton (h : ClosedClass D) {x : ZFSet.{u}} (hx : x ∈ D) :
    ({x} : ZFSet.{u}) ∈ D := by
  simpa using h.2.2.1 x hx x hx

theorem orderedPair (h : ClosedClass D) {x y : ZFSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    ZFSet.pair x y ∈ D :=
  h.2.2.1 _ (h.singleton hx) _ (h.2.2.1 x hx y hy)

theorem sep (h : ClosedClass D) {x : ZFSet.{u}} (hx : x ∈ D) (p : ZFSet.{u} → Prop) :
    ZFSet.sep p x ∈ D :=
  h.2.2.2.2.1 x hx _ ZFSet.sep_subset

theorem sUnion (h : ClosedClass D) {x : ZFSet.{u}} (hx : x ∈ D) :
    ZFSet.sUnion x ∈ D := h.2.2.2.2.2 x hx

theorem powerset (h : ClosedClass D) {x : ZFSet.{u}} (hx : x ∈ D) :
    ZFSet.powerset x ∈ D := h.2.2.2.1 x hx

theorem subset (h : ClosedClass D) {x y : ZFSet.{u}} (hx : x ∈ D) (hy : y ⊆ x) :
    y ∈ D := h.2.2.2.2.1 x hx y hy

theorem union (h : ClosedClass D) {x y : ZFSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    x ∪ y ∈ D := h.sUnion (h.2.2.1 x hx y hy)

theorem prod (h : ClosedClass D) {x y : ZFSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    ZFSet.prod x y ∈ D :=
  h.subset (h.powerset (h.powerset (h.union hx hy))) (by unfold ZFSet.prod ZFSet.pairSep; exact ZFSet.sep_subset)

theorem funs (h : ClosedClass D) {x y : ZFSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    ZFSet.funs x y ∈ D :=
  h.subset (h.powerset (h.prod hx hy)) (by unfold ZFSet.funs; exact ZFSet.sep_subset)

end ClosedClass

theorem closedClass_univ : ClosedClass (Set.univ : ZFClass.{u}) := by
  simp [ClosedClass, ClassTransitive]

theorem closedClass_V {θ : Ordinal.{u}} (hθ : IsLimitOrd θ) :
    ClosedClass (asClass (V θ : ZFSet.{u})) := by
  refine ⟨?_, limit_empty_mem hθ, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact V_transitive hx hy
  · intro x hx y hy
    exact limit_pair_mem hθ hx hy
  · intro x hx
    exact limit_powerset_mem hθ hx
  · intro x hx y hy
    exact V_subset_of_mem hy hx
  · intro x hx
    exact union_mem_V hx

/-- A collection of transitive classes closed under the basic set operations. -/
class ClosedCollection (𝒞 : ZFClass.{u} → Prop) : Prop extends TransitiveCollection 𝒞 where
  closed : ∀ {D : ZFClass.{u}}, 𝒞 D → ClosedClass D

instance : ClosedCollection (ClosedClass : ZFClass.{u} → Prop) where
  transitive := fun h => h.1
  closed := fun h => h

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop}

theorem powerset [ClosedCollection 𝒞] {α : Type} (p i : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a p = ZFSet.powerset (a i)) := by
  apply UniformDef.congr
    (P := fun D a => (∀ x ∈ a p, x ⊆ a i) ∧
      (∀ x ∈ D, x ⊆ a i → x ∈ a p))
  · definability
  · intro D hD a ha
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      rw [ZFSet.mem_powerset]
      constructor
      · exact h1 x
      · intro hx
        exact h2 x ((ClosedCollection.closed hD).2.2.2.2.1 _ (ha i) x hx) hx
    · intro h
      rw [h]
      simp only [ZFSet.mem_powerset]
      exact ⟨fun _ h => h, fun _ _ h => h⟩

end UniformDef

/-- f is a function with domain x, with no restriction on its codomain. -/
def IsFunctionOn (f x : ZFSet.{u}) : Prop :=
  IsRelation f ∧
    (∀ y ∈ x, ∃ z, GraphMem f y z) ∧
    (∀ y z, GraphMem f y z → y ∈ x) ∧
    (∀ y z₁ z₂, GraphMem f y z₁ → GraphMem f y z₂ → z₁ = z₂)

theorem pair_components_mem {D : ZFClass.{u}} (hD : ClassTransitive D)
    {f x y : ZFSet.{u}} (hf : f ∈ D) (h : GraphMem f x y) : x ∈ D ∧ y ∈ D := by
  have hp : ZFSet.pair x y ∈ D := hD f hf _ h
  have hs : ({x} : ZFSet.{u}) ∈ D := hD _ hp _ (by simp [ZFSet.pair])
  have ht : ({x, y} : ZFSet.{u}) ∈ D := hD _ hp _ (by simp [ZFSet.pair])
  exact ⟨hD _ hs _ (by simp), hD _ ht _ (by simp)⟩

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem functionOn (f x : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => IsFunctionOn (a f) (a x)) := by
  apply UniformDef.congr
    (P := fun D a => IsRelation (a f) ∧
      (∀ y ∈ a x, ∃ z ∈ D, GraphMem (a f) y z) ∧
      (∀ y ∈ D, ∀ z ∈ D, GraphMem (a f) y z → y ∈ a x) ∧
      (∀ y ∈ D, ∀ z₁ ∈ D, ∀ z₂ ∈ D,
        GraphMem (a f) y z₁ → GraphMem (a f) y z₂ → z₁ = z₂))
  · definability
  · intro D hD a ha
    have hT : ClassTransitive D := TransitiveCollection.transitive hD
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨z, _, hz⟩ := h2 y hy
        exact ⟨z, hz⟩
      · intro y z hyz
        obtain ⟨hy, hz⟩ := pair_components_mem hT (ha f) hyz
        exact h3 y hy z hz hyz
      · intro y z₁ z₂ h₁ h₂
        obtain ⟨hy, hz₁⟩ := pair_components_mem hT (ha f) h₁
        obtain ⟨_, hz₂⟩ := pair_components_mem hT (ha f) h₂
        exact h4 y hy z₁ hz₁ z₂ hz₂ h₁ h₂
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, fun y _ z _ h => h3 y z h,
        fun y _ z₁ _ z₂ _ h₁ h₂ => h4 y z₁ z₂ h₁ h₂⟩
      intro y hy
      obtain ⟨z, hz⟩ := h2 y hy
      exact ⟨z, (pair_components_mem hT (ha f) hz).2, hz⟩

theorem isFunc (x y f : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => ZFSet.IsFunc (a x) (a y) (a f)) := by
  apply UniformDef.congr
    (P := fun D a => IsFunctionOn (a f) (a x) ∧
      ∀ p ∈ a f, ∃ s ∈ a x, ∃ t ∈ a y, p = ZFSet.pair s t)
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨⟨_, h2, _, h4⟩, h5⟩
      constructor
      · intro p hp
        obtain ⟨s, hs, t, ht, rfl⟩ := h5 p hp
        exact ZFSet.mem_prod.2 ⟨s, hs, t, ht, rfl⟩
      · intro z hz
        obtain ⟨w, hw⟩ := h2 z hz
        exact ⟨w, hw, fun w' hw' => h4 z w' w hw' hw⟩
    · rintro ⟨hsub, hfun⟩
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro p hp
        obtain ⟨s, _, t, _, he⟩ := ZFSet.mem_prod.1 (hsub hp)
        exact ⟨s, t, he⟩
      · intro z hz
        obtain ⟨w, hw, _⟩ := hfun z hz
        exact ⟨w, hw⟩
      · intro s t h
        exact (ZFSet.pair_mem_prod.1 (hsub h)).1
      · intro s t₁ t₂ h₁ h₂
        have hs := (ZFSet.pair_mem_prod.1 (hsub h₁)).1
        obtain ⟨w, _, hw⟩ := hfun s hs
        exact (hw t₁ h₁).trans (hw t₂ h₂).symm
      · intro p hp
        exact ZFSet.mem_prod.1 (hsub hp)

end UniformDef

end ImOdLc
