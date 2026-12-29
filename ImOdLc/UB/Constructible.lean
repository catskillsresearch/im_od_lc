module
public import ImOdLc.UB.Trees

/-!
# `L(ℝ, Γ)` inside a forcing extension

A constructible hierarchy computed in the Boolean-valued extension `V[W]` from a collection
`R` of reals and a family `Γ` of sets of reals. The base is indexed canonically by all names
for reals and for sets of reals in `V[W]`, so the hierarchy depends only on the values of
`R` and `Γ`. Computing it in an ambient extension `V[W]` from the reals and the family of a
subextension builds in the absoluteness of constructibility between transitive models.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.UB

noncomputable section

open Forcing Forcing.Poset Forcing.Name
open Classical

variable {W : Poset.{u}}

/-- The name whose `i`-th element is present with value `v i`. -/
def gated {I : Type u} (el : I → Name W) (v : I → W.Val) : Name W :=
  .mk (Σ i : I, {r : W.C // v i r}) (fun t => el t.1) fun t => some t.2.1

/-- An unconditional name. -/
def plain {I : Type u} (el : I → Name W) : Name W := .mk I el fun _ => none

/-- The Kuratowski pair of two names. -/
def kpair (a b : Name W) : Name W :=
  plain fun i : ULift.{u} Bool => if i.down then plain fun _ : PUnit.{u + 1} => a
    else plain fun j : ULift.{u} Bool => if j.down then a else b

/-- A real as a name for the graph of a function on `ω`. -/
def realName (x : RName W) : Name W :=
  gated (fun t : ULift.{u} (ℕ × ℕ) => check (ZFSet.pair (encodeNat t.down.1) (encodeNat t.down.2)))
    fun t => x.val t.down.1 t.down.2

/-- A set of reals, restricted to `R`, as a name. -/
def setName (R : SName W) (A : SName W) : Name W := gated realName fun x => conj (R.mem x) (A.mem x)

/-- First-order formulas with de Bruijn indices. -/
inductive Fml
  | fls
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | imp (φ ψ : Fml)
  | all (φ : Fml)

/-- A stage of a hierarchy in `V[W]`. -/
structure Stage (W : Poset.{u}) where
  I : Type u
  el : I → Name W
  on : I → W.Val

def cons' {I : Type u} (x : I) (e : ℕ → I) : ℕ → I
  | 0 => x
  | n + 1 => e n

/-- Satisfaction in a stage. -/
def Stage.sat (S : Stage W) : Fml → (ℕ → S.I) → W.Val
  | .fls, _ => ofProp False
  | .eq i j, e => eqVal (S.el (e i)) (S.el (e j))
  | .mem i j, e => memVal (S.el (e i)) (S.el (e j))
  | .imp φ ψ, e => imp (S.sat φ e) (S.sat ψ e)
  | .all φ, e => all fun i => imp (S.on i) (S.sat φ (cons' i e))

/-- Descriptions of definable subsets: a formula and finitely many parameters. -/
abbrev Stage.Desc (S : Stage W) := Σ n : ULift.{u} ℕ, ULift.{u} Fml × (Fin (n.down + 1) → S.I)

def Stage.env (S : Stage W) (d : S.Desc) (i : S.I) : ℕ → S.I :=
  cons' i fun k => d.2.2 ⟨k % (d.1.down + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- The next stage: the old elements and all definable subsets. -/
def Stage.next (S : Stage W) : Stage W where
  I := S.I ⊕ S.Desc
  el := Sum.elim S.el fun d => gated S.el fun i => conj (S.on i) (S.sat d.2.1.down (S.env d i))
  on := Sum.elim S.on fun d => all fun k => S.on (d.2.2 k)

/-- The ground part of the transitive closure of a set of reals. -/
def groundBase : ZFSet.{u} :=
  transClosure (insert (ZFSet.range.{u} fun t : ULift.{u} (ℕ × ℕ) =>
    ZFSet.pair (encodeNat t.down.1) (encodeNat t.down.2)) (∅ : ZFSet.{u}))

/-- The base `tc({R, Γ})`. -/
def baseStage (R : SName W) (Γ : FName W) : Stage W where
  I := Shrink.{u} ↥(groundBase : ZFSet.{u}) ⊕ RName W ⊕ SName W ⊕ ULift.{u} Bool
  el
    | .inl a => check ((equivShrink _).symm a).1
    | .inr (.inl x) => realName x
    | .inr (.inr (.inl A)) => setName R A
    | .inr (.inr (.inr b)) => if b.down then gated realName R.mem else gated (setName R) Γ.mem
  on
    | .inl _ => ofProp True
    | .inr (.inl x) => R.mem x
    | .inr (.inr (.inl A)) => Γ.mem A
    | .inr (.inr (.inr _)) => ofProp True

/-- `L_α(R, Γ)` in `V[W]`. -/
def lstage (R : SName W) (Γ : FName W) (α : Ordinal.{u}) : Stage W :=
  Ordinal.limitRecOn (motive := fun _ => Stage W) α (baseStage R Γ) (fun _ S => S.next)
    fun β _ ih =>
      { I := Σ γ : Shrink.{u} (Set.Iio β), (ih ((equivShrink _).symm γ).1 ((equivShrink _).symm γ).2).I
        el := fun t => (ih ((equivShrink _).symm t.1).1 ((equivShrink _).symm t.1).2).el t.2
        on := fun t => (ih ((equivShrink _).symm t.1).1 ((equivShrink _).symm t.1).2).on t.2 }

/-- `A ∈ L(R, Γ)`. -/
def inL (R : SName W) (Γ : FName W) (A : SName W) : W.Val :=
  ex fun α : Ordinal.{u} => ex fun i : (lstage R Γ α).I =>
    conj ((lstage R Γ α).on i) (eqVal (setName R A) ((lstage R Γ α).el i))

/-- `A ⊆ R`. -/
def Sub (A R : SName W) : W.Val := all fun x => imp (A.mem x) (R.mem x)

/-- `Γ = L(R, Γ) ∩ P(R)`. -/
def Exhausts (R : SName W) (Γ : FName W) : W.Val :=
  all fun A => imp (Sub A R) (iffV (Γ.mem A) (inL R Γ A))

theorem reg_exhausts (R : SName W) (Γ : FName W) : Reg (Exhausts R Γ) :=
  Reg.all' fun A => Reg.imp' (Reg.all' fun x => Reg.imp' (A.reg x) (R.reg x))
    (reg_iffV (Γ.reg A) (reg_reg _))

/-- All reals of `V[W]`. -/
def topReals (W : Poset.{u}) : SName W := ⟨fun _ => ofProp True, fun _ => Reg.ofProp' _, fun _ _ _ _ _ => trivial⟩

/-- The reals of the subextension `V[P]`, seen in `V[W]`. -/
def realsOf {P : Poset.{u}} (π : Proj W P) : SName W := (topReals P).up π

/-- `Γ^P = L(R^P, Γ^P) ∩ P(R^P)` for the subextension `V[P]`, computed in `V[W]`. -/
def ExhaustsOf {P : Poset.{u}} (π : Proj W P) : W.Val := Exhausts (realsOf π) ((gamma P).up π)

end

end ImOdLc.UB
