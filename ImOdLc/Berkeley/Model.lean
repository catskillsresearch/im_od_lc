module
public import ImOdLc.Berkeley.Canonical
public import ImOdLc.InnerModels

/-!
# The canonical model `N`

Definition 2.2 of the Berkeley paper, in its explicit form `N = ⋃_η L(C_η)[F_η]`, together
with a first-order language for structures `(M, ∈, P)` carrying one unary predicate.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- Formulas of set theory with one extra unary predicate. -/
inductive PForm
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | pred (i : ℕ)
  | neg (φ : PForm)
  | and (φ ψ : PForm)
  | ex (φ : PForm)

/-- Extend an environment. -/
def push {α : Type*} (x : α) (e : ℕ → α) : ℕ → α
  | 0 => x
  | n + 1 => e n

/-- Satisfaction in `(D, ∈, P)`. -/
def PForm.Sat (D P : ZFSet.{u} → Prop) : PForm → (ℕ → ZFSet.{u}) → Prop
  | .mem i j, e => e i ∈ e j
  | .eq i j, e => e i = e j
  | .pred i, e => P (e i)
  | .neg φ, e => ¬ φ.Sat D P e
  | .and φ ψ, e => φ.Sat D P e ∧ ψ.Sat D P e
  | .ex φ, e => ∃ x, D x ∧ φ.Sat D P (push x e)

/-- The subset of `M` defined by `φ` with parameters `e`. -/
def pdef (M : ZFSet.{u}) (P : ZFSet.{u} → Prop) (φ : PForm) (e : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => φ.Sat (· ∈ M) P (push x e)) M

/-- Definable subsets of `(M, ∈, P)`. -/
def DefP (P : ZFSet.{u} → Prop) (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => y ∈ M ∨ ∃ (φ : PForm) (e : ℕ → ZFSet.{u}), (∀ n, e n ∈ M) ∧ y = pdef M P φ e)
    (ZFSet.powerset M ∪ M)

/-- `A ∈ F`, the club filter on `P_{ω₁}(X)`. -/
def InClubFilter (X A : ZFSet.{u}) : Prop := A ⊆ Pw X ∧ Club X (· ∈ A)

/-- `F_η`, the club filter on `P_{ω₁}(C_η)`. -/
def F (η : Ordinal.{u}) (A : ZFSet.{u}) : Prop := InClubFilter (C η) A

/-- Stages of `L(S)[P]`. -/
def stageP (S : ZFSet.{u}) (P : ZFSet.{u} → Prop) (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α (transClosure ({S} : ZFSet.{u}))
    (fun _ x => DefP P x)
    (fun β _ ih => ZFSet.iUnion (fun γ : Set.Iio β => ih γ.1 γ.2))

/-- `L(C_η)[F_η]`. -/
def NPart (η : Ordinal.{u}) : ZFClass.{u} := {x | ∃ α, x ∈ stageP (C η) (F η) α}

/-- Definition 2.2: the model `N = ⋃_η L(C_η)[F_η]`. -/
def N : ZFClass.{u} := {x | ∃ η, x ∈ NPart η}

/-- The predicate `F⃗ = {(η, A) : A ∈ F_η}`. -/
def Fvec (x : ZFSet.{u}) : Prop := ∃ (η : Ordinal.{u}) (A : ZFSet.{u}), x = ZFSet.pair η.toZFSet A ∧ F η A

/-- Satisfaction in the structure `(N, F⃗ ∩ N)`. -/
def NSat (φ : PForm) (e : ℕ → ZFSet.{u}) : Prop := φ.Sat (· ∈ (N : ZFClass.{u})) Fvec e

/-- `P_α = P ∩ V_α` (Definition 2.17). -/
def lvl (P : ZFClass.{u}) (α : Ordinal.{u}) : ZFSet.{u} := ZFSet.sep (· ∈ P) (V α)

theorem mem_lvl {P : ZFClass.{u}} {α : Ordinal.{u}} {x : ZFSet.{u}} : x ∈ lvl P α ↔ x ∈ V α ∧ x ∈ P :=
  ZFSet.mem_sep

end

end ImOdLc.Berkeley
