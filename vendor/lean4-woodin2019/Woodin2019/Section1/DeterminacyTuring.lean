module

public import Woodin2019.Section1.LargeCardinals
public import SetModel.Determinacy.ConeMeasure
public import SetModel.Suslin.SuslinTrees

/-!
# Turing Determinacy (Section 1.7)

* `TRed x y`: the real `x` is Turing reducible to the real `y`.
* `tdeg x`, `TDegs V`, `TLe d e`: the Turing degree of a real, the set `𝒟` of the Turing degrees, and
  the order of the degrees.
* `TuringDet V` (Definition 1.67): Turing Determinacy.
* `coneMeas V`: the family of the sets `A ⊆ P_{ω₁}(ω^ω)` that contain `{x ∈ ω^ω | x ≤_T d}` for all `d`
  in a cone of Turing degrees. It has a definition without parameters.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-! ### Turing reducibility -/

/-- The set `F` of functions from `ω` to `ω` contains `y`, the identity, the constant function with
value `0`, the successor function and the two inverses of the pairing function `pr`, and it is closed
under composition, pairing, primitive recursion with a parameter, and minimization of functions that
have a zero for every value of the parameter. -/
def IsRecClosed (y F : V) : Prop :=
  (y ∈ F ∧ lam omega (fun k => k) ∈ F ∧ lam omega (fun _ => ∅) ∈ F ∧ lam omega succ ∈ F ∧
    lam omega prl ∈ F ∧ lam omega prr ∈ F) ∧
  (∀ f, f ∈ F → ∀ g, g ∈ F → lam omega (fun k => app f (app g k)) ∈ F) ∧
  (∀ f, f ∈ F → ∀ g, g ∈ F → lam omega (fun k => pr (app f k) (app g k)) ∈ F) ∧
  (∀ f, f ∈ F → ∀ g, g ∈ F → lam omega (fun k =>
    natRec (app f (prl k)) (fun i r => app g (pr (prl k) (pr i r))) (prr k)) ∈ F) ∧
  ∀ f, f ∈ F → (∀ m, m ∈ (omega : V) → ∃ i, i ∈ (omega : V) ∧ app f (pr m i) = ∅) →
    lam omega (fun m => lst fun i => i ∈ (omega : V) ∧ app f (pr m i) = ∅) ∈ F

/-- The real `x` is **Turing reducible** to the real `y`, written `x ≤_T y`: it belongs to every set of
functions from `ω` to `ω` that contains `y` and the basic computable functions and is closed under
composition, pairing, primitive recursion and minimization of total functions with a zero. By
Kleene's normal form theorem these are the total functions that are computable with the oracle `y`. -/
def TRed (x y : V) : Prop :=
  x ∈ Rl V ∧ y ∈ Rl V ∧ ∀ F, F ⊆ Rl V → IsRecClosed y F → x ∈ F

/-- The Turing degree of the real `x`: the set of the reals `y` with `x ≤_T y` and `y ≤_T x`. -/
noncomputable def tdeg (x : V) : V := sep (Rl V) fun y => TRed x y ∧ TRed y x

variable (V) in
/-- The set `𝒟` of the Turing degrees. -/
noncomputable def TDegs : V := repl (Rl V) tdeg

/-- The order of the Turing degrees: `d ≤_T e` if some real in `d` is Turing reducible to some real in
`e`. -/
def TLe (d e : V) : Prop := ∃ x, x ∈ d ∧ ∃ y, y ∈ e ∧ TRed x y

variable (V) in
/-- **Definition 1.67** (`def:1.67`). **Turing Determinacy**: for every set `X ⊆ 𝒟` there is `d₀ ∈ 𝒟`
such that the cone `{d ∈ 𝒟 | d₀ ≤_T d}` is a subset of `X` or a subset of `𝒟 \ X`. -/
def TuringDet : Prop := ∀ X, X ⊆ TDegs V → ∃ d₀, d₀ ∈ TDegs V ∧
  (sep (TDegs V) (fun d => TLe d₀ d) ⊆ X ∨ sep (TDegs V) (fun d => TLe d₀ d) ⊆ TDegs V \ X)

/-- The set of the reals that are Turing reducible to `d`. -/
noncomputable def tlow (d : V) : V := sep (Rl V) fun x => TRed x d

variable (V) in
/-- The set of all `A ⊆ P_{ω₁}(ω^ω)` such that `{x ∈ ω^ω | x ≤_T d} ∈ A` for all `d` in a cone of Turing
degrees. -/
noncomputable def coneMeas : V :=
  sep (power (Pk (cardSucc omega) (Rl V))) fun A => Cn TRed fun d => tlow d ∈ A

end Defs

end Woodin2019
