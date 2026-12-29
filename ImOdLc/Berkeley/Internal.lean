module
public import ImOdLc.Berkeley.Model

/-!
# Notions interpreted inside a transitive model

Cardinality, cofinality, measurability, extendibility and Woodin's HOD Hypothesis as
computed inside a transitive class or set `W`. Functions and relations are read off
arbitrary sets of `W` through their Kuratowski pairs.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- The ordinal `α` belongs to `W`. -/
abbrev OIn (W : ZFClass.{u}) (α : Ordinal.{u}) : Prop := α.toZFSet ∈ W

/-- `g` relates `x` to `y`. -/
abbrev Rel (g x y : ZFSet.{u}) : Prop := ZFSet.pair x y ∈ g

/-- `g` relates the ordinals `α` and `β`. -/
abbrev ORel (g : ZFSet.{u}) (α β : Ordinal.{u}) : Prop := Rel g α.toZFSet β.toZFSet

/-- `R` is functional below `α`. -/
def Funl (R : Ordinal.{u} → Ordinal.{u} → Prop) (α β : Ordinal.{u}) : Prop :=
  ∀ γ < α, ∀ δ < β, ∀ δ' < β, R γ δ → R γ δ' → δ = δ'

/-- `R` maps `α` onto `β`. -/
def Surj (R : Ordinal.{u} → Ordinal.{u} → Prop) (α β : Ordinal.{u}) : Prop :=
  Funl R α β ∧ ∀ δ < β, ∃ γ < α, R γ δ

/-- `R` maps `α` cofinally into `β`. -/
def Cof (R : Ordinal.{u} → Ordinal.{u} → Prop) (α β : Ordinal.{u}) : Prop :=
  Funl R α β ∧ ∀ δ < β, ∃ γ < α, ∃ ε < β, R γ ε ∧ δ ≤ ε

/-- `W` has a surjection from `α` onto `β`. -/
def SurjIn (W : ZFClass.{u}) (α β : Ordinal.{u}) : Prop := ∃ g ∈ W, Surj (ORel g) α β

/-- `W` has a cofinal function from `α` into `β`. -/
def CofIn (W : ZFClass.{u}) (α β : Ordinal.{u}) : Prop := ∃ g ∈ W, Cof (ORel g) α β

/-- `κ` is an infinite cardinal of `W`. -/
def CardIn (W : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  OIn W κ ∧ Ordinal.omega0 ≤ κ ∧ ∀ α < κ, ¬ SurjIn W α κ

/-- `κ` is regular in `W`. -/
def RegIn (W : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  OIn W κ ∧ IsLimitOrd κ ∧ ∀ α < κ, ¬ CofIn W α κ

/-- `κ` is singular in `W`. -/
def SingIn (W : ZFClass.{u}) (κ : Ordinal.{u}) : Prop := ∃ α < κ, CofIn W α κ

/-- `μ = (λ⁺)^W`. -/
def SuccIn (W : ZFClass.{u}) (lam μ : Ordinal.{u}) : Prop :=
  lam < μ ∧ OIn W μ ∧ ¬ SurjIn W lam μ ∧ ∀ ν, lam < ν → ν < μ → SurjIn W lam ν

/-- `(κ⁺)^W`, or `0` if there is none. -/
def succIn (W : ZFClass.{u}) (lam : Ordinal.{u}) : Ordinal.{u} :=
  sInf {μ | lam < μ ∧ ¬ SurjIn W lam μ}

/-- `W` contains an injection from `μ` into `P(λ)`. -/
def InjPowIn (W : ZFClass.{u}) (μ lam : Ordinal.{u}) : Prop :=
  ∃ g ∈ W, (∀ x y y', Rel g x y → Rel g x y' → y = y') ∧
    (∀ α < μ, ∃ x ⊆ lam.toZFSet, Rel g α.toZFSet x) ∧
    ∀ α < μ, ∀ β < μ, ∀ x, Rel g α.toZFSet x → Rel g β.toZFSet x → α = β

/-- `U` is a `W`-ultrafilter on `κ`. -/
structure UltraOn (W : ZFClass.{u}) (κ : Ordinal.{u}) (U : ZFSet.{u}) : Prop where
  sub : ∀ A ∈ U, A ∈ W ∧ A ⊆ κ.toZFSet
  top : κ.toZFSet ∈ U
  inter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U
  up : ∀ A ∈ U, ∀ B ∈ W, A ⊆ B → B ⊆ κ.toZFSet → B ∈ U
  ultra : ∀ A ∈ W, A ⊆ κ.toZFSet → (A ∈ U ↔ κ.toZFSet \ A ∉ U)

/-- `U` is closed under intersections of sequences in `W` of length less than `θ`. -/
def CompleteIn (W : ZFClass.{u}) (θ : Ordinal.{u}) (U : ZFSet.{u}) : Prop :=
  ∀ α < θ, ∀ g ∈ W, (∀ x y y', Rel g x y → Rel g x y' → y = y') →
    (∀ γ < α, ∃ A ∈ U, Rel g γ.toZFSet A) →
    ∀ B ∈ W, (∀ x, (∀ γ < α, ∀ A, Rel g γ.toZFSet A → x ∈ A) → x ∈ B) → B ∈ U

/-- `κ` is measurable in `W`. -/
def MeasIn (W : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < κ ∧ ∃ U ∈ W, UltraOn W κ U ∧ CompleteIn W κ U ∧ ∀ α < κ, ({α.toZFSet} : ZFSet.{u}) ∉ U

/-! ## Extendibility inside `W` -/

/-- `V_α` as computed in `W`. -/
abbrev VW (W : ZFClass.{u}) (α : Ordinal.{u}) : ZFSet.{u} := VIn W α

/-- `j : V_α^W → V_β^W` is an elementary embedding belonging to `W`, with critical point
`κ`. -/
def EmbIn (W : ZFClass.{u}) (α β κ : Ordinal.{u}) (j : ElemEmbedding (VW W α) (VW W β)) : Prop :=
  ZFSet.range (fun x : VW W α => ZFSet.pair x.1 (j x).1) ∈ W ∧
  (∃ h : κ.toZFSet ∈ VW W α, (j ⟨_, h⟩).1 ≠ κ.toZFSet) ∧
  ∀ γ < κ, ∃ h : γ.toZFSet ∈ VW W α, (j ⟨_, h⟩).1 = γ.toZFSet

/-- `κ` is extendible in `W`. -/
def ExtIn (W : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  OIn W κ ∧ Ordinal.omega0 < κ ∧ ∀ α, OIn W α → κ < α →
    ∃ β, OIn W β ∧ ∃ j : ElemEmbedding (VW W α) (VW W β), EmbIn W α β κ j ∧
      ∃ (h : κ.toZFSet ∈ VW W α) (γ : Ordinal.{u}), (j ⟨_, h⟩).1 = γ.toZFSet ∧ α < γ

/-- `W` has unboundedly many extendible cardinals. -/
def ClassOfExtIn (W : ZFClass.{u}) : Prop := ∀ α, OIn W α → ∃ κ, α < κ ∧ ExtIn W κ

/-! ## The HOD Hypothesis inside `W` -/

/-- `α` has cofinality `ω` in `W`. -/
def CofOmegaIn (W : ZFClass.{u}) (α : Ordinal.{u}) : Prop :=
  IsLimitOrd α ∧ CofIn W Ordinal.omega0 α

/-- `S_ω^κ` as computed in `W`. -/
def SOmega (W : ZFClass.{u}) (κ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => CofOmegaIn W x.rank) κ.toZFSet

/-- `D` is club in `κ`. -/
def OClub (κ : Ordinal.{u}) (D : ZFSet.{u}) : Prop :=
  D ⊆ κ.toZFSet ∧ (∀ α < κ, ∃ β < κ, α < β ∧ β.toZFSet ∈ D) ∧
  ∀ α < κ, α ≠ 0 → (∀ β < α, ∃ γ < α, β < γ ∧ γ.toZFSet ∈ D) → α.toZFSet ∈ D

/-- `S` is stationary in `κ` according to `W`. -/
def OStatIn (W : ZFClass.{u}) (κ : Ordinal.{u}) (S : ZFSet.{u}) : Prop :=
  ∀ D ∈ W, OClub κ D → ∃ x ∈ S, x ∈ D

/-- `H` contains a partition of `S_ω^κ` into `δ` many sets stationary in `W`. -/
def PartitionIn (W H : ZFClass.{u}) (κ δ : Ordinal.{u}) : Prop :=
  ∃ g ∈ H, (∀ x y y', Rel g x y → Rel g x y' → y = y') ∧
    (∀ α < δ, ∃ S ⊆ SOmega W κ, Rel g α.toZFSet S ∧ OStatIn W κ S) ∧
    ∀ x ∈ SOmega W κ, ∃! α, α < δ ∧ ∃ S, Rel g α.toZFSet S ∧ x ∈ S

/-- `(2^δ)^H < κ`. -/
def PowLtIn (H : ZFClass.{u}) (δ κ : Ordinal.{u}) : Prop :=
  ∃ μ < κ, ∃ g ∈ H, ∀ x ∈ powerIn H δ.toZFSet, ∃ α < μ, Rel g α.toZFSet x ∧
    ∀ y, Rel g α.toZFSet y → y = x

/-- `κ` is `ω`-strongly measurable in `H`, computed in `W` (Woodin 2017, Definition 3.35).
The witness `δ` is an infinite cardinal: for `δ = 0` no partition exists at all. -/
def OmegaStrongIn (W H : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < κ ∧ RegIn W κ ∧ ∃ δ < κ, CardIn W δ ∧ PowLtIn H δ κ ∧ ¬ PartitionIn W H κ δ

/-- The HOD Hypothesis holds in `W` (Woodin 2017, Definition 3.42). -/
def HODHypIn (W : ZFClass.{u}) : Prop :=
  ∀ α, OIn W α → ∃ κ, α < κ ∧ RegIn W κ ∧ ¬ OmegaStrongIn W (HODIn W) κ

/-- The HOD Dichotomy at `κ` inside `W` (Woodin 2017, Theorem 3.39, clauses (1) and (2)(b)). -/
def DichotomyIn (W : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  (∀ μ, κ ≤ μ → RegIn W μ → OmegaStrongIn W (HODIn W) μ) ∨
  ((∀ μ, κ ≤ μ → RegIn W μ → ¬ OmegaStrongIn W (HODIn W) μ) ∧
    ∀ lam μ, κ < lam → CardIn W lam → SingIn W lam → SuccIn W lam μ →
      SingIn (HODIn W) lam ∧ SuccIn (HODIn W) lam μ)

/-- A transitive set model of ZFC with an extendible cardinal in which the HOD Hypothesis
fails. -/
def IsCountermodel (M : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ ModelsZFCClass (asClass M) ∧ (∃ κ, ExtIn (asClass M) κ) ∧ ¬ HODHypIn (asClass M)

/-- The semantic content of the HOD Conjecture: every transitive set model of ZFC with an
extendible cardinal satisfies the HOD Hypothesis. -/
def HODConjectureSem : Prop :=
  ∀ M : ZFSet.{u}, M.IsTransitive → ModelsZFCClass (asClass M) → (∃ κ, ExtIn (asClass M) κ) →
    HODHypIn (asClass M)

end

end ImOdLc.Berkeley
