module
public import ImOdLc.Berkeley.Internal

/-!
# Measures, cover and approximation, weak extender models

Definitions 3.4 and 3.5 of the Berkeley paper and the notions used around them.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- `Y` is the image of `V_α` for some `α < δ`, i.e. `‖Y‖ < δ`. -/
def RankSmall (δ : Ordinal.{u}) (Y : ZFSet.{u}) : Prop :=
  ∃ α < δ, ∃ f : ZFSet.{u} → ZFSet.{u}, ∀ y ∈ Y, ∃ x ∈ (V α : ZFSet.{u}), f x = y

/-- `g` maps `A` onto `B`. -/
def MapsOnto (g A B : ZFSet.{u}) : Prop :=
  (∀ x y y', Rel g x y → Rel g x y' → y = y') ∧ ∀ y ∈ B, ∃ x ∈ A, Rel g x y

/-- `Y ∈ (P_δ(W))^W`: some stage of `W` below `δ` maps onto `Y` inside `W`. -/
def SmallIn (W : ZFClass.{u}) (δ : Ordinal.{u}) (Y : ZFSet.{u}) : Prop :=
  Y ∈ W ∧ ∃ α < δ, ∃ g ∈ W, MapsOnto g (lvl W α) Y

/-- Definition 3.4: the `δ`-cover property. -/
def Cover (W : ZFClass.{u}) (δ : Ordinal.{u}) : Prop :=
  ∀ σ : ZFSet.{u}, (∀ x ∈ σ, x ∈ W) → RankSmall δ σ → ∃ τ, SmallIn W δ τ ∧ σ ⊆ τ

/-- Definition 3.4: `A` is `δ`-approximated by `W`. -/
def Approximated (W : ZFClass.{u}) (δ : Ordinal.{u}) (A : ZFSet.{u}) : Prop :=
  (∀ x ∈ A, x ∈ W) ∧ ∀ σ, SmallIn W δ σ → A ∩ σ ∈ W

/-- Definition 3.4: the `δ`-approximation property. -/
def Approx (W : ZFClass.{u}) (δ : Ordinal.{u}) : Prop := ∀ A, Approximated W δ A → A ∈ W

/-- `U ∩ W`, for a measure on `P_δ(X)`. -/
def trace (W : ZFClass.{u}) {δ : Cardinal.{u}} {X : ZFSet.{u}} (U : Measure δ X) : ZFSet.{u} :=
  ZFSet.sep (fun B => B ∈ W ∧ ∀ᶠ i in U.U, U.pt i ∈ B) (ZFSet.powerset (ZFSet.powerset X))

/-- Definition 3.5: `W` is a weak extender model for the supercompactness of `δ`. -/
def WeakExt (W : ZFClass.{u}) (δ : Cardinal.{u}) : Prop :=
  IsInnerModel W ∧ ∀ α : Ordinal.{u}, ∃ U : Measure δ (lvl W α),
    (∀ᶠ i in U.U, SmallIn W δ.ord (U.pt i)) ∧ trace W U ∈ W ∧
    ∀ᶠ i in U.U, ∃ β, collapseSet (U.pt i) = lvl W β

/-! ## Ultrafilters on `P_{ω₁}(X)` inside a model -/

/-- The restriction to `W` of the club filter on `P_{ω₁}(X)`. -/
def clubIn (W : ZFClass.{u}) (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun A => A ∈ W ∧ InClubFilter X A) (ZFSet.powerset (Pw X))

/-- `U` is a normal fine ultrafilter in `W` on `P_{ω₁}(X)`. -/
structure NormalFineIn (W : ZFClass.{u}) (X U : ZFSet.{u}) : Prop where
  mem : U ∈ W
  sub : ∀ A ∈ U, A ∈ W ∧ A ⊆ Pw X
  inter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U
  ultra : ∀ A ∈ W, A ⊆ Pw X → (A ∈ U ↔ Pw X \ A ∉ U)
  fine : ∀ x ∈ X, ZFSet.sep (fun a => x ∈ a) (Pw X) ∈ U
  normal : ∀ g ∈ W, (∀ a x y, Rel g a x → Rel g a y → x = y) →
    ZFSet.sep (fun a => ∃ x ∈ a, Rel g a x) (Pw X) ∈ U →
    ∃ x ∈ X, ZFSet.sep (fun a => Rel g a x) (Pw X) ∈ U

/-- `ω₁` is supercompact in `W`: every `X ∈ W` carries in `W` a normal fine ultrafilter on
`P_{ω₁}(X)`. -/
def OmegaOneSCIn (W : ZFClass.{u}) : Prop := ∀ X ∈ W, ∃ U, NormalFineIn W X U

/-! ## Measures on ordinals -/

/-- `U` is a countably complete `W`-ultrafilter on `η`. -/
def NMeasure (W : ZFClass.{u}) (η : Ordinal.{u}) (U : ZFSet.{u}) : Prop :=
  UltraOn W η U ∧ ∀ A : Set ZFSet.{u}, A.Countable → (∀ B ∈ A, B ∈ U) → ∃ x ∈ η.toZFSet, ∀ B ∈ A, x ∈ B

/-- `β^N(η)`, the measures on `η` belonging to `N`. -/
def beta (η : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun U => U ∈ (N : ZFClass.{u}) ∧ NMeasure N η U) (ZFSet.powerset (powerIn N η.toZFSet))

/-- Two families agree on `σ`. -/
def AgreeOn (σ : ZFSet.{u}) (P Q : ZFSet.{u} → Prop) : Prop := ∀ S ∈ σ, P S ↔ Q S

/-- The least element of the intersection of the members of `U` in `σ`. -/
def least (η : Ordinal.{u}) (U σ : ZFSet.{u}) : Ordinal.{u} :=
  sInf {α | α < η ∧ ∀ S ∈ σ, S ∈ U → α.toZFSet ∈ S}

/-- The order of Proposition 3.2. -/
def MeasLt (η : Ordinal.{u}) (U₀ U₁ : ZFSet.{u}) : Prop :=
  Club (C η) fun σ => least η U₀ σ < least η U₁ σ

/-! ## The `ω`-club filter -/

/-- `κ` is measurable in `W` via the `ω`-club filter. -/
def OmegaClubMeasIn (W : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  ∃ U ∈ W, UltraOn W κ U ∧ CompleteIn W κ U ∧
    ∀ A ∈ W, A ⊆ κ.toZFSet → (A ∈ U ↔ ∃ D ∈ W, OClub κ D ∧ ∀ α < κ, α.toZFSet ∈ D →
      Ordinal.cof α = ℵ₀ → α.toZFSet ∈ A)

/-! ## Embeddings -/

/-- An elementary embedding `i : V → P` with critical point `c`. -/
structure ClassEmb where
  i : ZFSet.{u} → ZFSet.{u}
  P : ZFClass.{u}
  c : Ordinal.{u}
  trans : ClassTransitive P
  maps : ∀ x, i x ∈ P
  elem : ∀ (φ : PForm) (e : ℕ → ZFSet.{u}),
    φ.Sat (fun _ => True) (fun _ => False) e ↔ φ.Sat (· ∈ P) (fun _ => False) (i ∘ e)
  fix : ∀ α < c, i α.toZFSet = α.toZFSet
  move : ∃ γ, c < γ ∧ i c.toZFSet = γ.toZFSet

/-- `P` is closed under sequences of length less than `κ`. -/
def ClosedUnder (P : ZFClass.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ α < κ.ord, ∀ f : Ordinal.{u} → ZFSet.{u}, (∀ β < α, f β ∈ P) → ordinalFunctionGraph α f ∈ P

/-- The graph of `i ↾ A`. -/
def graphOn (i : ZFSet.{u} → ZFSet.{u}) (A : ZFSet.{u}) : ZFSet.{u} := setFunctionGraph A i

/-- `N` as computed in the target of `i`. -/
def ClassEmb.NP (E : ClassEmb.{u}) : ZFClass.{u} := {x | ∃ α, x ∈ E.i (lvl N α)}

/-- The image of an ordinal. -/
def ClassEmb.o (E : ClassEmb.{u}) (α : Ordinal.{u}) : Ordinal.{u} := (E.i α.toZFSet).rank

end

end ImOdLc.Berkeley
