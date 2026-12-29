module
public import ImOdLc.Berkeley.PovedaForcing
public import ImOdLc.Berkeley.Invariance

/-!
# Statements of the main results on the path to Theorem 3.11
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- A proper class of extendible cardinals. -/
abbrev ClassOfExt : Prop := IsProperClassOfCardinals (IsExtendible : Cardinal.{u} → Prop)

/-- Theorem 2.15. -/
def Stmt215 (κ : Cardinal.{u}) : Prop := ∀ ξ, ∃ f, Represents κ f ξ ∧ HeredQCanon κ f

/-- Theorem 2.3(1). -/
def Stmt23_1 (κ : Cardinal.{u}) : Prop := ∀ α, ∃ ξ, JOrd κ α ξ

/-- Theorem 2.3(2). -/
def Stmt23_2 (κ : Cardinal.{u}) : Prop := ∀ S, Canon S ↔ QCanon κ S

/-- Theorem 2.29. -/
def Stmt229 (κ : Cardinal.{u}) : Prop := ∀ η, Valid (sameFam (mC κ η) (bC η))

/-- Theorem 2.3(4), read on the canonical sets, which together with the club filters
generate `N`. -/
def Stmt23_4 (κ : Cardinal.{u}) : Prop :=
  ∃ K : Poveda.Common κ, ∀ η, Valid (all fun S => iffV (inUp K.E.π (bC η) S) (inUp K.ρ (bC η) S))

/-- The value `v` is decided by the maximal condition. -/
def Fixed {P : Poset.{u}} (v : P.Val) : Prop := Valid v ∨ Valid (neg v)

/-- The set of ordinals coded by `x`. -/
def ofZF (x : ZFSet.{u}) : OSet.{u} := {α | α.toZFSet ∈ x}

/-- `x` is a set of ordinals. -/
def IsOrdSet (x : ZFSet.{u}) : Prop := ∀ y ∈ x, y.IsOrdinal

/-- The value of "`j[X] ∈ j(A)`". -/
def jImgIn (κ : Cardinal.{u}) (X A : ZFSet.{u}) : (Q κ).Val :=
  reg fun c => X ⊆ supp (Cond.get c) ∧ TForces c fun z => z ∩ X ∈ A

/-- Lemma 2.6, for the two kinds of sets to which it is applied: sets of ordinals in `N`,
and subsets of `P_{ω₁}(C_η)` in `N`, where the ground point tested is `j[C_η]`. -/
def Stmt26 (κ : Cardinal.{u}) : Prop :=
  (∀ x ∈ (N : ZFClass.{u}), IsOrdSet x → ∀ ξ, Fixed (jMem κ (ofZF x) ξ)) ∧
  ∀ η, C η ∈ (V κ.ord : ZFSet.{u}) → ∀ A ∈ (N : ZFClass.{u}), A ⊆ Pw (C η) →
    Fixed (jImgIn κ (C η) A)

/-- The fact recalled in the proof of Theorem 2.8: for `X ∈ V_κ`, the maximal condition of
`Q_<κ` forces `j[X] ∈ j(A)` iff `A` contains a club, and forces the negation iff `A` is
disjoint from a club. -/
def ClubTower (κ : Cardinal.{u}) : Prop :=
  ∀ X ∈ (V κ.ord : ZFSet.{u}), ∀ A ⊆ Pw X,
    (Valid (jImgIn κ X A) ↔ Club X (· ∈ A)) ∧ (Valid (neg (jImgIn κ X A)) ↔ Club X (· ∉ A))

/-- Theorem 2.7. -/
def Stmt27 : Prop := ∀ η : Ordinal.{u}, C η = powerIn N η.toZFSet

/-- Proposition 2.4. -/
def Stmt24 : Prop :=
  (∀ X ∈ (N : ZFClass.{u}), ∃ η, ∃ g ∈ (N : ZFClass.{u}), MapsOnto g (C η) X) ∧
  ∀ f : ℕ → ZFSet.{u}, (∀ n, f n ∈ (N : ZFClass.{u})) →
    ZFSet.range (fun n : ULift.{u} ℕ => ZFSet.pair (encodeNat n.down) (f n.down)) ∈ (N : ZFClass.{u})

/-- Theorem 2.8. -/
def Stmt28 : Prop := ∀ X ∈ (N : ZFClass.{u}), NormalFineIn N X (clubIn N X)

/-- The Martin–Woodin fact used in Proposition 3.1. -/
def MartinWoodin (η : Ordinal.{u}) : Prop :=
  Club (C η ∪ beta η) fun σ => ∀ α < η, ∃ U ∈ σ, U ∈ beta η ∧
    AgreeOn σ (fun S => S ∈ C η ∧ S ∈ U) (fun S => S ∈ C η ∧ α.toZFSet ∈ S)

/-- Proposition 3.2: the displayed order is a strict well-ordering of `β^N(η)`. -/
def Stmt32 (η : Ordinal.{u}) : Prop :=
  IsWellOrder (beta η) fun a b => MeasLt η a.1 b.1

/-- Theorem 3.3. -/
def Stmt33 (κ : Cardinal.{u}) : Prop :=
  ∀ E : ClassEmb.{u}, κ.ord < E.c → ClosedUnder E.P κ → ∀ η,
    graphOn E.i (C η) ∈ (N : ZFClass.{u}) ∧
    ((∀ x ∈ (V (E.o η + Ordinal.omega0) : ZFSet.{u}), x ∈ E.P) → graphOn E.i (C η) ∈ E.NP)

/-- The two steps of the proof of Theorem 2.13 that use stationary reflection. -/
structure LinkCore (κ δ : Cardinal.{u}) : Prop where
  /-- The Claim in the proof of Theorem 2.13(1). -/
  claim : ∀ f : GFn.GLt κ, ∃ g : GFn.GLt κ, QCanonFn δ g.1 ∧ GFn.le g.1 f.1 ∧ ¬ GFn.lt g.1 f.1
  /-- The reduction in the proof of Theorem 2.13(2). -/
  sets : ∀ S, Bdd S → (QCanon δ S ↔ ∀ f : GFn.{u}, f.Below κ → QCanonFn δ f → DecidesUnder S f)

/-- An inner model of ZF. -/
def ZFInner (W : ZFClass.{u}) : Prop := IsInnerModel W ∧ ModelsZFClass W

/-- `H(δ⁺)`. -/
def Hsucc (δ : Cardinal.{u}) (x : ZFSet.{u}) : Prop := (transClosure x).card ≤ δ

/-- The core of the proof of Theorem 3.9: an embedding between inaccessible stages with
critical point above `δ` restricts to an embedding of `W` lying in `W`. -/
def Restricts (W : ZFClass.{u}) (δ : Cardinal.{u}) : Prop :=
  ∀ lam lam' c : Cardinal.{u}, IsStronglyInaccessible lam → IsStronglyInaccessible lam' → δ < c →
    ∀ i : ElemEmbedding (V lam.ord) (V lam'.ord), HasCriticalPoint i c →
      ∃ j : ElemEmbedding (VW W lam.ord) (VW W lam'.ord), EmbIn W lam.ord lam'.ord c.ord j ∧
        ∀ x, ∃ h : x.1 ∈ (V lam.ord : ZFSet.{u}), (j x).1 = (i ⟨x.1, h⟩).1

/-- `λ` is a singular limit of extendible cardinals. -/
def SingLimExt (lam : Cardinal.{u}) : Prop :=
  ℵ₀ < lam ∧ lam.ord.cof < lam ∧ ∀ α < lam, ∃ δ, α < δ ∧ δ < lam ∧ IsExtendible δ

/-- Theorem 3.8 at `δ`, in class form. -/
def Uniqueness (δ : Cardinal.{u}) : Prop :=
  ∀ W₀ W₁ : ZFClass.{u}, ZFInner W₀ → ZFInner W₁ → Cover W₀ δ.ord → Approx W₀ δ.ord →
    Cover W₁ δ.ord → Approx W₁ δ.ord → (∀ x, Hsucc δ x → (x ∈ W₀ ↔ x ∈ W₁)) → W₀ = W₁

end

end ImOdLc.Berkeley
