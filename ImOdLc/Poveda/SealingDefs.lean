module
public import ImOdLc.Poveda.Main
public import ImOdLc.UB.Constructible

/-!
# Notions for Tower Sealing

Statements used in Section 3 of Poveda (2026) and the explicit hypotheses that carry
external or background results not formalized here.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset UB
open Classical

/-- There is a proper class of Woodin cardinals. -/
abbrev ClassOfWoodins : Prop := IsProperClassOfCardinals (IsWoodin : Cardinal.{u} → Prop)

/-- `j(Γ)` in the extension by the tower, independently of any condition. -/
def jFam (k : Kind) (δ : Ordinal.{u}) (Γ : Set (Set BaireReal)) : FName (tower k δ) :=
  FName.sat fun A => ex fun r : URep k δ RSet => conj (A.eq r.set) (r.holds fun a => a.down ∈ Γ)

/-- `j(Γ∞)` in the extension by the tower. -/
abbrev jGamma (k : Kind) (δ : Ordinal.{u}) : FName (tower k δ) := jFam k δ GammaInfinity.{u}

/-- Inclusion of families. -/
def FSub {P : Poset.{u}} (F G : FName P) : P.Val := all fun A => imp (F.mem A) (G.mem A)

/-- Equality of families. -/
def FEq {P : Poset.{u}} (F G : FName P) : P.Val := all fun A => iffV (F.mem A) (G.mem A)

/-- Tower Sealing at `δ` (Poveda, Theorem 3.4; Woodin 2019, Definition 4.12): either tower
forces `j(Γ∞) = Γ∞^J`. -/
def TowerSealing (δ : Cardinal.{u}) : Prop :=
  ∀ k : Kind, Valid (FEq (jGamma k δ.ord) (gamma (tower k δ.ord)))

/-- `M` satisfies a statement `Φ(j(a))` about the image of a ground object `a`: by Łoś's
theorem this is forced exactly when `Φ(a)` holds. -/
def MHolds (k : Kind) (δ : Ordinal.{u}) {β : Type v} (Φ : β → Prop) (a : β) : (tower k δ).Val :=
  holds k δ fun _ => Φ a

/-- Elementarity of the generic embedding `j`. -/
theorem elementarity {k : Kind} {δ : Ordinal.{u}} {β : Type v} {Φ : β → Prop} {a : β}
    {c : (tower k δ).C} (h : MHolds k δ Φ a c) : Φ a :=
  (not_both_parts (fun _ => Iff.rfl) h).choose_spec.2

/-- The ground statement "`Γ = L(ℝ, Γ) ∩ P(ℝ)`". -/
def ExhaustsAt (Γ : Set (Set BaireReal)) : Prop :=
  ∀ A : Set BaireReal, A ∈ Γ ↔
    encodeRealSet.{u} A ∈ (LWith (insert (ZFSet.range.{u} fun B : ULift.{u} Γ =>
      encodeRealSet B.down.1) allReals) : ZFClass.{u})

/-- **Hypothesis** (Steel, *The derived model theorem*, Corollary 4.6(2), as invoked in the
proof of Poveda's Theorem 3.4). Steel proves that for `G ⊆ Q_<δ` generic and `λ > δ` a limit
of Woodin cardinals, `Hom_<λ^{V[G]}` is an initial segment of `j(Hom_<λ)`. With a proper
class of Woodin cardinals `Γ∞` coincides with `Hom_<λ` for large `λ` (Steel, Section 2;
Larson 2012, Theorems 8.13–8.14). Following Poveda the consequence is assumed for both
towers. -/
def SteelReverseInclusion : Prop :=
  ∀ δ : Cardinal.{u}, IsSupercompact δ → ClassOfWoodins.{u} →
    ∀ k : Kind, Valid (FSub (gamma (tower k δ.ord)) (jFam k δ.ord GammaInfinity.{u}))

/-- A common extension of the extension by `Q_<δ` and an extension by `Col(ω, <δ)`. -/
structure Common (δ : Cardinal.{u}) where
  E : Further (tower .countable δ.ord)
  ρ : Proj E.R (levy δ.ord)

/-- **Hypothesis** (background implicit in the proof of Poveda's Theorem 3.7). The generic
ultrapower `M` by `Q_<δ` is absolute for constructibility from its reals: if `j(ℝ)` is the
set of all reals of `V[J]`, then whether `j(Γ) = L(j(ℝ), j(Γ)) ∩ P(j(ℝ))` holds in `M`
agrees with the same statement computed outside `M`. -/
def UltraAbsoluteness : Prop :=
  ∀ δ : Cardinal.{u}, IsSupercompact δ → ∀ (C : Common δ) (Γ : Set (Set BaireReal))
    (r : C.E.R.C),
    (URep.reals .countable δ.ord).eq (topReals _) (C.E.π.map r) →
    Exhausts ((URep.reals .countable δ.ord).up C.E.π) ((jFam .countable δ.ord Γ).up C.E.π) r →
    MHolds .countable δ.ord ExhaustsAt.{u} Γ (C.E.π.map r)

end

end ImOdLc.Poveda
