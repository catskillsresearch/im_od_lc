module
public import ImOdLc.Berkeley.Geology

/-!
# Canonical sets inside forcing extensions and generic ultrapowers

A Boolean-valued reading of Definition 2.1 in `V[P]`, and the reading of `C_η^M` for the
generic ultrapower `M` by `Q_<δ`. In `V[P]` supports are taken to be ordinals, which loses
nothing in a model of choice.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- A name for a set of ordinals. -/
abbrev OName (P : Poset.{u}) := Ordinal.{u} → P.Val

/-- The check name of a set of ordinals. -/
def chk {P : Poset.{u}} (S : OSet.{u}) : OName P := fun α => ofProp (α ∈ S)

/-- Equality of names for sets of ordinals. -/
def oeq {P : Poset.{u}} (S T : OName P) : P.Val := all fun α => iffV (S α) (T α)

/-- A name for a countable set of ordinals, given by an enumeration with gaps. -/
abbrev CName (P : Poset.{u}) := Seq P (Option Ordinal.{u})

/-- `α` belongs to the enumerated set. -/
def cin {P : Poset.{u}} (s : CName P) (α : Ordinal.{u}) : P.Val := ex fun n => s.val n (some α)

/-- The enumerated set is included in `θ`. -/
def csub {P : Poset.{u}} (s : CName P) (θ : Ordinal.{u}) : P.Val :=
  all fun n => ex fun o : {o : Option Ordinal.{u} // ∀ α ∈ o, α < θ} => s.val n o.1

/-- Two enumerations agree below `θ`. -/
def csame {P : Poset.{u}} (θ : Ordinal.{u}) (s t : CName P) : P.Val :=
  all fun α : Set.Iio θ => iffV (cin s α.1) (cin t α.1)

/-- A name for a club generator assigning at most one ordinal to each finite list. -/
structure GenName (P : Poset.{u}) where
  out : List Ordinal.{u} → Ordinal.{u} → P.Val
  reg : ∀ l β, Reg (out l β)
  fnl : ∀ l β γ p, out l β p → out l γ p → β = γ

/-- `s` is closed below `θ` under `G`. -/
def cclosed {P : Poset.{u}} (θ : Ordinal.{u}) (G : GenName P) (s : CName P) : P.Val :=
  all fun l : List Ordinal.{u} => imp (all fun α : {α // α ∈ l} => cin s α.1)
    (all fun β : Set.Iio θ => imp (G.out l β.1) (cin s β.1))

/-- In `V[P]`, `R` holds on a club in `P_{ω₁}(θ)`. -/
def bclub {P : Poset.{u}} (θ : Ordinal.{u}) (R : CName P → P.Val) : P.Val :=
  ex fun G : GenName P => all fun s => imp (conj (csub s θ) (cclosed θ G s)) (R s)

/-- A name for a function `P_{ω₁}(θ) → Ord`. -/
structure FNm (P : Poset.{u}) where
  θ : Ordinal.{u}
  val : CName P → Ordinal.{u} → P.Val
  reg : ∀ s α, Reg (val s α)
  fnl : ∀ s α β p, val s α p → val s β p → α = β
  tot : ∀ s, Valid (ex (val s))
  congr : ∀ s t α, Valid (imp (csame θ s t) (imp (val s α) (val t α)))

/-- Comparison of two functions on a club in `V[P]`. -/
def bcmp {P : Poset.{u}} (R : Ordinal.{u} → Ordinal.{u} → Prop) (f g : FNm P) : P.Val :=
  bclub (max f.θ g.θ) fun s => ex fun α => ex fun β => conj (ofProp (R α β)) (conj (f.val s α) (g.val s β))

/-- `f ∈ G_<κ` in `V[P]`. -/
abbrev BLt (P : Poset.{u}) (κ : Ordinal.{u}) := {f : FNm P // f.θ < κ}

/-- One step in computing Galvin–Hajnal ranks in `V[P]`. -/
def brankStep {P : Poset.{u}} (κ ξ : Ordinal.{u}) (ih : ∀ η < ξ, BLt P κ → P.Val) (f : BLt P κ) : P.Val :=
  conj (all fun η : Set.Iio ξ => ex fun g : BLt P κ => conj (bcmp (· < ·) g.1 f.1) (ih η.1 η.2 g))
    (all fun g : BLt P κ => imp (bcmp (· < ·) g.1 f.1) (ex fun η : Set.Iio ξ => ih η.1 η.2 g))

/-- `‖f‖_κ = ξ` in `V[P]`. -/
def brank {P : Poset.{u}} (κ ξ : Ordinal.{u}) : BLt P κ → P.Val :=
  (wellFounded_lt (α := Ordinal.{u})).fix (C := fun _ => BLt P κ → P.Val) (fun ξ ih => brankStep κ ξ ih) ξ

/-- `f` is `κ`-canonical in `V[P]`. -/
def bkcanonFn {P : Poset.{u}} {κ : Ordinal.{u}} (f : BLt P κ) : P.Val :=
  ex fun ξ => conj (brank κ ξ f) (all fun g => imp (brank κ ξ g) (bcmp (· ≤ ·) f.1 g.1))

/-- `S` is `κ`-canonical in `V[P]`. -/
def bkcanon {P : Poset.{u}} (κ : Ordinal.{u}) (S : OName P) : P.Val :=
  all fun f : BLt P κ => imp (bkcanonFn f)
    (disj (bclub f.1.θ fun s => ex fun α => conj (f.1.val s α) (S α))
      (bclub f.1.θ fun s => ex fun α => conj (f.1.val s α) (neg (S α))))

/-- `S ∈ C_η^{V[P]}`. The supercompact cardinals of `V[P]` are taken to be those of `V` above
the size of `P`; by Lévy–Solovay and Corollary 2.14 these determine canonicity. -/
def bC {P : Poset.{u}} (η : Ordinal.{u}) (S : OName P) : P.Val :=
  conj (ofProp (∀ α, Reg (S α))) (conj (all fun α => imp (S α) (ofProp (α < η)))
    (ex fun κ : {κ : Cardinal.{u} // IsSupercompact κ ∧ #P.C < κ} => bkcanon κ.1.ord S))

/-- The check name of a ground function supported on an ordinal. -/
def chkFn (P : Poset.{u}) (θ : Ordinal.{u}) (f : ZFSet.{u} → Ordinal.{u}) (s : CName P) (α : Ordinal.{u}) : P.Val :=
  ex fun a : {a : ZFSet.{u} // Ctbl θ.toZFSet a} =>
    conj (ofProp (f a.1 = α)) (all fun β : Set.Iio θ => iffV (cin s β.1) (ofProp (β.1.toZFSet ∈ a.1)))

/-! ## The generic ultrapower -/

/-- A representative of a set of ordinals in the ultrapower. -/
structure SRep (δ : Cardinal.{u}) where
  X : ZFSet.{u}
  val : ZFSet.{u} → OSet.{u}

def SRep.ap {δ : Cardinal.{u}} (r : SRep δ) (z : ZFSet.{u}) : OSet.{u} := r.val (z ∩ r.X)

/-- The collapsed extension of a representative, as a name in `V[G]`. -/
def SRep.ext {δ : Cardinal.{u}} (r : SRep δ) : OName (Q δ) := fun ξ =>
  ex fun g => conj (HasVal δ g ξ) (reg fun c => r.X ⊆ supp (Cond.get c) ∧ TForces c fun z => g.tap δ z ∈ r.ap z)

/-- `S ∈ C_η^M`. -/
def mC (δ : Cardinal.{u}) (η : Ordinal.{u}) (S : OName (Q δ)) : (Q δ).Val :=
  ex fun r : SRep δ => ex fun h : GFn.{u} =>
    conj (HasVal δ h η) (conj (oeq S r.ext) (reg fun c => r.X ⊆ supp (Cond.get c) ∧
      TForces c fun z => (r.ap z).toZF ∈ C (h.tap δ z) ∧ Bdd (r.ap z)))

/-- Lift a name along a projection. -/
def oup {R P : Poset.{u}} (π : Proj R P) (S : OName P) : OName R := fun α => π.up (S α)

/-- `S` equals some member of the family `F` of `V[P]`, read in `V[R]`. -/
def inUp {R P : Poset.{u}} (π : Proj R P) (F : OName P → P.Val) (S : OName R) : R.Val :=
  ex fun T : OName P => conj (π.up (F T)) (oeq S (oup π T))

/-- `S` equals some member of the family `F`. -/
def inFam {P : Poset.{u}} (F : OName P → P.Val) (S : OName P) : P.Val :=
  ex fun T : OName P => conj (F T) (oeq S T)

/-- Two families of sets of ordinals agree up to equality. -/
def sameFam {P : Poset.{u}} (F G : OName P → P.Val) : P.Val :=
  all fun S => iffV (inFam F S) (inFam G S)

end

end ImOdLc.Berkeley
