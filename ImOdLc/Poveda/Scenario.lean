module
public import ImOdLc.UB.Ultra

/-!
# Π₂ properties and the scenario of Lemma 2.17

The interface in which Theorem 2.1 of Poveda (2026) is derived along Section 2.1.

A Π₂ property `∀ x, ∃ y, ψ(x, y, a)` with an absolute matrix `ψ` is interpreted in each
forcing extension as an `Arena`: challenges `x`, witnesses `y`, the matrix, and a rank for
each object, so that the property can be relativized to an initial stage. Two kinds of
properties are admitted (`Form`): syntactic Π₂ formulas with a Δ0 matrix, and the property
`∀ A ∈ Γ, A is universally Baire` used in Theorem 3.4, whose Π₂ shape is
"for every `A ∈ Γ` and every poset `S` there are trees complementing `A` for `S`".

`Scenario` records the data that Section 2.1 obtains from Lemmas 2.14–2.17.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset UB
open Classical

/-- The interpretation of a Π₂ property at fixed parameters in the extension by `P`. -/
structure Arena (P : Poset.{u}) where
  X : Type (u + 1)
  Y : Type (u + 1)
  rx : X → Ordinal.{u}
  ry : Y → Ordinal.{u}
  mat : X → Y → P.Val
  rmat : ∀ x y, Reg (mat x y)

namespace Arena
variable {P : Poset.{u}} (A : Arena P)

/-- `∃ y, ψ(x, y)`. -/
abbrev wit (x : A.X) : P.Val := ex (A.mat x)

/-- The property in the whole extension. -/
abbrev full : P.Val := all A.wit

/-- `∃ y` of rank below `α` with `ψ(x, y)`. -/
abbrev witIn (α : Ordinal.{u}) (x : A.X) : P.Val := ex fun y : {y // A.ry y < α} => A.mat x y.1

/-- The property relativized to the stage `α`. -/
abbrev stage (α : Ordinal.{u}) : P.Val := all fun x : {x // A.rx x < α} => A.witIn α x.1

theorem reg_stage (α : Ordinal.{u}) : Reg (A.stage α) := Reg.all' fun _ => reg_reg _

/-- The stage `α` is correct for the property below `p`: challenges in the stage that have a
witness at all have one in the stage. This is the operative content of `α` being
Σ₁-correct. -/
def Correct (α : Ordinal.{u}) (p : P.C) : Prop :=
  ∀ x, A.rx x < α → imp (A.wit x) (A.witIn α x) p

variable {A}

/-- Reflection: a refutation of the property is witnessed by one challenge, which refutes it
in every stage containing that challenge. -/
theorem reflect {p : P.C} (h : neg A.full p) :
    ∃ q, P.le q p ∧ ∃ x, neg (A.wit x) q ∧ ∀ α, A.rx x < α → neg (A.stage α) q := by
  have hn := h p (P.refl p)
  obtain ⟨x, hx⟩ := not_forall.1 hn
  obtain ⟨q, m, hq⟩ := (reg_reg _ : Reg (A.wit x)).exists_neg hx
  refine ⟨q, m, x, hq, fun α hα r o s => hq r o ?_⟩
  intro t l
  obtain ⟨t', l', y, c⟩ := s ⟨x, hα⟩ t l
  exact ⟨t', l', y.1, c⟩

/-- Upward absoluteness of the negation from a correct stage. -/
theorem upward {α : Ordinal.{u}} {p : P.C} (hc : A.Correct α p) (h : neg (A.stage α) p) :
    neg A.full p := fun q m f => h q m fun x => hc x.1 x.2 q m (f x.1)

end Arena

/-! ## The admitted properties -/

/-- Π₂ properties covered by the formalized Theorem 2.1. -/
inductive Form
  /-- A syntactic Π₂ formula `∀ x, ∃ y, ψ` with Δ0 matrix. -/
  | syn (φ : Pi2)
  /-- `∀ A ∈ Γ, A is universally Baire` (proof of Theorem 3.4). -/
  | ub

/-- Parameters of a property. -/
def Form.Par : Form → Type (u + 1)
  | .syn _ => ℕ → ZFSet.{u}
  | .ub => ULift.{u + 1} (Set (Set BaireReal))

/-- Syntactic rank of a name. -/
def nrank {P : Poset.{u}} : Name P → Ordinal.{u}
  | .mk _ f _ => ⨆ i, nrank (f i) + 1

/-- The arena of the property `∀ A ∈ F, A is universally Baire`. -/
def ubArena {P : Poset.{u}} (F : FName P) : Arena P where
  X := ULift.{u + 1} (SName P) × Further P
  Y := NTree P × NTree P
  rx x := (#x.2.R.C).ord
  ry y := max (#y.1.I).ord (#y.2.I).ord
  mat x y := imp (F.mem x.1.down) (NCompl x.2 x.1.down y)
  rmat _ _ := Reg.imp' (F.reg _) (reg_ncompl _ _ _)

theorem ubArena_full {P : Poset.{u}} (F : FName P) (p : P.C) :
    (ubArena F).full p ↔ all (fun A => imp (F.mem A) (NUB A)) p :=
  ⟨fun h A q m a E => ex_elim (reg_reg _) (h (⟨A⟩, E) |> fun t => (reg_reg _).mono t m) fun r o y c =>
      ex_intro (reg_ncompl E A) y (c r (P.refl r) ((F.reg A).mono a o)),
    fun h x q m => by
      obtain ⟨r, o, d⟩ := decide_dense _ (F.reg x.1.down) q
      rcases d with d | d
      · obtain ⟨s, l, y, c⟩ := Reg.exists_of_ex (h x.1.down r (P.trans o m) d x.2)
        exact ⟨s, P.trans l o, y, fun t k _ => (reg_ncompl _ _ _).mono c k⟩
      · exact ⟨r, o, (NTree.ofTree ⟨PEmpty, fun _ _ => False⟩, NTree.ofTree ⟨PEmpty, fun _ _ => False⟩),
          fun t k a => (d t k a).elim⟩⟩

/-- A ground family of sets of reals inside `V[P]`. -/
def famOf {P : Poset.{u}} (G : Set (Set BaireReal)) : FName P :=
  FName.sat fun A => ex fun B : G => A.eq (SName.ofSet B.1)

/-- A transitive set containing all values of `f` on `c`. -/
def hullOf {k : Kind} {δ : Ordinal.{u}} (c : (tower k δ).C) (f : ZFSet.{u} → ℕ → ZFSet.{u}) :
    ZFSet.{u} :=
  transClosure (ZFSet.range fun t : El (Cond.get c) × ULift.{u} ℕ => f t.1.get t.2.down)

theorem mem_hullOf {k : Kind} {δ : Ordinal.{u}} (c : (tower k δ).C) (f : ZFSet.{u} → ℕ → ZFSet.{u})
    {z : ZFSet.{u}} (hz : z ∈ Cond.get c) (n : ℕ) : f z n ∈ hullOf c f :=
  subset_transClosure _ (ZFSet.mem_range.2 ⟨(El.put hz, ⟨n⟩), by simp⟩)

/-- The arena at ground parameters. -/
def Form.ground : (φ : Form) → (P : Poset.{u}) → φ.Par.{u} → Arena P
  | .syn ψ, P, a => ⟨Name P, Name P, nrank, nrank,
      fun x y => (NW P).ev ψ.mat (push y (push x fun n => Name.check (a n))), fun _ _ => (NW P).rev _ _⟩
  | .ub, _, G => ubArena (famOf G.down)

/-- The arena in `V[J]` at the ultrapower elements represented by `f` on `c`. -/
def Form.ultra {k : Kind} {δ : Ordinal.{u}} : (φ : Form) → (c : (tower k δ).C) →
    (ZFSet.{u} → φ.Par.{u}) → Arena (tower k δ)
  | .syn ψ, c, f => ⟨Name _, Name _, nrank, nrank,
      fun x y => (Rep.ultra k δ (hullOf c f)).W.ev ψ.mat (push (.inl y) (push (.inl x) fun n =>
        .inr (Rep.mk' c (fun z => f z n) fun _ hz => mem_hullOf c f hz n))),
      fun _ _ => (Rep.ultra k δ _).W.rev _ _⟩
  | .ub, c, f => ubArena (URep.fam c fun z => (f z).down)

/-- `□_κ φ(a)` (Poveda, Section 2). -/
def Form.Box (φ : Form) (κ : Cardinal.{u}) (a : φ.Par.{u}) : Prop :=
  ∀ P : Poset.{u}, P.DirectedClosed κ → Valid (φ.ground P a).full

theorem Form.box_syn (ψ : Pi2) (κ : Cardinal.{u}) (a : ℕ → ZFSet.{u}) :
    (Form.syn ψ).Box κ a ↔ ψ.Box κ a := Iff.rfl

/-! ## The local extension `X̄[G]` -/

/-- The induced filter `G` (Lemma 2.15): some model of the generic captures `e`. -/
def gIn (k : Kind) {δ : Ordinal.{u}} (S : Str.{u}) (e : (tower k δ).C) : S.poset.Val :=
  ex fun t : {t : S.poset.C // InG k S (Cond.get e) t} => inGen t.1

/-- Some condition of the induced filter `G` forces `v`. -/
abbrev viaG {T K : Poset.{u}} (G : T.C → K.Val) (v : T.Val) : K.Val :=
  ex fun b => conj (G b) (ofProp (v b))

theorem viaG_mk {T K : Poset.{u}} {G : T.C → K.Val} (rG : ∀ b, Reg (G b)) {v : T.Val} {b : T.C}
    {p : K.C} (g : G b p) (h : v b) : viaG G v p :=
  ex_intro (c := fun b => conj (G b) (ofProp (v b))) (fun b => Reg.conj' (rG b) (Reg.ofProp' _)) b ⟨g, h⟩

/-- The scenario of Section 2.1 for a condition `q` of the tower, a representative `f`, and a
challenge `x₀` refuting the property. `S` is the algebra of the poset of models `X_*`
(Definition 2.4) whose generic is `H`. -/
structure Scenario (k : Kind) (δ : Cardinal.{u}) (φ : Form) (c : (tower k δ.ord).C)
    (f : ZFSet.{u} → φ.Par.{u}) (q : (tower k δ.ord).C) (x₀ : (φ.ultra c f).X) where
  S : Str.{u}
  hδ : S.δ = δ.ord
  hμ : S.μ = Kind.bound k δ
  /-- The condition below which the scenario is realized. -/
  h₀ : S.poset.C
  /-- `q` is captured, so its collapse lies in `G` (Remark 2.16). -/
  cap : InG k S (Cond.get q) h₀
  /-- `G` is directed below `h₀` (Claim 2.15.2). -/
  dir : ∀ (b d : (tower k δ.ord).C) (p : S.poset.C), S.poset.le p h₀ →
    gIn k S b p → gIn k S d p →
    S.poset.DenseBelow p fun r => ∃ e : (tower k δ.ord).C, gIn k S e r ∧
      (tower k δ.ord).le e b ∧ (tower k δ.ord).le e d
  /-- The reflecting stage `λ > δ` and its collapse `λ̄`. -/
  lam : Ordinal.{u}
  lam_gt : δ.ord < lam
  lam_x : (φ.ultra c f).rx x₀ < lam
  lamBar : Ordinal.{u}
  /-- The point `σ"⋃ dom(f̄)`. -/
  z : ZFSet.{u}
  z_eq : z = Str.val h₀ ∩ supp (Cond.get q) ∩ supp (Cond.get c)
  /-- The value in `X̄[G]` of the name for the collapse of `[f̄]_G`. -/
  b : φ.Par.{u}
  /-- Lemma 2.17, first part: `k_G` is the collapse, so this value is `f(z)`. -/
  b_eq : b = f z
  /-- Correspondence between objects of `X̄[G]` and of `V[H]` below `λ̄⁺⁺`. -/
  RX : (φ.ultra c f).X → (φ.ground S.poset b).X → S.poset.Val
  RY : (φ.ultra c f).Y → (φ.ground S.poset b).Y → S.poset.Val
  rRX : ∀ x x', Reg (RX x x')
  rRY : ∀ y y', Reg (RY y y')
  /-- (Υ), `X̄[G]_{λ̄} ⊆ V[H]_{λ̄}` at the challenge `x₀`, which belongs to `X`. -/
  forth : ex (fun x' : {x' // (φ.ground S.poset b).rx x' < lamBar} => RX x₀ x'.1) h₀
  /-- (Υ), `V[H]_{λ̄} ⊆ X̄[G]_{λ̄}` for witnesses. -/
  back : ∀ y', (φ.ground S.poset b).ry y' < lamBar →
    ex (fun y : {y // (φ.ultra c f).ry y < lam} => RY y.1 y') h₀
  /-- Corresponding objects satisfy the absolute matrix alike. -/
  agree : ∀ x x' y y' p, S.poset.le p h₀ → RX x x' p → RY y y' p →
    (φ.ground S.poset b).mat x' y' p →
    viaG (gIn k S) ((φ.ultra c f).mat x y) p
  /-- `λ̄` remains correct in `V[H]`. -/
  correct : (φ.ground S.poset b).Correct lamBar h₀

namespace Scenario
variable {k : Kind} {δ : Cardinal.{u}} {φ : Form} {c q : (tower k δ.ord).C}
  {f : ZFSet.{u} → φ.Par.{u}} {x₀ : (φ.ultra c f).X} (N : Scenario k δ φ c f q x₀)

theorem z_mem (hq : (tower k δ.ord).le q c) : N.z ∈ Cond.get c := N.z_eq ▸ (tle.1 hq).2 _ N.cap.2.2

/-- The induced filter as a value. -/
abbrev G : (tower k δ.ord).C → N.S.poset.Val := gIn k N.S

theorem g_q : N.G q N.h₀ :=
  ex_intro (c := fun t : {t : N.S.poset.C // InG k N.S (Cond.get q) t} => inGen t.1)
    (fun _ => reg_reg _) ⟨N.h₀, N.cap⟩ (inGen_self _)

/-- `∃ y ∈ X̄[G]_λ̄, ψ(x, y)`, evaluated in the local extension. -/
abbrev locWit (x : (φ.ultra c f).X) : N.S.poset.Val :=
  ex fun y : {y // (φ.ultra c f).ry y < N.lam} => viaG N.G ((φ.ultra c f).mat x y.1)

/-- By the forcing theorem for `G`, the refutation forced by `q` holds in `X̄[G]_λ̄`. -/
theorem loc_neg (h : neg ((φ.ultra c f).witIn N.lam x₀) q) : neg (N.locWit x₀) N.h₀ := by
  intro p m l
  obtain ⟨r, o, y, hy⟩ := Reg.exists_of_ex l
  obtain ⟨s, n, e, g, w⟩ := Reg.exists_of_ex hy
  have ms : N.S.poset.le s N.h₀ := N.S.poset.trans n (N.S.poset.trans o m)
  obtain ⟨_, _, d, _, d1, d2⟩ := N.dir e q s ms g ((reg_reg _).mono N.g_q ms) s (N.S.poset.refl s)
  exact h d d2 (ex_intro (c := fun y : {y // (φ.ultra c f).ry y < N.lam} => (φ.ultra c f).mat x₀ y.1)
    (fun _ => (φ.ultra c f).rmat _ _) y (((φ.ultra c f).rmat _ _).mono w d1))

/-- By (Υ), the refutation passes from `X̄[G]_λ̄` to `V[H]_λ̄`. -/
theorem transfer (h : neg (N.locWit x₀) N.h₀) : neg ((φ.ground N.S.poset N.b).stage N.lamBar) N.h₀ := by
  intro p m st
  obtain ⟨r, o, x', rx⟩ := Reg.exists_of_ex ((reg_reg _).mono N.forth m)
  obtain ⟨s, n, y', w⟩ := Reg.exists_of_ex ((reg_reg _ : Reg ((φ.ground N.S.poset N.b).witIn N.lamBar x'.1)).mono (st x') o)
  have ms := N.S.poset.trans n (N.S.poset.trans o m)
  obtain ⟨t, l, y, ry⟩ := Reg.exists_of_ex ((reg_reg _).mono (N.back y'.1 y'.2) ms)
  have mt := N.S.poset.trans l ms
  have a := N.agree x₀ x'.1 y.1 y'.1 t mt ((N.rRX _ _).mono rx (N.S.poset.trans l n)) ry
    (((φ.ground N.S.poset N.b).rmat _ _).mono w l)
  exact h t mt (ex_intro (c := fun y : {y // (φ.ultra c f).ry y < N.lam} =>
    viaG N.G ((φ.ultra c f).mat x₀ y.1)) (fun _ => reg_reg _) y a)

end Scenario

end

end ImOdLc.Poveda
