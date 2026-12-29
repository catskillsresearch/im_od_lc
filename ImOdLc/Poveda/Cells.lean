module
public import ImOdLc.Poveda.Bridge

/-!
# Gates

The dense sets that the induced filter `G` must meet for the forcing theorem behind
Section 2.1 and Lemma 2.17 of Poveda (2026) are indexed by a set of `gates`. The value of a
gate is an existential statement `∃ i, atom i ∧ left i ∧ right i` over indices, where each of the latter
refers positively or negatively to another gate. On the side of `K` the existential ranges
over available indices only.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Bridge

section
variable {P : Poset.{u}}

/-- Polarity. -/
def pol (s : Bool) (v : P.Val) : P.Val := if s then v else neg v

theorem rpol (s : Bool) {v : P.Val} (r : Reg v) : Reg (pol s v) := by
  cases s
  exacts [Reg.neg' r, r]

theorem pol_congr (s : Bool) {p : P.C} {v w : P.Val} (h : IffB p v w) : IffB p (pol s v) (pol s w) := by
  cases s
  exacts [h.neg, h]


end

theorem neg_ex_iff {P : Poset.{u}} {I : Sort v} {c d : I → P.Val} (rc : ∀ i, Reg (c i))
    (rd : ∀ i, Reg (d i)) (b : P.C) :
    all (fun i => imp (c i) (d i)) b ↔ neg (ex fun i => conj (c i) (neg (d i))) b := by
  constructor
  · intro h q m e
    obtain ⟨r, n, i, x, y⟩ := Reg.exists_of_ex e
    exact y r (P.refl r) (h i r (P.trans n m) x)
  · intro h i q m x
    by_contra y
    obtain ⟨r, n, z⟩ := (rd i).exists_neg y
    exact h r (P.trans n m) (ex_intro (c := fun i => conj (c i) (neg (d i)))
      (fun i => Reg.conj' (rc i) (Reg.neg' (rd i))) i ⟨(rc i).mono x n, z⟩)

/-- A system of gates. `val` is given externally and must satisfy the defining clauses. -/
structure Gates (T : Poset.{u}) (Q I : Type u) where
  val : Q → T.Val
  atom : Q → I → T.Val
  ratom : ∀ q i, Reg (atom q i)
  lhs : Q → I → Bool × Q
  rhs : Q → I → Bool × Q

namespace Gates
variable {T K : Poset.{u}} {Q I : Type u} (Γ : Gates T Q I)

abbrev lit (l : Bool × Q) : T.Val := pol l.1 (Γ.val l.2)
abbrev alt (q : Q) (i : I) : T.Val := conj (Γ.atom q i) (conj (Γ.lit (Γ.lhs q i)) (Γ.lit (Γ.rhs q i)))

structure Sound : Prop where
  rval : ∀ q, Reg (Γ.val q)
  eq : ∀ q b, Γ.val q b ↔ ex (Γ.alt q) b

variable {Γ}

theorem Sound.rlit (S : Γ.Sound) (l : Bool × Q) : Reg (Γ.lit l) := rpol _ (S.rval _)
theorem Sound.ralt (S : Γ.Sound) (q : Q) (i : I) : Reg (Γ.alt q i) :=
  Reg.conj' (Γ.ratom q i) (Reg.conj' (S.rlit _) (S.rlit _))

/-- Support of the gates by a bridge. -/
structure Supp (Γ : Gates T Q I) (B : Bridge T K) (pres : I → K.C → Prop) (av : Q → K.C → Prop) : Prop where
  aopen : ∀ q, K.IsOpen (av q)
  dl : ∀ {q i p}, av q p → pres i p → av (Γ.lhs q i).2 p
  dr : ∀ {q i p}, av q p → pres i p → av (Γ.rhs q i).2 p
  dec : ∀ {q p}, av q p → B.Dec p (Γ.val q)
  wit : ∀ {q p}, av q p → B.Wit pres p (Γ.alt q)

variable {B : Bridge T K} {pres : I → K.C → Prop} {av : Q → K.C → Prop}

/-- The transferred literal. -/
abbrev klit (Γ : Gates T Q I) (B : Bridge T K) (l : Bool × Q) : K.Val := pol l.1 (B.L (Γ.val l.2))

/-- One unfolding of a transferred gate. -/
abbrev unf (Γ : Gates T Q I) (B : Bridge T K) (pres : I → K.C → Prop) (q : Q) : K.Val :=
  exP pres fun i => conj (B.L (Γ.atom q i)) (conj (Γ.klit B (Γ.lhs q i)) (Γ.klit B (Γ.rhs q i)))

variable (S : Γ.Sound) (H : Γ.Supp B pres av)
include S H

theorem Supp.lit_iff {l : Bool × Q} {p : K.C} (a : av l.2 p) : IffB p (B.L (Γ.lit l)) (Γ.klit B l) := by
  obtain ⟨s, q⟩ := l
  cases s
  exacts [L_neg (S.rval q) (H.dec a) (IffB.refl _), IffB.refl _]

theorem Supp.alt_iff {q : Q} {i : I} {p : K.C} (a : av q p) (h : pres i p) :
    B.L (Γ.alt q i) p ↔ conj (B.L (Γ.atom q i)) (conj (Γ.klit B (Γ.lhs q i)) (Γ.klit B (Γ.rhs q i))) p :=
  L_conj (Γ.ratom q i) (Reg.conj' (S.rlit _) (S.rlit _)) (IffB.refl _)
    (L_conj (S.rlit _) (S.rlit _) (H.lit_iff S (H.dl a h)) (H.lit_iff S (H.dr a h))) p (K.refl p)

theorem Supp.unf_iff {q : Q} {p : K.C} (a : av q p) : IffB p (B.L (Γ.val q)) (Γ.unf B pres q) :=
  (iffB_congr (S.eq q) p).trans (L_ex (S.ralt q) (H.wit a) fun _ m _ h => H.alt_iff S (H.aopen _ _ _ a m) h)

end Gates

end

end ImOdLc.Poveda
