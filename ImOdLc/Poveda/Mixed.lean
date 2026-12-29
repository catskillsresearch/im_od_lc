module
public import ImOdLc.Poveda.NameWorld

/-!
# Mixing forcing names with elements of a generic ultrapower

Theorem 2.1 of Poveda (2026) concerns the truth in `V[J]` of a formula about an element `a`
of the generic ultrapower `M`. Instead of building a name for the transitive collapse of
`[f]`, which would need the well-foundedness of the ultrapower, we evaluate Δ0 formulas in
the mixed world of all forcing names together with representatives of ultrapower elements.
Equality between a name and a representative is defined by recursion on the name, and
equality between representatives by Łoś's theorem. Informally, whenever the collapse exists, this agrees
with evaluating the formula at the collapsed element, by absoluteness of Δ0 formulas. That
agreement is not proved here.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Name

variable {P : Poset.{u}}

/-- A family of representatives of ultrapower elements. -/
structure Ultra (P : Poset.{u}) (R : Type u) where
  same : R → R → P.Val
  rch : R → R → P.Val
  rsame : ∀ r s, Reg (same r s)
  rrch : ∀ r s, Reg (rch r s)

namespace Ultra
variable {R : Type u} (A : Ultra P R)

/-- `t` is a child of `r` satisfying `E t`. -/
abbrev hitR (E : R → P.Val) (r t : R) : P.Val := conj (A.rch t r) (E t)

/-- Equality between a name and a representative, by recursion on the name. -/
def eqR : Name P → R → P.Val
  | .mk _ f c, r => conj
      (all fun i => imp (edge (c i)) (ex (A.hitR (eqR (f i)) r)))
      (all fun t => imp (A.rch t r) (ex fun i => conj (edge (c i)) (eqR (f i) t)))

theorem reqR (x : Name P) (r : R) : Reg (A.eqR x r) := by
  cases x; rw [eqR]
  exact Reg.conj' (Reg.all' fun _ => Reg.imp' (reg_edge _) (reg_reg _))
    (Reg.all' fun _ => Reg.imp' (A.rrch _ _) (reg_reg _))

theorem rhitR {x : Name P} (r t : R) : Reg (A.hitR (A.eqR x) r t) := Reg.conj' (A.rrch _ _) (A.reqR _ _)

/-- Value that some child of the name `x` equals the representative `t`. -/
abbrev inN (x : Name P) (t : R) : P.Val := ex (fun i => conj (edge (x.cd i)) (A.eqR (x.el i) t))

theorem eqR_iff (x : Name P) (r : R) (p : P.C) : A.eqR x r p ↔
    all (fun l => imp (nch l x) (ex (A.hitR (A.eqR l) r))) p ∧
    all (fun t => imp (A.rch t r) (A.inN x t)) p := by
  cases x with
  | mk ι f c =>
    rw [eqR]
    refine and_congr ⟨fun h l q m cl => nch_elim (reg_reg _) cl fun s n i e c' => ?_,
      fun h i q m c' => h _ q m (nch_intro (.mk ι f c) i c')⟩ Iff.rfl
    subst e; exact h i s (P.trans n m) c'

def meq : Name P ⊕ R → Name P ⊕ R → P.Val
  | .inl x, .inl y => eqVal x y
  | .inl x, .inr r => A.eqR x r
  | .inr r, .inl x => A.eqR x r
  | .inr r, .inr s => A.same r s

def mch : Name P ⊕ R → Name P ⊕ R → P.Val
  | .inl x, .inl y => nch x y
  | .inr r, .inr s => A.rch r s
  | _, _ => ofProp False

/-- The mixed world. -/
abbrev W : Wld P (Name P ⊕ R) where
  eq := A.meq
  ch := A.mch
  req a b := by
    rcases a with a | a <;> rcases b with b | b
    exacts [reg_eq _ _, A.reqR _ _, A.reqR _ _, A.rsame _ _]
  rch a b := by
    rcases a with a | a <;> rcases b with b | b
    exacts [reg_reg _, Reg.ofProp' _, Reg.ofProp' _, A.rrch _ _]

theorem mem_inl_iff (o : Name P ⊕ R) (x : Name P) (p : P.C) :
    A.W.mem o (.inl x) p ↔ ex (fun i => conj (edge (x.cd i)) (A.meq o (.inl (x.el i)))) p := by
  constructor
  · refine fun h => exMono h fun q _ l a => ?_
    rcases l with l | l
    · exact nch_elim (reg_reg _) a.1 fun s n i e c => by
        subst e; exact ex_intro (fun i => Reg.conj' (reg_edge _) (A.W.req o (.inl (x.el i)))) i
          ⟨c, (A.W.req _ _).mono a.2 n⟩
    · exact False.elim a.1
  · exact fun h => exMono h fun q _ i a =>
      ex_intro (A.W.rhit o (.inl x)) (.inl (x.el i)) ⟨nch_intro x i a.1, a.2⟩

theorem mem_inr_iff (o : Name P ⊕ R) (r : R) (p : P.C) :
    A.W.mem o (.inr r) p ↔ ex (A.hitR (fun t => A.meq o (.inr t)) r) p := by
  constructor
  · refine fun h => exMono h fun q _ l a => ?_
    rcases l with l | l
    · exact False.elim a.1
    · exact ex_intro (c := A.hitR (fun t => A.meq o (.inr t)) r)
        (fun _ => Reg.conj' (A.rrch _ _) (A.W.req _ _)) l a
  · exact fun h => exMono h fun q _ t a => ex_intro (A.W.rhit o (.inr r)) (.inr t) a

/-- Extensionality for the mixed equality, except between two representatives. -/
theorem ext_iff (x : Name P) (o : Name P ⊕ R) (p : P.C) : A.meq (.inl x) o p ↔
    all (fun l => imp (A.mch l (.inl x)) (A.W.mem l o)) p ∧
    all (fun l => imp (A.mch l o) (A.W.mem l (.inl x))) p := by
  have L : ∀ (x : Name P) (v : Name P ⊕ R → P.Val),
      (all (fun l => imp (A.mch l (.inl x)) (v l)) p ↔ all (fun l => imp (nch l x) (v (.inl l))) p) :=
    fun x v => ⟨fun h l => h (.inl l), fun h l => by
      rcases l with l | l
      · exact h l
      · exact fun _ _ c => False.elim c⟩
  rw [L x]
  rcases o with y | r
  · have nn : ∀ a b q, A.W.mem (.inl a) (.inl b) q ↔ (NW P).mem a b q := fun a b q =>
      (A.mem_inl_iff _ _ q).trans (nw_mem a b q).symm
    change eqVal x y p ↔ _
    rw [eqVal_iff, nw_half, nw_half', L y]
    exact and_congr (forall_congr' fun l => forall₂_congr fun q _ => imp_congr Iff.rfl (nn _ _ q).symm)
      (forall_congr' fun l => forall₂_congr fun q _ => imp_congr Iff.rfl (nn _ _ q).symm)
  · change A.eqR x r p ↔ _
    rw [eqR_iff]
    refine and_congr (forall_congr' fun l => forall₂_congr fun q _ =>
      imp_congr Iff.rfl (A.mem_inr_iff (.inl l) r q).symm) ⟨fun h l => ?_, fun h t q m c => ?_⟩
    · rcases l with l | t
      · exact fun _ _ c => False.elim c
      · exact fun q m c => (A.mem_inl_iff _ _ q).2 (h t q m c)
    · exact (A.mem_inl_iff (.inr t) x q).1 (h (.inr t) q m c)

/-- `∃ y, ψ` with `y` ranging over forcing names. -/
abbrev exm (φ : Pi2) (o : Name P ⊕ R) (a : ℕ → Name P ⊕ R) : P.Val :=
  ex fun y : Name P => A.W.ev φ.mat (push (.inl y) (push o a))

/-- The Π2 formula in the mixed world, with both unbounded quantifiers ranging over all
forcing names of the extension. -/
abbrev pi2 (φ : Pi2) (a : ℕ → Name P ⊕ R) : P.Val := all fun x : Name P => A.exm φ (.inl x) a

end Ultra

end

end ImOdLc.Poveda
