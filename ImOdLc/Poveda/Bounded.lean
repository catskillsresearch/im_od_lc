module
public import ImOdLc.Poveda.Algebra

/-!
# Bounded formulas in Boolean-valued worlds

Syntax for Δ0 (bounded) formulas and for Π2 formulas `∀ x, ∃ y, ψ`, the class of formulas to
which Theorem 2.1 of Poveda (2026) applies. The semantics is given in an abstract
Boolean-valued world: a type of objects with values for equality and for the child relation.
Bounded quantification ranges over children and membership means equality with some child.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical


section helpers
variable {P : Poset.{u}}

/-- Pointwise equivalence of values below `p`. -/
def IffB (p : P.C) (a b : P.Val) : Prop := ∀ q, P.le q p → (a q ↔ b q)

theorem IffB.mono {p r : P.C} {a b : P.Val} (h : IffB p a b) (l : P.le r p) : IffB r a b :=
  fun q m => h q (P.trans m l)
theorem IffB.trans {p : P.C} {a b c : P.Val} (h : IffB p a b) (k : IffB p b c) : IffB p a c :=
  fun q m => (h q m).trans (k q m)
theorem IffB.symm {p : P.C} {a b : P.Val} (h : IffB p a b) : IffB p b a := fun q m => (h q m).symm
theorem IffB.refl {p : P.C} (a : P.Val) : IffB p a a := fun _ _ => Iff.rfl
theorem IffB.conj {p : P.C} {a b c d : P.Val} (h : IffB p a c) (k : IffB p b d) :
    IffB p (conj a b) (conj c d) := fun q m => and_congr (h q m) (k q m)
theorem IffB.imp {p : P.C} {a b c d : P.Val} (h : IffB p a c) (k : IffB p b d) :
    IffB p (imp a b) (imp c d) :=
  fun _ m => forall₂_congr fun r n => imp_congr (h r (P.trans n m)) (k r (P.trans n m))
theorem IffB.neg {p : P.C} {a c : P.Val} (h : IffB p a c) : IffB p (neg a) (neg c) :=
  fun _ m => forall₂_congr fun r n => not_congr (h r (P.trans n m))
theorem IffB.all {ι : Sort v} {p : P.C} {a c : ι → P.Val} (h : ∀ i, IffB p (a i) (c i)) :
    IffB p (all a) (all c) := fun q m => forall_congr' fun i => h i q m
theorem IffB.ex {ι : Sort v} {p : P.C} {a c : ι → P.Val} (h : ∀ i, IffB p (a i) (c i)) :
    IffB p (ex a) (ex c) := fun _ m => ⟨fun H r n =>
  let ⟨s, o, i, x⟩ := H r n; ⟨s, o, i, (h i s (P.trans o (P.trans n m))).1 x⟩, fun H r n =>
  let ⟨s, o, i, x⟩ := H r n; ⟨s, o, i, (h i s (P.trans o (P.trans n m))).2 x⟩⟩

theorem exMono {ι : Sort v} {κ : Sort w} {c : ι → P.Val} {d : κ → P.Val} {p : P.C} (h : ex c p)
    (k : ∀ q, P.le q p → ∀ i, c i q → ex d q) : ex d p := ex_elim (reg_reg _) h k

theorem IffB.mk' {p : P.C} {a b : P.Val}
    (h : ∀ q, P.le q p → a q → b q) (k : ∀ q, P.le q p → b q → a q) : IffB p a b :=
  fun q m => ⟨h q m, k q m⟩

theorem IffB.dense {p : P.C} {a b : P.Val} (ha : Reg a) (hb : Reg b)
    (h : P.DenseBelow p fun q => IffB q a b) : IffB p a b :=
  IffB.mk' (fun _ m x => hb.dense fun r n => let ⟨s, o, y⟩ := h r (P.trans n m)
      ⟨s, o, (y s (P.refl s)).1 (ha.mono x (P.trans o n))⟩)
    fun _ m x => ha.dense fun r n => let ⟨s, o, y⟩ := h r (P.trans n m)
      ⟨s, o, (y s (P.refl s)).2 (hb.mono x (P.trans o n))⟩

end helpers

/-! ## Syntax -/

/-- Δ0 formulas. Variables are de Bruijn indices; `all i φ` means `∀ z ∈ i, φ z`. -/
inductive D0
  | fls
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | imp (φ ψ : D0)
  | all (i : ℕ) (φ : D0)

/-- Extend an environment by a new innermost variable. -/
def push {I : Sort v} (x : I) (e : ℕ → I) : ℕ → I
  | 0 => x
  | n + 1 => e n

/-- A Π2 formula `∀ x, ∃ y, ψ`: variable `0` of the matrix is `y`, variable `1` is `x`
and variables `n + 2` are parameters. -/
structure Pi2 where
  mat : D0

/-! ## Worlds -/

/-- A Boolean-valued world. `ch i j` is the value of `i` being a child of `j`. -/
structure Wld (P : Poset.{u}) (I : Type v) where
  eq : I → I → P.Val
  ch : I → I → P.Val
  req : ∀ i j, Reg (eq i j)
  rch : ∀ i j, Reg (ch i j)

namespace Wld
variable {P : Poset.{u}} {I : Type v} (W : Wld P I)

/-- `l` is a child of `j` equal to `i`. -/
def hit (i j l : I) : P.Val := conj (W.ch l j) (W.eq i l)

theorem rhit (i j l : I) : Reg (W.hit i j l) := Reg.conj' (W.rch _ _) (W.req _ _)

/-- Membership. -/
abbrev mem (i j : I) : P.Val := ex (W.hit i j)

/-- Evaluation of a Δ0 formula. -/
def ev : D0 → (ℕ → I) → P.Val
  | .fls, _ => ofProp False
  | .eq i j, e => W.eq (e i) (e j)
  | .mem i j, e => W.mem (e i) (e j)
  | .imp φ ψ, e => imp (ev φ e) (ev ψ e)
  | .all i φ, e => all fun l => imp (W.ch l (e i)) (ev φ (push l e))

theorem rev (φ : D0) (e : ℕ → I) : Reg (W.ev φ e) := by
  induction φ generalizing e with
  | fls => exact Reg.ofProp' _
  | eq i j => exact W.req _ _
  | mem i j => exact reg_reg _
  | imp φ ψ a b => exact Reg.imp' (a e) (b e)
  | all i φ a => exact Reg.all' fun l => Reg.imp' (W.rch _ _) (a _)

/-- Value of `∃ y, ψ(y, x, a)`. -/
def exm (φ : Pi2) (x : I) (a : ℕ → I) : P.Val := ex fun y => W.ev φ.mat (push y (push x a))

/-- Value of a Π2 formula. -/
def pi2 (φ : Pi2) (a : ℕ → I) : P.Val := all fun x => W.exm φ x a

end Wld

section transfer
variable {P : Poset.{u}} {I : Type v} {J : Type w} (W : Wld P I) (W' : Wld P J)

/-- A correspondence between two worlds over the same poset. Matches of children may go
through a child of the other world. -/
structure Link (R : I → J → P.Val) : Prop where
  reg : ∀ i j, Reg (R i j)
  eq : ∀ {i j i' j' p}, R i i' p → R j j' p → IffB p (W.eq i j) (W'.eq i' j')
  forth : ∀ {i l p j}, R i j p → W.ch l i p → ex (fun l' => conj (W'.ch l' j) (R l l')) p
  back : ∀ {i l' p j}, R i j p → W'.ch l' j p → ex (fun l => conj (W.ch l i) (R l l')) p

variable {W W'} {R : I → J → P.Val}

theorem Link.f' (H : Link W W' R) {i l : I} {j : J} {p : P.C} {b : P.Val} (hb : Reg b)
    (r : R i j p) (c : W.ch l i p)
    (k : ∀ q, P.le q p → ∀ l', W'.ch l' j q → R l l' q → b q) : b p :=
  ex_elim hb (H.forth r c) fun q m l' x => k q m l' x.1 x.2

theorem Link.b' (H : Link W W' R) {i : I} {l' j : J} {p : P.C} {b : P.Val} (hb : Reg b)
    (r : R i j p) (c : W'.ch l' j p)
    (k : ∀ q, P.le q p → ∀ l, W.ch l i q → R l l' q → b q) : b p :=
  ex_elim hb (H.back r c) fun q m l x => k q m l x.1 x.2

theorem Link.mem (H : Link W W' R) {i j : I} {i' j' : J} {p : P.C} (r : R i i' p) (s : R j j' p) :
    IffB p (W.mem i j) (W'.mem i' j') := by
  refine IffB.mk' (fun q m h => exMono h fun t n l x => ?_) (fun q m h => exMono h fun t n l x => ?_)
  · refine H.f' (reg_reg _) ((H.reg _ _).mono s (P.trans n m)) x.1 fun o o' l' c rl => ?_
    have mt := P.trans o' (P.trans n m)
    exact ex_intro (W'.rhit i' j') l' ⟨c, (H.eq ((H.reg _ _).mono r mt) rl o (P.refl o)).1
      ((W.req _ _).mono x.2 o')⟩
  · refine H.b' (reg_reg _) ((H.reg _ _).mono s (P.trans n m)) x.1 fun o o' l' c rl => ?_
    have mt := P.trans o' (P.trans n m)
    exact ex_intro (W.rhit i j) l' ⟨c, (H.eq ((H.reg _ _).mono r mt) rl o (P.refl o)).2
      ((W'.req _ _).mono x.2 o')⟩

/-- Linked environments satisfy the same Δ0 formulas. -/
theorem Link.ev (H : Link W W' R) (φ : D0) {e : ℕ → I} {e' : ℕ → J} {p : P.C}
    (r : ∀ n, R (e n) (e' n) p) : IffB p (W.ev φ e) (W'.ev φ e') := by
  induction φ generalizing e e' p with
  | fls => exact IffB.refl _
  | eq i j => exact H.eq (r i) (r j)
  | mem i j => exact H.mem (r i) (r j)
  | imp φ ψ a b => exact (a r).imp (b r)
  | all i φ a =>
    have ext : ∀ {l l' t}, P.le t p → R l l' t → IffB t (W.ev φ (push l e)) (W'.ev φ (push l' e')) :=
      fun {l l' t} m h => a fun n => by
        cases n with
        | zero => exact h
        | succ n => exact (H.reg _ _).mono (r n) m
    refine IffB.mk' (fun q m h l' t n c => ?_) (fun q m h l t n c => ?_)
    · have mt := P.trans n m
      exact H.b' (W'.rev _ _) ((H.reg _ _).mono (r i) mt) c fun o o' l c' rl =>
        (ext (P.trans o' mt) rl o (P.refl o)).1 (h l o (P.trans o' n) c')
    · have mt := P.trans n m
      exact H.f' (W.rev _ _) ((H.reg _ _).mono (r i) mt) c fun o o' l' c' rl =>
        (ext (P.trans o' mt) rl o (P.refl o)).2 (h l' o (P.trans o' n) c')

end transfer

end

end ImOdLc.Poveda
