module
public import ImOdLc.Poveda.Kit

/-!
# Names along a projection

Values and names of the lower poset of Poveda's Lemma 2.6 are pulled back along the
projection `Π` to the upper poset. Pullback preserves the forcing semantics. The
translation of names `trN` is intended for transferring names of the tower to the lower
poset along `G` (Claim 2.17.4); this instance is not carried out here.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Name

variable {P Q : Poset.{u}}

/-- Transfer a name: each child `(x, c)` becomes a child `(τ x, d)` for every `d` with
`F c d`. -/
def trN (F : Option P.C → Q.C → Prop) : Name P → Name Q
  | .mk ι f c => .mk (Σ i : ι, {d : Q.C // F (c i) d}) (fun j => trN F (f j.1)) fun j => some j.2.1

theorem trN_ch (F : Option P.C → Q.C → Prop) (x : Name P) {l : Name Q} {p : Q.C} {w : Q.Val} (hw : Reg w)
    (h : nch l (trN F x) p) (f : ∀ q, Q.le q p → ∀ i d, F (x.cd i) d → trN F (x.el i) = l → inGen d q → w q) : w p := by
  cases x with
  | mk ι g c =>
    revert h; rw [trN]; intro h
    exact nch_elim hw h fun q m (j : Σ i : ι, {d : Q.C // F (c i) d}) e b => f q m j.1 j.2.1 j.2.2 e b

theorem trN_chI (F : Option P.C → Q.C → Prop) (x : Name P) (i : x.I) {d p : Q.C} (hd : F (x.cd i) d)
    (h : inGen d p) : nch (trN F (x.el i)) (trN F x) p := by
  cases x with
  | mk ι g c => rw [trN]; exact nch_intro (.mk (Σ i : ι, {d : Q.C // F (c i) d}) (fun j => trN F (g j.1)) fun j => some j.2.1) ⟨i, d, hd⟩ h


/-- A projection `π : Q → P` up to mutual extension. -/
structure Proj (P Q : Poset.{u}) (π : Q.C → P.C) : Prop where
  mono : ∀ {c d}, Q.le c d → P.le (π c) (π d)
  lift : ∀ {c b}, P.le b (π c) → ∃ d, Q.le d c ∧ P.le (π d) b

namespace Proj
variable {π : Q.C → P.C}

/-- Pullback of a value. -/
abbrev pb (π : Q.C → P.C) (v : P.Val) : Q.Val := fun c => v (π c)

variable (J : Proj P Q π)
include J

theorem reg {v : P.Val} (r : Reg v) : Reg (pb π v) :=
  ⟨fun h m => r.mono h (J.mono m), fun h => r.dense fun b m => by
    obtain ⟨d, n, l⟩ := J.lift m
    obtain ⟨e, o, x⟩ := h d n
    exact ⟨π e, P.trans (J.mono o) l, x⟩⟩

theorem neg_iff {v : P.Val} (r : Reg v) (c : Q.C) : neg v (π c) ↔ neg (pb π v) c :=
  ⟨fun h _ m => h _ (J.mono m), fun h _ m x => let ⟨_, n, l⟩ := J.lift m; h _ n (r.mono x l)⟩

theorem imp_iff {v w : P.Val} (rv : Reg v) (rw' : Reg w) (c : Q.C) : imp v w (π c) ↔ imp (pb π v) (pb π w) c :=
  ⟨fun h _ m => h _ (J.mono m), fun h _ m x => rw'.dense fun _ n => let ⟨d, o, l⟩ := J.lift (P.trans n m)
    ⟨π d, l, h _ o (rv.mono x (P.trans l n))⟩⟩

theorem ex_iff {I : Sort v} {f : I → P.Val} (rf : ∀ i, Reg (f i)) (c : Q.C) :
    ex f (π c) ↔ ex (fun i => pb π (f i)) c :=
  ⟨fun h _ m => let ⟨_, n, i, x⟩ := h _ (J.mono m); let ⟨e, o, l⟩ := J.lift n; ⟨e, o, i, (rf i).mono x l⟩,
   fun h _ m => let ⟨d, n, l⟩ := J.lift m; let ⟨e, o, i, x⟩ := h d n; ⟨π e, P.trans (J.mono o) l, i, x⟩⟩

/-- The world of names of `P` seen from `Q`. -/
abbrev W : Wld Q (Name P) :=
  ⟨fun x y => pb π (eqVal x y), fun x y => pb π (nch x y), fun _ _ => J.reg (reg_eq _ _), fun _ _ => J.reg (reg_reg _)⟩

theorem mem_iff (x y : Name P) (c : Q.C) : J.W.mem x y c ↔ memVal x y (π c) :=
  (J.ex_iff ((NW P).rhit x y) c).symm.trans (nw_mem x y _)

theorem ev_iff (φ : D0) (e : ℕ → Name P) (c : Q.C) : J.W.ev φ e c ↔ (NW P).ev φ e (π c) := by
  induction φ generalizing e c with
  | fls => rfl
  | eq i j => rfl
  | mem i j => exact (J.ex_iff ((NW P).rhit (e i) (e j)) c).symm
  | imp φ ψ a b =>
    have r1 := (NW P).rev φ e; have r2 := (NW P).rev ψ e
    exact (IffB.imp (fun d _ => a e d) (fun d _ => b e d) c (Q.refl c)).trans (J.imp_iff r1 r2 c).symm
  | all i φ a =>
    refine forall_congr' fun l => ?_
    exact (IffB.imp (a := pb π (nch l (e i))) (IffB.refl _) (fun d _ => a _ d) c (Q.refl c)).trans
      (J.imp_iff (reg_reg _) ((NW P).rev φ _) c).symm

theorem exm_iff (φ : Pi2) (x : Name P) (a : ℕ → Name P) (c : Q.C) : J.W.exm φ x a c ↔ (NW P).exm φ x a (π c) :=
  (IffB.ex (fun _ => fun d _ => J.ev_iff φ.mat _ d) c (Q.refl c)).trans
    (J.ex_iff (fun _ => (NW P).rev φ.mat _) c).symm

end Proj

end

end ImOdLc.Poveda
