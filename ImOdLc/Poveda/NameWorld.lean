module
public import ImOdLc.Poveda.Bounded

/-!
# The world of forcing names

The Δ0 semantics over all forcing names, its compatibility with the atomic forcing relation
~~memVal~~, and its congruence under forced equality. The operator ~~□_κ~~ of Section 2 of
Poveda (2026) is restated for this semantics.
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

/-- `l` is a syntactic child of `y`. -/
abbrev nch (l y : Name P) : P.Val := ex fun i : {i : y.I // y.el i = l} => edge (y.cd i.1)

theorem nch_intro (y : Name P) (i : y.I) {p : P.C} (h : edge (y.cd i) p) : nch (y.el i) y p :=
  ex_intro (fun _ => reg_edge _) ⟨i, rfl⟩ h

theorem nch_elim {l y : Name P} {p : P.C} {b : P.Val} (hb : Reg b) (h : nch l y p)
    (k : ∀ q, P.le q p → ∀ i, y.el i = l → edge (y.cd i) q → b q) : b p :=
  ex_elim hb h fun q m i x => k q m i.1 i.2 x

/-- The world of all names. -/
def NW (P : Poset.{u}) : Wld P (Name P) := ⟨eqVal, nch, reg_eq, fun _ _ => reg_reg _⟩

@[simp] theorem NW_eq (x y : Name P) : (NW P).eq x y = eqVal x y := rfl
@[simp] theorem NW_ch (x y : Name P) : (NW P).ch x y = nch x y := rfl

theorem nw_mem (x y : Name P) (p : P.C) : (NW P).mem x y p ↔ memVal x y p :=
  ⟨fun h => ex_elim (reg_mem _ _) h fun _ _ _ a => nch_elim (reg_mem _ _) a.1 fun _ m i e c => by
    subst e; exact ex_intro (fun j => reg_child (y.cd j) x (y.el j)) i ⟨c, (reg_eq _ _).mono a.2 m⟩,
   fun h => exMono h fun _ _ i a => ex_intro ((NW P).rhit x y) (y.el i) ⟨nch_intro y i a.1, a.2⟩⟩

/-- One half of forced equality, phrased with worlds. -/
theorem nw_half (x y : Name P) (p : P.C) :
    subVal x.cd y.cd (fun i j => eqVal (x.el i) (y.el j)) p ↔
      all (fun l => imp (nch l x) ((NW P).mem l y)) p := by
  constructor
  · intro h l q m c
    refine nch_elim (reg_reg _) c fun t n i e c' => ?_
    subst e
    exact (nw_mem _ _ _).2 (h i t (P.trans n m) c')
  · intro h i q m c
    exact (nw_mem _ _ _).1 (h _ q m (nch_intro x i c))

theorem nw_half' (x y : Name P) (p : P.C) :
    subVal y.cd x.cd (fun j i => eqVal (x.el i) (y.el j)) p ↔
      all (fun l => imp (nch l y) ((NW P).mem l x)) p := by
  rw [← nw_half]
  exact ⟨sub_map fun _ _ _ => eq_symm _ _, sub_map fun _ _ _ => eq_symm _ _⟩

def Congr (P : Poset.{u}) (φ : D0) : Prop :=
  ∀ {e e' : ℕ → Name P} {p : P.C}, (∀ n, eqVal (e n) (e' n) p) → IffB p ((NW P).ev φ e) ((NW P).ev φ e')

theorem nw_congr_all {φ : D0} (a : Congr P φ) (i : ℕ) {e e' : ℕ → Name P} {p : P.C}
    (r : ∀ n, eqVal (e n) (e' n) p) : ∀ q, P.le q p → (NW P).ev (.all i φ) e q →
      (NW P).ev (.all i φ) e' q := by
  intro q m h l t n c
  refine nch_elim ((NW P).rev _ _) c fun s o k' ek c' => ?_
  subst ek
  have ms := P.trans o (P.trans n m)
  have := ((eqVal_iff _ _ s).1 ((reg_eq _ _).mono (r i) ms)).2 k' s (P.refl s) c'
  refine ex_elim ((NW P).rev _ _) this fun s' o' k'' d => ?_
  have ms' := P.trans o' ms
  refine (a (e := push (Name.el (e i) k'') e) (e' := push (Name.el (e' i) k') e') (p := s')
    (fun n => ?_) s' (P.refl s')).1 (h _ s' (P.trans o' (P.trans o n)) (nch_intro _ k'' d.1))
  cases n with
  | zero => exact d.2
  | succ n => exact (reg_eq _ _).mono (r n) ms'

/-- Forced equality is a congruence for the world of names. -/
theorem nw_congr (φ : D0) : Congr P φ := by
  induction φ with
  | fls => intro e e' p r; exact IffB.refl _
  | eq i j =>
    intro e e' p r q m
    have a := (reg_eq _ _).mono (r i) m
    have b := (reg_eq _ _).mono (r j) m
    exact ⟨fun h => eq_trans _ _ _ (eq_symm _ _ a) (eq_trans _ _ _ h b),
      fun h => eq_trans _ _ _ a (eq_trans _ _ _ h (eq_symm _ _ b))⟩
  | mem i j =>
    intro e e' p r q m
    have a := (reg_eq _ _).mono (r i) m
    have b := (reg_eq _ _).mono (r j) m
    exact (nw_mem _ _ q).trans (Iff.trans ⟨fun h => mem_congr_right b (mem_congr_left a h),
      fun h => mem_congr_right (eq_symm _ _ b) (mem_congr_left (eq_symm _ _ a) h)⟩ (nw_mem _ _ q).symm)
  | imp φ ψ a b => intro e e' p r; exact (a r).imp (b r)
  | all i φ a =>
    intro e e' p r
    exact IffB.mk' (nw_congr_all a i r)
      (nw_congr_all a i fun n => eq_symm _ _ (r n))

/-- `□_κ φ(a⃗)` (Poveda, Section 2), in the bounded semantics over all names. -/
def Pi2.Box (φ : Pi2) (κ : Cardinal.{u}) (a : ℕ → ZFSet.{u}) : Prop :=
  ∀ P : Poset.{u}, P.DirectedClosed κ → ∀ p, (NW P).pi2 φ (fun n => check (a n)) p

end

end ImOdLc.Poveda
