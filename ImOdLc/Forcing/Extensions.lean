module
public import ImOdLc.Forcing.Names

/-!
# Forcing extensions over forcing extensions

A reusable interface for iterated forcing in the weak forcing semantics over `V`.

* A `Proj R Q` presents `V[R]` as a generic extension of `V[Q]`. Every two-step iteration
  `Q * Ṡ` projects onto `Q`, and conversely a projection presents `V[R]` as the extension of
  `V[Q]` by the quotient forcing. Quantifying over `Further Q` is therefore the reading of
  "for every poset `S` in `V[Q]`".
* `Seq P I` is a name for an `ω`-sequence of elements of a ground type `I`; reals of
  `V[P]` are the case `I = ℕ`.
* `levy δ` is the Lévy collapse `Col(ω, <δ)`.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Forcing

noncomputable section

open Poset
open Classical

/-! ## Helpers -/

section
variable {P : Poset.{u}}

/-- Biconditional. -/
def iffV (a b : P.Val) : P.Val := conj (imp a b) (imp b a)

theorem reg_iffV {a b : P.Val} (ha : Reg a) (hb : Reg b) : Reg (iffV a b) :=
  Reg.conj' (Reg.imp' ha hb) (Reg.imp' hb ha)

theorem iffV_of {a b : P.Val} {p : P.C} (h : ∀ q, P.le q p → (a q ↔ b q)) : iffV a b p :=
  ⟨fun q m => (h q m).1, fun q m => (h q m).2⟩

theorem disj_elim {a b c : P.Val} (hc : Reg c) {p : P.C} (h : disj a b p)
    (l : ∀ q, P.le q p → a q → c q) (r : ∀ q, P.le q p → b q → c q) : c p :=
  hc.dense fun q m => let ⟨s, n, x⟩ := h q m
    ⟨s, n, x.elim (l s (P.trans n m)) (r s (P.trans n m))⟩

theorem val_ext {a b : P.Val} (h : ∀ p, a p ↔ b p) : a = b := funext fun p => propext (h p)

/-- A descending chain deciding a sequence of dense-below sets. -/
theorem chain {p : P.C} {β : Type v} (D : ℕ → P.C → β → Prop)
    (hD : ∀ n q, P.le q p → ∃ r, P.le r q ∧ ∃ b, D n r b) :
    ∃ (c : ℕ → P.C) (b : ℕ → β), (∀ n, P.le (c n) p ∧ D n (c n) (b n)) ∧
      ∀ n m, n ≤ m → P.le (c m) (c n) := by
  let step : ∀ n, {q // P.le q p} → {q // P.le q p} × β := fun n q =>
    ⟨⟨(hD n q.1 q.2).choose, P.trans (hD n q.1 q.2).choose_spec.1 q.2⟩,
      (hD n q.1 q.2).choose_spec.2.choose⟩
  have hs : ∀ n (q : {q // P.le q p}), P.le (step n q).1.1 q.1 ∧ D n (step n q).1.1 (step n q).2 :=
    fun n q => ⟨(hD n q.1 q.2).choose_spec.1, (hD n q.1 q.2).choose_spec.2.choose_spec⟩
  let s : ℕ → {q // P.le q p} := fun n => Nat.rec ⟨p, P.refl p⟩ (fun n q => (step n q).1) n
  refine ⟨fun n => (s (n + 1)).1, fun n => (step n (s n)).2, fun n => ⟨(s (n + 1)).2, (hs n (s n)).2⟩,
    fun n m h => ?_⟩
  induction h with
  | refl => exact P.refl _
  | step _ ih => exact P.trans (hs _ _).1 ih

end

/-! ## Projections -/

/-- A projection from `R` to `Q`: every `R`-generic filter induces a `Q`-generic filter. -/
structure Proj (R Q : Poset.{u}) where
  map : R.C → Q.C
  mono : ∀ {r s}, R.le r s → Q.le (map r) (map s)
  lift : ∀ {r q}, Q.le q (map r) → ∃ s, R.le s r ∧ Q.le (map s) q
  onto : ∀ q, ∃ r, Q.le (map r) q

namespace Proj
variable {R Q S : Poset.{u}} (π : Proj R Q)

/-- The identity projection. -/
def id' (Q : Poset.{u}) : Proj Q Q := ⟨id, id, fun {_ q} h => ⟨q, h, Q.refl _⟩, fun q => ⟨q, Q.refl q⟩⟩

/-- Composition of projections. -/
def comp (ρ : Proj S R) : Proj S Q where
  map s := π.map (ρ.map s)
  mono h := π.mono (ρ.mono h)
  lift h := by
    obtain ⟨r, hr, hq⟩ := π.lift h
    obtain ⟨s, hs, hr'⟩ := ρ.lift hr
    exact ⟨s, hs, Q.trans (π.mono hr') hq⟩
  onto q := by
    obtain ⟨r, hr⟩ := π.onto q
    obtain ⟨s, hs⟩ := ρ.onto r
    exact ⟨s, Q.trans (π.mono hs) hr⟩

/-- A value of `V[Q]` read in `V[R]`. -/
def up (v : Q.Val) : R.Val := fun r => v (π.map r)

theorem reg_up {v : Q.Val} (hv : Reg v) : Reg (π.up v) :=
  ⟨fun h l => hv.mono h (π.mono l), fun {r} h => hv.dense fun q m => by
    obtain ⟨s, hs, hq⟩ := π.lift m
    obtain ⟨t, ht, x⟩ := h s hs
    exact ⟨_, Q.trans (π.mono ht) hq, x⟩⟩

/-- "`1 ⊩ v`" for the quotient forcing over `V[Q]`. -/
def all' (v : R.Val) : Q.Val := fun q => ∀ r, Q.le (π.map r) q → v r

theorem reg_all' {v : R.Val} (hv : Reg v) : Reg (π.all' v) :=
  ⟨fun h l r m => h r (Q.trans m l), fun h r m => hv.dense fun s n => by
    obtain ⟨q, o, x⟩ := h (π.map s) (Q.trans (π.mono n) m)
    obtain ⟨t, ht, hq⟩ := π.lift o
    exact ⟨t, ht, x t hq⟩⟩

theorem all'_up {v : Q.Val} (hv : Reg v) (q : Q.C) : π.all' (π.up v) q ↔ v q :=
  ⟨fun h => hv.dense fun q' m => let ⟨r, hr⟩ := π.onto q'; ⟨_, hr, h r (Q.trans hr m)⟩,
    fun h _ m => hv.mono h m⟩

/-- "Some condition of the quotient forcing forces `v`". -/
def some' (v : R.Val) : Q.Val := reg fun q => ∃ r, Q.le q (π.map r) ∧ v r

end Proj

/-- A further generic extension of `V[Q]`, presented by a projection. -/
structure Further (Q : Poset.{u}) where
  R : Poset.{u}
  π : Proj R Q

/-! ## Names for sequences -/

/-- A name for an `ω`-sequence in the ground type `I`. -/
structure Seq (P : Poset.{u}) (I : Type v) where
  val : ℕ → I → P.Val
  reg : ∀ n i, Reg (val n i)
  disj : ∀ n i j p, val n i p → val n j p → i = j
  tot : ∀ n, Valid (ex (val n))

/-- A name for a real. -/
abbrev RName (P : Poset.{u}) := Seq P ℕ

namespace Seq
variable {P R : Poset.{u}} {I : Type v}

/-- The name of a ground sequence. -/
def const (f : ℕ → I) : Seq P I where
  val n i := ofProp (f n = i)
  reg _ _ := Reg.ofProp' _
  disj _ _ _ _ h k := h.symm.trans k
  tot n := fun _ => ex_intro (fun _ => Reg.ofProp' _) (f n) rfl

theorem const_val (f : ℕ → I) (n i p) : (const f : Seq P I).val n i p ↔ f n = i := Iff.rfl

/-- Lifting along a projection. -/
def up (π : Proj R P) (s : Seq P I) : Seq R I where
  val n i := π.up (s.val n i)
  reg n i := π.reg_up (s.reg n i)
  disj n i j _ := s.disj n i j _
  tot n _ r _ := by
    obtain ⟨q, m, i, x⟩ := Reg.exists_of_ex (s.tot n (π.map r))
    obtain ⟨t, ht, hq⟩ := π.lift m
    exact ⟨t, ht, i, (s.reg n i).mono x hq⟩

theorem dec (s : Seq P I) (n : ℕ) (p : P.C) : ∃ q, P.le q p ∧ ∃ i, s.val n i q :=
  Reg.exists_of_ex (s.tot n p)

/-- Equality of sequences. -/
def eq (s t : Seq P I) : P.Val := all fun n => ex fun i => conj (s.val n i) (t.val n i)

theorem reg_eq (s t : Seq P I) : Reg (s.eq t) := Reg.all' fun _ => reg_reg _

theorem eq_of {s t : Seq P I} {p : P.C} (h : ∀ n i q, P.le q p → s.val n i q → t.val n i q) :
    s.eq t p := fun n => ex_elim (reg_reg _) (s.tot n p) fun q m i x =>
  ex_intro (fun i => Reg.conj' (s.reg n i) (t.reg n i)) i ⟨x, h n i q m x⟩

theorem eq_refl (s : Seq P I) (p : P.C) : s.eq s p := eq_of fun _ _ _ _ x => x

theorem eq_val {s t : Seq P I} {p : P.C} (h : s.eq t p) {n i} (x : s.val n i p) : t.val n i p :=
  ex_elim (t.reg n i) (h n) fun _ m _ y => s.disj n _ _ _ y.1 ((s.reg n i).mono x m) ▸ y.2

theorem eq_symm {s t : Seq P I} {p : P.C} (h : s.eq t p) : t.eq s p := fun n q m =>
  let ⟨r, o, i, x⟩ := h n q m; ⟨r, o, i, x.2, x.1⟩

theorem eq_trans {s t w : Seq P I} {p : P.C} (h : s.eq t p) (k : t.eq w p) : s.eq w p :=
  eq_of fun _ _ _ m x => eq_val ((reg_eq _ _).mono k m) (eq_val ((reg_eq _ _).mono h m) x)

theorem eq_up (π : Proj R P) (s t : Seq P I) {r : R.C} (h : s.eq t (π.map r)) :
    (s.up π).eq (t.up π) r :=
  eq_of fun _ _ _ m x => eq_val ((reg_eq _ _).mono h (π.mono m)) x

/-- The first `n` entries of `s` are given by `l`. -/
def pre (s : Seq P I) (f : ℕ → I) (n : ℕ) : P.Val := fun p => ∀ k < n, s.val k (f k) p

theorem reg_pre (s : Seq P I) (f : ℕ → I) (n : ℕ) : Reg (s.pre f n) :=
  ⟨fun h l k hk => (s.reg _ _).mono (h k hk) l, fun h k hk => (s.reg _ _).dense fun q m =>
    let ⟨r, o, x⟩ := h q m; ⟨r, o, x k hk⟩⟩

/-- The initial segment of length `n`. -/
def seg (f : ℕ → I) (n : ℕ) : List I := List.ofFn fun k : Fin n => f k

/-- An `ω₁`-directed-closed poset adds no new `ω`-sequences. -/
theorem no_new (hP : P.DirectedClosed ℵ₁) (s : Seq P I) :
    P.Dense fun q => ∃ f : ℕ → I, s.eq (const f) q := by
  intro p
  obtain ⟨q, m, h⟩ := hP.inter_dense (ι := ULift.{u} ℕ)
    (by simp) (fun n q => ∃ i, s.val n.down i q) (fun n => s.dec n.down)
    (fun n _ _ ⟨i, x⟩ l => ⟨i, (s.reg _ _).mono x l⟩) p
  exact ⟨q, m, fun n => (h ⟨n⟩).choose, eq_of fun n i r o x =>
    s.disj n _ _ r ((s.reg _ _).mono (h ⟨n⟩).choose_spec o) x⟩

end Seq

/-! ## The Lévy collapse -/

/-- `Col(ω, <δ)`: finite partial functions `f` with `f(α, n) < α` for `α < δ`, ordered by
reverse inclusion. -/
def levy (δ : Ordinal.{u}) : Poset.{u} where
  C := {f : Finset ((δ.ToType × ℕ) × δ.ToType) // (∀ a ∈ f, a.2 < a.1.1) ∧
    ∀ a ∈ f, ∀ b ∈ f, a.1 = b.1 → a.2 = b.2}
  le f g := g.1 ⊆ f.1
  refl _ := Finset.Subset.refl _
  trans h k := Finset.Subset.trans k h

end

end ImOdLc.Forcing
