module

public import ImOdLc.Tower.Basic
public import ImOdLc.Forcing.Names

/-!
# Expanded structures and their Skolem hulls

Poveda's Notation 2.3 works with structures `(V_θ, ∈, ◁, ...)` carrying a well-ordering and
finitely many constants. We present such a structure by its Skolem operations, and show that
every set closed under them is an elementary substructure.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Tower

noncomputable section
open FirstOrder FirstOrder.Language Forcing

/-- Quantifier bodies of closed formulas. -/
abbrev Body := Σ n : ℕ, setLanguage.BoundedFormula Empty (n + 1)

instance cntBody : Countable (Σ n, setLanguage.BoundedFormula Empty n) := by
  have : Countable (Σ l, setLanguage.Functions l) := by
    change Countable (Σ _l : ℕ, Empty); infer_instance
  have : Countable setLanguage.Symbols := by
    change Countable ((Σ _l : ℕ, Empty) ⊕ (Σ l : ℕ, MemSymbol l))
    have : Subsingleton (Σ l : ℕ, MemSymbol l) := ⟨fun ⟨_, a⟩ ⟨_, b⟩ => by cases a; cases b; rfl⟩
    infer_instance
  infer_instance

instance : Countable Body := Function.Injective.countable
  (f := fun b : Body => (⟨b.1 + 1, b.2⟩ : Σ n, setLanguage.BoundedFormula Empty n))
  (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl)
instance : Encodable Body := Encodable.ofCountable _
instance : Nonempty Body := ⟨⟨0, .falsum⟩⟩

/-- The `c`-th body. -/
def body (c : ℕ) : Body := @Classical.epsilon _ _ fun b => Encodable.encode b = c


theorem body_code (b : Body) : body (Encodable.encode b) = b :=
  Encodable.encode_injective (@Classical.epsilon_spec Body (fun b' => Encodable.encode b' = Encodable.encode b) ⟨b, rfl⟩)

/-- Raw semantics in the model `M` for assignments of sets. -/
def Raw (M : ZFSet.{u}) {α : Type v} : {n : ℕ} → setLanguage.BoundedFormula α n →
    (α → ZFSet.{u}) → (Fin n → ZFSet.{u}) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t s, a, b => Sum.elim a b (termVar t) = Sum.elim a b (termVar s)
  | _, .rel R ts, a, b => match R with
    | .mem => Sum.elim a b (termVar (ts 0)) ∈ Sum.elim a b (termVar (ts 1))
  | _, .imp φ ψ, a, b => Raw M φ a b → Raw M ψ a b
  | _, .all φ, a, b => ∀ x ∈ M, Raw M φ a (Fin.snoc b x)

theorem tr_term {M : ZFSet.{u}} {α : Type v} {n : ℕ} (a : α → M) (b : Fin n → M)
    (t : setLanguage.Term (α ⊕ Fin n)) : (t.realize (Sum.elim a b)).1 =
      Sum.elim (Subtype.val ∘ a) (Subtype.val ∘ b) (termVar t) := by
  cases t with | var k => cases k <;> rfl | func f _ => exact Empty.elim f

theorem raw_iff {M : ZFSet.{u}} {α : Type v} {n : ℕ} (φ : setLanguage.BoundedFormula α n)
    (a : α → M) (b : Fin n → M) :
    φ.Realize a b ↔ Raw M φ (Subtype.val ∘ a) (Subtype.val ∘ b) := by
  induction φ with
  | falsum => rfl
  | equal t s => rw [Raw, ← tr_term, ← tr_term]; exact Subtype.ext_iff
  | rel R ts =>
    cases R; rw [Raw]; erw [← tr_term, ← tr_term]; rfl
  | imp φ ψ i j => rw [Raw]; exact imp_congr (i b) (j b)
  | all φ i =>
    rw [Raw]
    exact ⟨fun h x hx => by simpa [Fin.comp_snoc] using (i _).1 (h ⟨x, hx⟩),
      fun h x => (i _).2 (by simpa [Fin.comp_snoc] using h x.1 x.2)⟩


open Classical in
/-- Choose a witness for an existential statement in `M`. -/
def witness (M d : ZFSet.{u}) (P : ZFSet.{u} → Prop) : ZFSet.{u} :=
  if ∃ x ∈ M, P x then Classical.epsilon fun x => x ∈ M ∧ P x else d

theorem witness_mem {M d : ZFSet.{u}} (hd : d ∈ M) (P) : witness M d P ∈ M := by
  unfold witness; split_ifs with h
  · exact (@Classical.epsilon_spec _ (fun x => x ∈ M ∧ P x) h).1
  · exact hd

theorem witness_spec {M : ZFSet.{u}} (d) {P : ZFSet.{u} → Prop} (h : ∃ x ∈ M, P x) :
    witness M d P ∈ M ∧ P (witness M d P) := by
  rw [witness, ite_eq_left h]; exact @Classical.epsilon_spec _ (fun x => x ∈ M ∧ P x) h

/-- A chosen counterexample to a universal statement over `M`. -/
def counterex (M d : ZFSet.{u}) (B : Body) (l : List ZFSet.{u}) : ZFSet.{u} :=
  witness M d fun x => ¬ Raw M B.2 Empty.elim (Fin.snoc (fun i => l.getD i ∅) x)

/-- Skolem operations for the first-order structure `(M, ∈)`. -/
def skolem (M d : ZFSet.{u}) : Ops.{u} := fun c l => counterex M d (body c) l

/-- Tarski–Vaught test. -/
theorem raw_congr {M X : ZFSet.{u}} (hX : X ⊆ M)
    (tv : ∀ {n} (φ : setLanguage.BoundedFormula Empty (n + 1)) (b : Fin n → ZFSet.{u}),
      (∀ i, b i ∈ X) → (∃ x ∈ M, ¬ Raw M φ Empty.elim (Fin.snoc b x)) →
        ∃ x ∈ X, ¬ Raw M φ Empty.elim (Fin.snoc b x))
    {n} (φ : setLanguage.BoundedFormula Empty n) (b : Fin n → ZFSet.{u}) (hb : ∀ i, b i ∈ X) :
    Raw X φ Empty.elim b ↔ Raw M φ Empty.elim b := by
  induction φ with
  | falsum => simp only [Raw]
  | equal => simp only [Raw]
  | rel R ts => cases R; exact Iff.rfl
  | imp φ ψ i j => simp only [Raw]; rw [i b hb, j b hb]
  | all φ i =>
    simp only [Raw]
    have hs : ∀ x ∈ X, ∀ k, (Fin.snoc b x : Fin _ → ZFSet.{u}) k ∈ X := fun x hx k =>
      Fin.lastCases (by simpa) (fun k => by simpa using hb k) k
    constructor
    · intro h x hx; by_contra hn
      obtain ⟨y, hy, hn⟩ := tv φ b hb ⟨x, hx, hn⟩
      exact hn ((i _ (hs y hy)).1 (h y hy))
    · exact fun h x hx => (i _ (hs x hx)).2 (h x (hX hx))

/-- Sets closed under the Skolem operations are elementary substructures. -/
theorem elem_of_skolem {M X d : ZFSet.{u}} (hX : X ⊆ M) (hc : Cl (skolem M d) X) :
    IsElementarySubstructure X M := by
  refine ⟨hX, fun n φ a => ?_⟩
  have e : ∀ {N : ZFSet.{u}} (a : Fin n → N), φ.Realize a ↔
      Raw N (BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) φ) Empty.elim
        (Subtype.val ∘ a) := fun a => by
    rw [← Formula.realize_relabel_sumInr (v := Empty.elim), raw_iff,
      Subsingleton.elim (Subtype.val ∘ Empty.elim) Empty.elim]
  change φ.Realize _ ↔ φ.Realize _
  rw [e, e]
  refine (raw_congr hX ?_ _ _ fun i => (a i).2).symm
  intro m ψ b hb hex
  have hm := hc (Encodable.encode (⟨m, ψ⟩ : Body)) (List.ofFn b) (fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hb i)
  unfold skolem at hm; rw [body_code] at hm; unfold counterex at hm; dsimp only at hm
  have eb : (fun i : Fin m => (List.ofFn b).getD i ∅) = b := by
    funext i; simp [List.getD_eq_getElem?_getD]
  rw [eb] at hm
  exact ⟨_, hm, (witness_spec d hex).2⟩

end

end ImOdLc.Tower
