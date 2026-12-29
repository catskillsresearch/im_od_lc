module

public import ImOdLc.LargeCardinals
public import ImOdLc.Mostowski

/-!
# Forcing posets and the weak forcing calculus

Semantics (see `sources/DEPENDENCIES.md`, "Semantics for forcing over V"). Since no
nontrivial generic filter over the actual universe exists as a `ZFSet`, statements of Poveda
(2026) of the form "for every generic filter" or "`1 ⊩ φ`" are read literally through the
internal weak forcing relation over `V`, which is how Poveda himself unpacks `□_κ` at the
start of Section 2.

A Boolean value of the regular-open completion of a poset is stored as a predicate on
conditions, and `(b p)` means "`p` forces `b`". All combinators produce regular (downward
closed and densely determined) predicates.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Forcing

/-- A forcing poset: a preorder on a small type of conditions, with `le q p` meaning that
`q` is stronger than `p`. A largest condition is not required (the stationary tower has
none); "`1 ⊩ φ`" is read as "every condition forces `φ`". -/
structure Poset where
  /-- The conditions. -/
  C : Type u
  /-- `le q p`: the condition `q` extends `p`. -/
  le : C → C → Prop
  refl : ∀ p, le p p
  trans : ∀ {p q r}, le p q → le q r → le p r

namespace Poset
variable (P : Poset.{u})

/-- Compatibility of two conditions. -/
def Compat (p q : P.C) : Prop := ∃ r, P.le r p ∧ P.le r q

/-- `D` is dense below `p`. -/
def DenseBelow (p : P.C) (D : P.C → Prop) : Prop := ∀ q, P.le q p → ∃ r, P.le r q ∧ D r

/-- `D` is dense in `P`. -/
def Dense (D : P.C → Prop) : Prop := ∀ p, ∃ q, P.le q p ∧ D q

/-- `D` is open (downward closed). -/
def IsOpen (D : P.C → Prop) : Prop := ∀ p q, D p → P.le q p → D q

/-- `A` is a maximal antichain. -/
def MaxAntichain (A : Set P.C) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ P.Compat p q) ∧ ∀ p, ∃ q ∈ A, P.Compat p q

/-- A set of conditions is directed (in the downward direction of forcing). -/
def Directed (D : Set P.C) : Prop := ∀ p ∈ D, ∀ q ∈ D, ∃ r ∈ D, P.le r p ∧ P.le r q

/-- κ-directed closure, as used in Section 2 and Lemma 2.7 of Poveda: every nonempty
directed set of fewer than κ many conditions has a lower bound. -/
def DirectedClosed (κ : Cardinal.{u}) : Prop :=
  ∀ D : Set P.C, D.Nonempty → #D < κ → P.Directed D → ∃ q, ∀ p ∈ D, P.le q p

theorem DirectedClosed.mono {κ μ : Cardinal.{u}} (h : P.DirectedClosed μ) (hle : κ ≤ μ) :
    P.DirectedClosed κ := fun D hne hD hd => h D hne (hD.trans_le hle) hd

/-! ## Boolean values -/

/-- A property of conditions, read as "`p` forces the property". -/
abbrev Val := P.C → Prop

variable {P}

/-- Regular values: the elements of the regular-open completion of `P`. -/
structure Reg (b : P.Val) : Prop where
  mono : ∀ {p q}, b p → P.le q p → b q
  dense : ∀ {p}, P.DenseBelow p b → b p

/-- The regularization of an arbitrary property of conditions. -/
def reg (b : P.Val) : P.Val := fun p => P.DenseBelow p b

theorem reg_reg (b : P.Val) : Reg (P := P) (reg b) :=
  ⟨fun h hqp r hrq => h r (P.trans hrq hqp), fun h q hqp => by
    obtain ⟨r, hrq, hr⟩ := h q hqp
    obtain ⟨s, hsr, hs⟩ := hr r (P.refl r)
    exact ⟨s, P.trans hsr hrq, hs⟩⟩

/-- "`1 ⊩ b`": every condition forces `b`. -/
def Valid (b : P.Val) : Prop := ∀ p, b p

/-- Boolean top and bottom, from a ground proposition. -/
def ofProp (φ : Prop) : P.Val := fun _ => φ

/-- Conjunction. -/
def conj (a b : P.Val) : P.Val := fun p => a p ∧ b p

/-- Implication. -/
def imp (a b : P.Val) : P.Val := fun p => ∀ q, P.le q p → a q → b q

/-- Negation. -/
def neg (a : P.Val) : P.Val := fun p => ∀ q, P.le q p → ¬ a q

/-- Disjunction. -/
def disj (a b : P.Val) : P.Val := reg fun p => a p ∨ b p

/-- Universal quantification over a family. -/
def all {ι : Sort v} (a : ι → P.Val) : P.Val := fun p => ∀ i, a i p

/-- Existential quantification over a family. -/
def ex {ι : Sort v} (a : ι → P.Val) : P.Val := reg fun p => ∃ i, a i p

/-- The value of a ground-model condition belonging to the generic filter. -/
def inGen (r : P.C) : P.Val := reg fun q => P.le q r

namespace Reg
variable {a b : P.Val}

theorem ofProp' (φ : Prop) : Reg (P := P) (ofProp φ) :=
  ⟨fun h _ => h, fun {p} h => (h p (P.refl p)).choose_spec.2⟩

theorem conj' (ha : Reg a) (hb : Reg b) : Reg (conj a b) :=
  ⟨fun h hq => ⟨ha.mono h.1 hq, hb.mono h.2 hq⟩, fun h =>
    ⟨ha.dense fun q hq => let ⟨r, hr, x⟩ := h q hq; ⟨r, hr, x.1⟩,
     hb.dense fun q hq => let ⟨r, hr, x⟩ := h q hq; ⟨r, hr, x.2⟩⟩⟩

theorem imp' (ha : Reg a) (hb : Reg b) : Reg (imp a b) :=
  ⟨fun h hq r hr => h r (P.trans hr hq), fun h q hq x => hb.dense fun r hr => by
    obtain ⟨s, hs, y⟩ := h r (P.trans hr hq)
    exact ⟨s, hs, y s (P.refl s) (ha.mono x (P.trans hs hr))⟩⟩

theorem neg' (ha : Reg a) : Reg (neg a) :=
  ⟨fun h hq r hr => h r (P.trans hr hq), fun h q hq x => by
    obtain ⟨s, hs, y⟩ := h q hq
    exact y s (P.refl s) (ha.mono x hs)⟩

theorem all' {ι : Sort v} {c : ι → P.Val} (hc : ∀ i, Reg (c i)) : Reg (all c) :=
  ⟨fun h hq i => (hc i).mono (h i) hq, fun h i => (hc i).dense fun q hq => by
    obtain ⟨r, hr, x⟩ := h q hq; exact ⟨r, hr, x i⟩⟩

/-- A regular value that fails at `p` is densely refuted somewhere below `p`. -/
theorem exists_neg (ha : Reg a) {p : P.C} (h : ¬ a p) : ∃ q, P.le q p ∧ neg a q := by
  by_contra hc
  refine h (ha.dense fun q hq => ?_)
  by_contra hd
  exact hc ⟨q, hq, fun r hr x => hd ⟨r, hr, x⟩⟩

theorem exists_of_ex {ι : Sort v} {c : ι → P.Val} {p : P.C} (h : ex c p) :
    ∃ q, P.le q p ∧ ∃ i, c i q := h p (P.refl p)

end Reg

theorem ex_intro {ι : Sort v} {c : ι → P.Val} (hc : ∀ i, Reg (c i)) (i : ι) {p : P.C}
    (h : c i p) : ex c p := fun q hq => ⟨q, P.refl q, i, (hc i).mono h hq⟩

theorem disj_left {a b : P.Val} (ha : Reg a) {p : P.C} (h : a p) : disj a b p :=
  fun q hq => ⟨q, P.refl q, Or.inl (ha.mono h hq)⟩

theorem disj_right {a b : P.Val} (hb : Reg b) {p : P.C} (h : b p) : disj a b p :=
  fun q hq => ⟨q, P.refl q, Or.inr (hb.mono h hq)⟩

theorem inGen_self (r : P.C) : inGen r r := fun q hq => ⟨q, P.refl q, hq⟩

/-- Case distinction inside a density argument. -/
theorem ex_elim {ι : Sort v} {c : ι → P.Val} {b : P.Val} (hb : Reg b) {p : P.C}
    (h : ex c p) (k : ∀ q, P.le q p → ∀ i, c i q → b q) : b p :=
  hb.dense fun q hq => by
    obtain ⟨r, hr, i, hi⟩ := h q hq
    exact ⟨r, hr, k r (P.trans hr hq) i hi⟩

/-- A decision lemma. -/
theorem decide_dense (a : P.Val) (ha : Reg a) : P.Dense fun q => a q ∨ neg a q := fun p => by
  by_cases h : a p
  · exact ⟨p, P.refl p, Or.inl h⟩
  · obtain ⟨q, hq, hn⟩ := ha.exists_neg h; exact ⟨q, hq, Or.inr hn⟩

/-! ## Maximal antichains below a condition -/

variable (P) in
/-- Every dense-below set contains a maximal antichain of conditions below `p` meeting it. -/
theorem exists_maxAntichain_below {p : P.C} {D : P.C → Prop} (hD : P.DenseBelow p D) :
    ∃ A : Set P.C, (∀ a ∈ A, P.le a p ∧ D a) ∧
      (∀ a ∈ A, ∀ b ∈ A, P.Compat a b → a = b) ∧ ∀ q, P.le q p → ∃ a ∈ A, P.Compat q a := by
  let S : Set (Set P.C) := {A | (∀ a ∈ A, P.le a p ∧ D a) ∧
    ∀ a ∈ A, ∀ b ∈ A, P.Compat a b → a = b}
  obtain ⟨A, hA⟩ := zorn_subset S (fun c hc hch => ⟨⋃₀ c, ⟨fun a ⟨B, hB, ha⟩ => (hc hB).1 a ha,
    fun a ⟨B, hB, ha⟩ b ⟨C, hC, hb⟩ hab => by
      rcases hch.total hB hC with h | h
      · exact (hc hC).2 a (h ha) b hb hab
      · exact (hc hB).2 a ha b (h hb) hab⟩, fun B hB => Set.subset_sUnion_of_mem hB⟩)
  refine ⟨A, hA.1.1, hA.1.2, fun q hq => ?_⟩
  by_contra hc
  obtain ⟨r, hr, hrD⟩ := hD q hq
  have hnc : ∀ a ∈ A, ¬ P.Compat a r := fun a ha ⟨s, h1, h2⟩ => hc ⟨a, ha, s, P.trans h2 hr, h1⟩
  have hins : insert r A ∈ S := ⟨fun a ha => (Set.mem_insert_iff.1 ha).elim
      (fun e => e ▸ ⟨P.trans hr hq, hrD⟩) (hA.1.1 a), fun a ha b hb ⟨s, h1, h2⟩ => by
    rcases Set.mem_insert_iff.1 ha with ea | ha
    · rcases Set.mem_insert_iff.1 hb with eb | hb
      · exact ea.trans eb.symm
      · exact (hnc b hb ⟨s, h2, ea ▸ h1⟩).elim
    · rcases Set.mem_insert_iff.1 hb with eb | hb
      · exact (hnc a ha ⟨s, h1, eb ▸ h2⟩).elim
      · exact hA.1.2 a ha b hb ⟨s, h1, h2⟩⟩
  have : r ∈ A := hA.2 hins (Set.subset_insert r A) (Set.mem_insert r A)
  exact hnc r this ⟨r, P.refl r, P.refl r⟩

/-- A global maximal antichain refining the open set of conditions deciding something. -/
theorem reg_of_antichain {a : P.Val} (ha : Reg a) {p : P.C} {A : Set P.C}
    (hmax : ∀ q, P.le q p → ∃ c ∈ A, P.Compat q c) (hA : ∀ c ∈ A, a c) : a p :=
  ha.dense fun q hq => by
    obtain ⟨c, hc, s, h1, h2⟩ := hmax q hq
    exact ⟨s, h1, ha.mono (hA c hc) h2⟩

/-! ## Deciding many statements at once -/

open Classical in
/-- A lower bound of a nonempty family of conditions, or `p` for the empty family. -/
noncomputable def lowerBound (p : P.C) (T : Set P.C) : P.C :=
  @Classical.epsilon P.C ⟨p⟩ fun b => b = p ∧ ¬ T.Nonempty ∨ T.Nonempty ∧ ∀ s ∈ T, P.le b s

open Classical in
/-- One step of a transfinite construction deciding a sequence of dense sets. -/
noncomputable def decideStep (p : P.C) (D : P.C → Prop) (T : Set P.C) : P.C :=
  @Classical.epsilon P.C ⟨p⟩ fun c => P.le c (lowerBound p T) ∧ D c

theorem lowerBound_spec {κ : Cardinal.{u}} (hP : P.DirectedClosed κ) (p : P.C)
    {ι : Type u} (hι : #ι < κ) (g : ι → P.C) (hg : ∀ i, P.le (g i) p)
    (hch : ∀ i j, P.le (g i) (g j) ∨ P.le (g j) (g i)) :
    P.le (lowerBound p (Set.range g)) p ∧ ∀ i, P.le (lowerBound p (Set.range g)) (g i) := by
  let Q : P.C → Prop := fun b =>
    b = p ∧ ¬ (Set.range g).Nonempty ∨ (Set.range g).Nonempty ∧ ∀ s ∈ Set.range g, P.le b s
  have hex : ∃ b, Q b := by
    by_cases hne : (Set.range g).Nonempty
    · obtain ⟨b, hb⟩ := hP _ hne (Cardinal.mk_range_le.trans_lt hι) (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        rcases hch i j with h | h
        · exact ⟨g i, ⟨i, rfl⟩, P.refl _, h⟩
        · exact ⟨g j, ⟨j, rfl⟩, h, P.refl _⟩)
      exact ⟨b, Or.inr ⟨hne, hb⟩⟩
    · exact ⟨p, Or.inl ⟨rfl, hne⟩⟩
  have hs : Q (lowerBound p (Set.range g)) := Classical.epsilon_spec hex
  rcases hs with ⟨e, hn⟩ | ⟨⟨_, i, rfl⟩, hb⟩
  · exact ⟨by rw [e]; exact P.refl p, fun i => (hn ⟨_, i, rfl⟩).elim⟩
  · exact ⟨P.trans (hb _ ⟨i, rfl⟩) (hg i), fun j => hb _ ⟨j, rfl⟩⟩

/-- In a κ-directed-closed poset, fewer than κ many dense open sets have dense intersection.
This is the standard reason why such posets add no short sequences. -/
theorem DirectedClosed.inter_dense {κ : Cardinal.{u}} (hP : P.DirectedClosed κ)
    {ι : Type u} (hι : #ι < κ) (D : ι → P.C → Prop)
    (hD : ∀ i, P.Dense (D i)) (hO : ∀ i, P.IsOpen (D i)) : P.Dense fun q => ∀ i, D i q := by
  intro p
  let W : ι → ι → Prop := WellOrderingRel
  have wf : WellFounded W := WellOrderingRel.isWellOrder.wf
  let step : ∀ i : ι, (∀ j, W j i → P.C) → P.C := fun i prev =>
    decideStep p (D i) (Set.range fun j : {j // W j i} => prev j.1 j.2)
  let F : ι → P.C := wf.fix step
  have cmp : ∀ i j, W i j ∨ i = j ∨ W j i := fun i j => Std.Trichotomous.rel_or_eq_or_rel_swap (r := W)
  let G : ι → Prop := fun i => P.le (F i) p ∧ D i (F i) ∧ ∀ j, W j i → P.le (F i) (F j)
  have good : ∀ i, G i := by
    intro i
    induction i using wf.induction with
    | _ i ih =>
      let g : {j // W j i} → P.C := fun j => F j.1
      obtain ⟨hb1, hb2⟩ := lowerBound_spec hP p ((Cardinal.mk_subtype_le _).trans_lt hι) g
        (fun j => (ih j.1 j.2).1) (fun j k => by
          rcases cmp j.1 k.1 with h | h | h
          · exact Or.inr ((ih k.1 k.2).2.2 _ h)
          · exact Or.inl (by simp only [g, h]; exact P.refl _)
          · exact Or.inl ((ih j.1 j.2).2.2 _ h))
      have e : F i = decideStep p (D i) (Set.range g) := WellFounded.fix_eq wf step i
      obtain ⟨c, hc⟩ := hD i (lowerBound p (Set.range g))
      have hs : P.le (decideStep p (D i) (Set.range g)) (lowerBound p (Set.range g)) ∧
          D i (decideStep p (D i) (Set.range g)) :=
        @Classical.epsilon_spec P.C (fun c => P.le c (lowerBound p (Set.range g)) ∧ D i c) ⟨c, hc⟩
      rw [← e] at hs
      exact ⟨P.trans hs.1 hb1, hs.2, fun j hj => P.trans hs.1 (hb2 ⟨j, hj⟩)⟩
  obtain ⟨hb0, hb⟩ := lowerBound_spec hP p hι F (fun i => (good i).1) (fun i j => by
    rcases cmp i j with h | h | h
    · exact Or.inr ((good j).2.2 _ h)
    · subst h; exact Or.inl (P.refl _)
    · exact Or.inl ((good i).2.2 _ h))
  exact ⟨_, hb0, fun i => hO i _ _ (good i).2.1 (hb i)⟩

end Poset
end ImOdLc.Forcing
