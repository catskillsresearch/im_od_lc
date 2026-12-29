module

public import ImOdLc.Forcing.Names

/-!
# The forcing theorem over a ground model of names

For a filter `G` that decides a stock of Boolean values, truth in the generic extension
agrees with forcing. The relativized form is the usual statement for a ground model whose
names form the set `D`; choosing the values that the forcing relation for `D` produces
gives the classical forcing theorem.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Forcing

noncomputable section

open Poset Name FirstOrder FirstOrder.Language

/-- A filter on a poset. -/
structure IsFilterOn (P : Poset.{u}) (G : P.C → Prop) : Prop where
  nonempty : ∃ p, G p
  /-- Genericity for principal conditions: meeting `{r | r ≤ t ∨ incompatible}` for each `t`. -/
  sep : ∀ {p t}, G p → inGen t p → G t
  up : ∀ {p q}, G q → P.le q p → G p
  dir : ∀ {p q}, G p → G q → ∃ r, G r ∧ P.le r p ∧ P.le r q

variable {P : Poset.{u}} {G : P.C → Prop}

/-- Some condition of `G` forces `b`. -/
def Decided (G : P.C → Prop) (b : P.Val) : Prop := ∃ p, G p ∧ b p

/-- `G` decides the value `b` in the positive or negative direction. -/
def Decides (G : P.C → Prop) (b : P.Val) : Prop := Decided G b ∨ Decided G (neg b)

/-- `G` witnesses existential quantification over the family `c`. -/
def Witnesses (G : P.C → Prop) {ι : Sort v} (c : ι → P.Val) : Prop :=
  Decided G (ex c) → ∃ i, Decided G (c i)

theorem Decided.both (hG : IsFilterOn P G) {a b : P.Val} (ha : Reg a) (hb : Reg b)
    (h : Decided G a) (k : Decided G b) : Decided G (conj a b) := by
  obtain ⟨p, hp, x⟩ := h; obtain ⟨q, hq, y⟩ := k; obtain ⟨r, hr, h1, h2⟩ := hG.dir hp hq
  exact ⟨r, hr, ha.mono x h1, hb.mono y h2⟩

theorem not_decided_of_neg (hG : IsFilterOn P G) {b : P.Val} (hb : Reg b) (h : Decided G b)
    (k : Decided G (neg b)) : False := by
  obtain ⟨r, _, x, y⟩ := h.both hG hb (Reg.neg' hb) k; exact y r (P.refl r) x

theorem decided_edge (hG : IsFilterOn P G) (c : Option P.C) :
    Decided G (edge c) ↔ ∀ t ∈ c, G t := by
  cases c with
  | none => exact ⟨fun _ _ h => by simp at h, fun _ => let ⟨p, hp⟩ := hG.nonempty; ⟨p, hp, trivial⟩⟩
  | some t =>
    exact ⟨fun ⟨p, hp, h⟩ t' ht' => (Option.some.inj ht') ▸ hG.sep hp h,
      fun h => ⟨t, h t rfl, inGen_self t⟩⟩

/-- A witness against inclusion: some child present below the condition that is forced out
of the other name. -/
def counter {ι κ : Type u} (c : ι → Option P.C) (d : κ → Option P.C) (E : ι → κ → P.Val)
    (i : ι) : P.Val := conj (edge (c i)) (neg (ex fun j => conj (edge (d j)) (E i j)))

theorem counter_of_neg {ι κ : Type u} {c : ι → Option P.C} {d : κ → Option P.C}
    {E : ι → κ → P.Val} {p : P.C} (h : neg (subVal c d E) p) : ex (counter c d E) p := by
  intro q hq
  have hn := h q hq
  simp only [subVal, all, imp, not_forall] at hn
  obtain ⟨i, r, hr, hc, hx⟩ := hn
  obtain ⟨s, hs, hneg⟩ := Reg.exists_neg (a := ex fun j => conj (edge (d j)) (E i j))
    (reg_reg _) hx
  exact ⟨s, P.trans hs hr, i, (reg_edge _).mono hc hs, hneg⟩

/-- The decisions and witnesses genericity supplies for atomic statements about names in
`D`. For a transitive model `M` computing the forcing relation these are among the dense
sets of `M`. -/
structure AtomicGeneric (G : P.C → Prop) (D : Set (Name P)) : Prop where
  closed : ∀ x ∈ D, ∀ i, x.el i ∈ D
  dec_eq : ∀ x ∈ D, ∀ y ∈ D, Decides G (eqVal x y)
  wit_sub : ∀ x ∈ D, ∀ y ∈ D,
    Witnesses G (fun j => conj (edge (y.cd j)) (eqVal x (y.el j)))
  wit_sub' : ∀ x ∈ D, ∀ y ∈ D,
    Witnesses G (fun i => conj (edge (x.cd i)) (eqVal (x.el i) y))
  wit_c : ∀ x ∈ D, ∀ y ∈ D, Witnesses G (Sum.elim (γ := P.Val)
    (counter x.cd y.cd fun i j => eqVal (x.el i) (y.el j))
      (counter y.cd x.cd fun j i => eqVal (x.el i) (y.el j)))

variable {D : Set (Name P)}

theorem counter_or {x y : Name P} {p : P.C} (h : neg (eqVal x y) p) :
    ex (Sum.elim (counter x.cd y.cd fun i j => eqVal (x.el i) (y.el j))
      (counter y.cd x.cd fun j i => eqVal (x.el i) (y.el j))) p := by
  intro q hq
  by_cases h1 : subVal x.cd y.cd (fun i j => eqVal (x.el i) (y.el j)) q
  · obtain ⟨r, hr, hn⟩ := (reg_sub y.cd x.cd fun j i => eqVal (x.el i) (y.el j)).exists_neg
      (p := q) fun h2 => h q hq ((eqVal_iff x y q).2 ⟨h1, h2⟩)
    obtain ⟨s, hs, j, hj⟩ := Reg.exists_of_ex (counter_of_neg hn)
    exact ⟨s, P.trans hs hr, Sum.inr j, hj⟩
  · obtain ⟨r, hr, hn⟩ := (reg_sub x.cd y.cd fun i j => eqVal (x.el i) (y.el j)).exists_neg h1
    obtain ⟨s, hs, i, hi⟩ := Reg.exists_of_ex (counter_of_neg hn)
    exact ⟨s, P.trans hs hr, Sum.inl i, hi⟩


/-- Forcing theorem for equality. -/
theorem eq_truth (hG : IsFilterOn P G) (hA : AtomicGeneric G D) (x : Name P) :
    x ∈ D → ∀ y ∈ D, (interp G x = interp G y ↔ Decided G (eqVal x y)) := by
  induction x with
  | mk ι f c ih =>
    intro hx y hy
    constructor
    · intro heq
      rcases hA.dec_eq _ hx y hy with h | ⟨p, hp, hn⟩
      · exact h
      exfalso
      obtain ⟨k, q, hq, hk⟩ := hA.wit_c _ hx y hy ⟨p, hp, counter_or hn⟩
      cases k with
      | inl i =>
        obtain ⟨hc, hn'⟩ := hk
        have hm : interp G (f i) ∈ interp G (mk ι f c) :=
          (mem_interp _ _ _).2 ⟨i, (decided_edge hG _).1 ⟨q, hq, hc⟩, rfl⟩
        rw [heq] at hm
        obtain ⟨j, hj, e⟩ := (mem_interp _ _ _).1 hm
        have d1 : Decided G (eqVal (f i) (y.el j)) := (ih i (hA.closed _ hx i) _ (hA.closed _ hy j)).1 e.symm
        obtain ⟨r, _, n1, g1⟩ := Decided.both hG (b := conj (edge (y.cd j)) (eqVal (f i) (y.el j)))
          (Reg.neg' (reg_reg _)) (reg_child _ _ _) ⟨q, hq, hn'⟩
          (Decided.both hG (reg_edge _) (reg_eq _ _) ((decided_edge hG _).2 hj) d1)
        exact n1 r (P.refl r) (ex_intro (fun j => reg_child _ _ _) j g1)
      | inr j =>
        obtain ⟨hc, hn'⟩ := hk
        have hm : interp G (y.el j) ∈ interp G y :=
          (mem_interp _ _ _).2 ⟨j, (decided_edge hG _).1 ⟨q, hq, hc⟩, rfl⟩
        rw [← heq] at hm
        obtain ⟨i, hi, e⟩ := (mem_interp _ _ _).1 hm
        have d1 : Decided G (eqVal (f i) (y.el j)) := (ih i (hA.closed _ hx i) _ (hA.closed _ hy j)).1 e
        obtain ⟨r, _, n1, g1⟩ := Decided.both hG (b := conj (edge (c i)) (eqVal (f i) (y.el j)))
          (Reg.neg' (reg_reg _)) (reg_child _ _ _) ⟨q, hq, hn'⟩
          (Decided.both hG (reg_edge _) (reg_eq _ _) ((decided_edge hG _).2 hi) d1)
        exact n1 r (P.refl r) (ex_intro (fun i => reg_child _ _ _) i g1)
    · intro h
      apply ZFSet.ext; intro z
      rw [mem_interp, mem_interp]; constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨r, hr, e1, e2⟩ := h.both hG (reg_eq _ _) (reg_edge _) ((decided_edge hG _).2 hi)
        have := ((eqVal_iff _ _ r).1 e1).1 i r (P.refl r) e2
        obtain ⟨j, s, hs, hj, e⟩ := hA.wit_sub _ (hA.closed _ hx i) y hy ⟨r, hr, this⟩
        exact ⟨j, (decided_edge hG _).1 ⟨s, hs, hj⟩,
          ((ih i (hA.closed _ hx i) _ (hA.closed _ hy j)).2 ⟨s, hs, e⟩).symm⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨r, hr, e1, e2⟩ := h.both hG (reg_eq _ _) (reg_edge _) ((decided_edge hG _).2 hj)
        have := ((eqVal_iff _ _ r).1 e1).2 j r (P.refl r) e2
        obtain ⟨i, s, hs, hi, e⟩ := hA.wit_sub' _ hx _ (hA.closed _ hy j) ⟨r, hr, this⟩
        exact ⟨i, (decided_edge hG _).1 ⟨s, hs, hi⟩,
          (ih i (hA.closed _ hx i) _ (hA.closed _ hy j)).2 ⟨s, hs, e⟩⟩

/-- Forcing theorem for membership. -/
theorem mem_truth (hG : IsFilterOn P G) (hA : AtomicGeneric G D) {x y : Name P}
    (hx : x ∈ D) (hy : y ∈ D) : interp G x ∈ interp G y ↔ Decided G (memVal x y) := by
  rw [mem_interp]; constructor
  · rintro ⟨j, hj, e⟩
    obtain ⟨r, hr, g⟩ := Decided.both hG (reg_edge _) (reg_eq _ _) ((decided_edge hG _).2 hj)
      ((eq_truth hG hA x hx _ (hA.closed _ hy j)).1 e.symm)
    exact ⟨r, hr, ex_intro (fun j => reg_child _ _ _) j g⟩
  · intro h
    obtain ⟨j, s, hs, hj, e⟩ := hA.wit_sub x hx y hy h
    exact ⟨j, (decided_edge hG _).1 ⟨s, hs, hj⟩,
      ((eq_truth hG hA x hx _ (hA.closed _ hy j)).2 ⟨s, hs, e⟩).symm⟩

/-- The value claiming that `x` is a counterexample to `∀ x, φ(x)`. -/
def cex (D : Set (Name P)) {α : Type v} {n : ℕ} (φ : setLanguage.BoundedFormula α (n + 1))
    (a : α → Name P) (b : Fin n → Name P) (x : D) : P.Val := neg (val D φ a (Fin.snoc b x.1))

/-- Genericity for the forcing relation of the names `D`: every compound value built from
names in `D` is decided, and counterexamples to false universal statements are found. -/
structure FullyGeneric {α : Type v} (G : P.C → Prop) (D : Set (Name P)) : Prop
    extends IsFilterOn P G, AtomicGeneric G D where
  dec : ∀ {n} (φ : setLanguage.BoundedFormula α n) (a : α → Name P) (b : Fin n → Name P),
    (∀ i, a i ∈ D) → (∀ i, b i ∈ D) → Decides G (val D φ a b)
  wit : ∀ {n} (φ : setLanguage.BoundedFormula α (n + 1)) (a : α → Name P) (b : Fin n → Name P),
    (∀ i, a i ∈ D) → (∀ i, b i ∈ D) → Witnesses G (cex D φ a b)

/-- The generic extension determined by the names `D` and the filter `G`. -/
def extension (G : P.C → Prop) (D : Set (Name P)) : ZFClass.{u} := {z | ∃ x ∈ D, interp G x = z}

/-- The element of the extension named by `x`. -/
def inExt (G : P.C → Prop) {x : Name P} (hx : x ∈ D) : ↥(extension G D) := ⟨interp G x, x, hx, rfl⟩

theorem snoc_mem {n : ℕ} {b : Fin n → Name P} (hb : ∀ i, b i ∈ D) {x : Name P} (hx : x ∈ D) :
    ∀ i : Fin (n + 1), (Fin.snoc b x : Fin (n + 1) → Name P) i ∈ D :=
  fun i => Fin.lastCases (by simpa using hx) (fun i => by simpa using hb i) i

/-- **The forcing theorem**: a formula holds in the extension `M[G]` exactly when some
condition in `G` forces it. -/
theorem forcing_theorem {α : Type v} (hG : FullyGeneric (α := α) G D) {n : ℕ}
    (φ : setLanguage.BoundedFormula α n) (a : α → Name P) (b : Fin n → Name P)
    (ha : ∀ i, a i ∈ D) (hb : ∀ i, b i ∈ D) :
    φ.Realize (M := ↥(extension G D)) (fun i => inExt G (ha i))
      (fun i => inExt G (hb i)) ↔ Decided G (val D φ a b) := by
  induction φ with
  | falsum => exact ⟨False.elim, fun ⟨_, _, h⟩ => False.elim h⟩
  | equal t u =>
    cases t with | func f _ => exact Empty.elim f | var k₁ =>
    cases u with | func f _ => exact Empty.elim f | var k₂ =>
    have m : ∀ k, Sum.elim a b k ∈ D := fun k => by cases k with | inl i => exact ha i | inr i => exact hb i
    simp only [val, termVar, BoundedFormula.Realize]
    rw [← eq_truth hG.toIsFilterOn hG.toAtomicGeneric _ (m k₁) _ (m k₂), Subtype.ext_iff]
    cases k₁ <;> cases k₂ <;> rfl
  | rel R ts =>
    cases R
    have m : ∀ k, Sum.elim a b k ∈ D := fun k => by cases k with | inl i => exact ha i | inr i => exact hb i
    simp only [val]
    rw [← mem_truth hG.toIsFilterOn hG.toAtomicGeneric (m (termVar (ts 0))) (m (termVar (ts 1)))]
    have key : ∀ t : setLanguage.Term (α ⊕ Fin _), (t.realize (M := ↥(extension G D))
        (Sum.elim (fun i => inExt G (ha i))
        fun i => inExt G (hb i))).1 = interp G (Sum.elim a b (termVar t)) := by
      intro t; cases t with
      | var k => cases k <;> rfl
      | func f _ => exact Empty.elim f
    rw [← key, ← key]; rfl
  | imp φ ψ i1 i2 =>
    have r1 := reg_val D φ a b; have r2 := reg_val D ψ a b
    rw [BoundedFormula.realize_imp, i1 b hb, i2 b hb]; simp only [val]; constructor
    · intro h
      rcases hG.dec φ a b ha hb with d | ⟨q, hq, hn⟩
      · obtain ⟨q, hq, d2⟩ := h d; exact ⟨q, hq, fun r hr _ => r2.mono d2 hr⟩
      · exact ⟨q, hq, fun r hr d1 => (hn r hr d1).elim⟩
    · exact fun d d1 => let ⟨r, hr, x, y⟩ := d1.both hG.toIsFilterOn r1 (Reg.imp' r1 r2) d
        ⟨r, hr, y r (P.refl r) x⟩
  | all φ ih =>
    rw [BoundedFormula.realize_all]; simp only [val]
    have tr : ∀ x : D, φ.Realize (M := ↥(extension G D)) (fun i => inExt G (ha i))
        (Fin.snoc (fun i => inExt G (hb i)) (inExt G x.2)) ↔
        Decided G (val D φ a (Fin.snoc b x.1)) := fun x => by
      rw [← ih _ (snoc_mem hb x.2)]
      have : (Fin.snoc (fun i => (inExt G (hb i)))
          (inExt G x.2) : Fin _ → ↥(extension G D)) = fun i =>
          inExt G (snoc_mem hb x.2 i) := by
        funext i; apply Subtype.ext
        exact Fin.lastCases (by simp [inExt]) (fun j => by simp [inExt]) i
      rw [this]
    constructor
    · intro h
      rcases hG.dec (.all φ) a b ha hb with d | ⟨q, hq, hn⟩
      · exact d
      exfalso
      rw [val] at hn
      obtain ⟨x, d⟩ := hG.wit φ a b ha hb ⟨q, hq, fun r hr => by
        obtain ⟨x, hx⟩ := not_forall.1 (hn r hr)
        obtain ⟨s, hs, hx'⟩ := (reg_val D φ a _).exists_neg hx
        exact ⟨s, hs, x, hx'⟩⟩
      exact not_decided_of_neg hG.toIsFilterOn (reg_val _ _ _ _) ((tr x).1 (h _)) d
    · rintro ⟨q, hq, d⟩ ⟨_, x, hx, rfl⟩
      exact (tr ⟨x, hx⟩).2 ⟨q, hq, d ⟨x, hx⟩⟩


/-- The Rasiowa–Sikorski lemma: generic filters for countably many dense sets exist. -/
theorem rasiowa_sikorski (E : ℕ → P.C → Prop) (hE : ∀ n, P.Dense (E n)) (p : P.C) :
    ∃ G : P.C → Prop, G p ∧ (∀ {p q}, G q → P.le q p → G p) ∧
      (∀ {p q}, G p → G q → ∃ r, G r ∧ P.le r p ∧ P.le r q) ∧ ∀ n, ∃ q, G q ∧ E n q := by
  let s : ℕ → P.C := fun n => Nat.rec p (fun k c => (hE k c).choose) n
  have st : ∀ n, P.le (s (n + 1)) (s n) := fun n => (hE n (s n)).choose_spec.1
  have mono : ∀ m n, m ≤ n → P.le (s n) (s m) := fun m n h => by
    induction h with | refl => exact P.refl _ | step _ ih => exact P.trans (st _) ih
  exact ⟨fun q => ∃ n, P.le (s n) q, ⟨0, P.refl p⟩, fun ⟨n, h⟩ h' => ⟨n, P.trans h h'⟩,
    fun ⟨m, h⟩ ⟨n, h'⟩ => ⟨s (max m n), ⟨_, P.refl _⟩, P.trans (mono _ _ (le_max_left _ _)) h,
      P.trans (mono _ _ (le_max_right _ _)) h'⟩,
    fun n => ⟨s (n + 1), ⟨n + 1, P.refl _⟩, (hE n (s n)).choose_spec.2⟩⟩


end

end ImOdLc.Forcing
