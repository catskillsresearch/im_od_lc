module

public import ImOdLc.Forcing.Basic

/-!
# Forcing names, the forcing relation and the forcing theorem

Names live over the actual universe `V = ZFSet`. The relation `Forces p φ` is the standard
internal weak forcing relation. The forcing theorem is proved for transitive ground models
`M` and `M`-generic filters: satisfaction in `M[G]` is equivalent to being forced by a
condition of `G`. For forcing over `V` itself no generic is postulated and only the relation
`Forces` is used.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Forcing

noncomputable section

open Poset FirstOrder FirstOrder.Language

/-- A forcing name: an indexed family of pairs (name, condition);
`none` attaches the subname unconditionally, as in canonical names. -/
inductive Name (P : Poset.{u}) : Type (u + 1)
  | mk (ι : Type u) (sub : ι → Name P) (cond : ι → Option P.C)
namespace Name
variable {P : Poset.{u}}

/-- The index type of a name. -/
def I : Name P → Type u | mk ι _ _ => ι
/-- The `i`-th subname. -/
def el : (x : Name P) → x.I → Name P | mk _ f _ => f
/-- The condition attached to the `i`-th subname. -/
def cd : (x : Name P) → x.I → Option P.C | mk _ _ c => c

/-- The canonical (check) name of a ground-model set. -/
def check (x : ZFSet.{u}) : Name P :=
  mk (Shrink x) (fun i => have := ((equivShrink x).symm i).2; check ((equivShrink x).symm i).1)
    (fun _ => none)
termination_by x

/-- The interpretation of a name by a set of conditions. -/
def interp (G : P.C → Prop) : Name P → ZFSet.{u}
  | mk _ f c => ZFSet.range fun i : {i // ∀ t ∈ c i, G t} => interp G (f i.1)

theorem mem_interp (G : P.C → Prop) (x : Name P) (z : ZFSet.{u}) :
    z ∈ x.interp G ↔ ∃ i, (∀ t ∈ x.cd i, G t) ∧ (x.el i).interp G = z := by
  cases x
  simp only [interp, ZFSet.mem_range]
  exact ⟨fun ⟨i, h⟩ => ⟨i.1, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

/-- The value of an edge of a name; `none` is unconditional. -/
def edge : Option P.C → P.Val
  | none => ofProp True
  | some t => inGen t

theorem reg_edge : ∀ c : Option P.C, Reg (edge c)
  | none => Reg.ofProp' _
  | some _ => reg_reg _

/-- One direction of forced equality, given the equality values of the children. -/
def subVal {ι κ : Type u} (c : ι → Option P.C) (d : κ → Option P.C) (E : ι → κ → P.Val) : P.Val :=
  all fun i => imp (edge (c i)) (ex fun j => conj (edge (d j)) (E i j))

/-- The value of equality between two names. -/
def eqVal : Name P → Name P → P.Val
  | mk _ f c, mk _ g d =>
    conj (subVal c d fun i j => eqVal (f i) (g j)) (subVal d c fun j i => eqVal (f i) (g j))

/-- The value of membership between two names. -/
def memVal (x y : Name P) : P.Val := ex fun j => conj (edge (y.cd j)) (eqVal x (y.el j))


theorem reg_sub {ι κ : Type u} (c : ι → Option P.C) (d : κ → Option P.C) (E : ι → κ → P.Val) :
    Reg (subVal c d E) := Reg.all' fun i => Reg.imp' (reg_edge (c i)) (reg_reg _)

theorem reg_eq (x y : Name P) : Reg (eqVal x y) := by
  cases x; cases y; rw [eqVal]; exact Reg.conj' (reg_sub _ _ _) (reg_sub _ _ _)

theorem reg_mem (x y : Name P) : Reg (memVal x y) := reg_reg _

theorem reg_child (c : Option P.C) (x y : Name P) : Reg (conj (edge c) (eqVal x y)) :=
  Reg.conj' (reg_edge c) (reg_eq x y)



theorem eqVal_iff (x y : Name P) (p : P.C) : eqVal x y p ↔
    subVal x.cd y.cd (fun i j => eqVal (x.el i) (y.el j)) p ∧
    subVal y.cd x.cd (fun j i => eqVal (x.el i) (y.el j)) p := by
  cases x; cases y; rw [eqVal]; rfl

/-- Relating children pairwise gives forced equality. -/
theorem eq_intro {x y : Name P} {p : P.C}
    (h1 : ∀ i q, P.le q p → edge (x.cd i) q → memVal (x.el i) y q)
    (h2 : ∀ j q, P.le q p → edge (y.cd j) q → ex (fun i => conj (edge (x.cd i))
      (eqVal (x.el i) (y.el j))) q) : eqVal x y p := (eqVal_iff x y p).2 ⟨h1, h2⟩

theorem eq_refl (x : Name P) (p : P.C) : eqVal x x p := by
  induction x generalizing p with
  | mk ι f c ih =>
    have s : subVal c c (fun i j => eqVal (f i) (f j)) p :=
      fun i q _ hq => ex_intro (fun j => reg_child _ _ _) i ⟨hq, ih i q⟩
    rw [eqVal]; exact ⟨s, fun i q _ hq => ex_intro (fun j => reg_child _ _ _) i ⟨hq, ih i q⟩⟩

/-- Transporting an inclusion along a map on equality values. -/
theorem sub_map {ι κ : Type u} {c : ι → Option P.C} {d : κ → Option P.C} {E E' : ι → κ → P.Val}
    (hE : ∀ i j q, E i j q → E' i j q) {p : P.C} (h : subVal c d E p) : subVal c d E' p :=
  fun i q hq hc r hr => let ⟨s, hs, j, h1, h2⟩ := h i q hq hc r hr; ⟨s, hs, j, h1, hE i j s h2⟩

theorem eq_symm (x : Name P) : ∀ (y : Name P) {p : P.C}, eqVal x y p → eqVal y x p := by
  induction x with
  | mk ι f c ih =>
    intro y p h
    cases y with
    | mk κ g d =>
      rw [eqVal] at h ⊢
      exact ⟨sub_map (fun j i _ => ih i (g j)) h.2, sub_map (fun i j _ => ih i (g j)) h.1⟩

/-- Composing one-sided inclusions. -/
theorem sub_trans {ι κ μ : Type u} {c : ι → Option P.C} {d : κ → Option P.C} {e : μ → Option P.C}
    {E : ι → κ → P.Val} {E2 : κ → μ → P.Val} {E3 : ι → μ → P.Val}
    (rE : ∀ i j, Reg (E i j)) (r3 : ∀ i k, Reg (E3 i k))
    (tr : ∀ i j k q, E i j q → E2 j k q → E3 i k q) {p : P.C}
    (h : subVal c d E p) (h2 : subVal d e E2 p) : subVal c e E3 p := by
  intro i q hq hc
  refine ex_elim (b := ex fun k => conj (edge (e k)) (E3 i k)) (reg_reg _) (h i q hq hc) ?_
  rintro r hr j ⟨hd, hij⟩
  refine ex_elim (b := ex fun k => conj (edge (e k)) (E3 i k)) (reg_reg _)
    (h2 j r (P.trans hr hq) hd) ?_
  rintro s hs k ⟨he, hjk⟩
  exact ex_intro (c := fun k => conj (edge (e k)) (E3 i k))
    (fun k => Reg.conj' (reg_edge _) (r3 i k)) k ⟨he, tr i j k s ((rE i j).mono hij hs) hjk⟩

theorem eq_trans (x : Name P) : ∀ (y z : Name P) {p : P.C}, eqVal x y p → eqVal y z p →
    eqVal x z p := by
  induction x with
  | mk ι f c ih =>
    intro y z p h h2
    obtain ⟨a1, a2⟩ := (eqVal_iff _ y p).1 h
    obtain ⟨b1, b2⟩ := (eqVal_iff y z p).1 h2
    refine (eqVal_iff (mk ι f c) z p).2 ⟨?_, ?_⟩
    · exact sub_trans (E := fun i j => eqVal (f i) (y.el j))
        (E2 := fun j k => eqVal (y.el j) (z.el k)) (E3 := fun i k => eqVal (f i) (z.el k))
        (fun _ _ => reg_eq _ _) (fun _ _ => reg_eq _ _) (fun i _ _ _ => ih i _ _) a1 b1
    · exact sub_trans (E := fun k j => eqVal (y.el j) (z.el k))
        (E2 := fun j i => eqVal (f i) (y.el j)) (E3 := fun k i => eqVal (f i) (z.el k))
        (fun _ _ => reg_eq _ _) (fun _ _ => reg_eq _ _) (fun _ _ i _ u1 u2 => ih i _ _ u2 u1) b2 a2

theorem mem_congr_left {x x' y : Name P} {p : P.C} (e : eqVal x x' p) (h : memVal x y p) :
    memVal x' y p :=
  ex_elim (reg_mem _ _) h fun _q hq j ⟨hc, e'⟩ =>
    ex_intro (fun j => reg_child (y.cd j) x' (y.el j)) j
      ⟨hc, eq_trans _ _ _ (eq_symm _ _ ((reg_eq _ _).mono e hq)) e'⟩

theorem mem_congr_right {x y y' : Name P} {p : P.C} (e : eqVal y y' p) (h : memVal x y p) :
    memVal x y' p :=
  ex_elim (reg_mem _ _) h fun q hq j ⟨hc, e'⟩ =>
    ex_elim (reg_mem _ _) (((eqVal_iff y y' p).1 e).1 j q hq hc) fun _r hr k ⟨hd, e''⟩ =>
      ex_intro (fun k => reg_child (y'.cd k) x (y'.el k)) k
        ⟨hd, eq_trans _ _ _ ((reg_eq _ _).mono e' hr) e''⟩

end Name

open Name
variable {P : Poset.{u}}

/-! ## Canonical names -/

theorem check_children (x : ZFSet.{u}) (i : (check x : Name P).I) :
    ∃ y ∈ x, (check x : Name P).el i = check y ∧ (check x : Name P).cd i = none := by
  revert i; rw [check]; intro i
  exact ⟨_, ((equivShrink x).symm i).2, rfl, rfl⟩

theorem check_child {x y : ZFSet.{u}} (h : y ∈ x) :
    ∃ i, (check x : Name P).el i = check y ∧ (check x : Name P).cd i = none := by
  rw [check]
  exact ⟨equivShrink x ⟨y, h⟩, by simp [el], rfl⟩

theorem mem_check_of {x y : ZFSet.{u}} (h : y ∈ x) (p : P.C) : memVal (check y) (check x) p := by
  obtain ⟨i, hi, hc⟩ := check_child (P := P) h
  exact ex_intro (fun j => reg_child _ _ _) i ⟨by rw [hc]; trivial, by rw [hi]; exact eq_refl _ _⟩

theorem no_ne_check (x : ZFSet.{u}) : ∀ (y : ZFSet.{u}) (p : P.C),
    eqVal (check x) (check y) p → x = y := by
  induction x using ZFSet.inductionOn with | h x ih =>
  intro y p h
  obtain ⟨h1, h2⟩ := (eqVal_iff _ _ p).1 h
  apply ZFSet.ext; intro z; constructor
  · intro hz
    obtain ⟨i, hi, hc⟩ := check_child (P := P) hz
    obtain ⟨q, _, j, _, e⟩ := Reg.exists_of_ex (h1 i p (P.refl p) (by rw [hc]; trivial))
    obtain ⟨w, hw, hj, _⟩ := check_children y j
    change eqVal _ (Name.el _ j) q at e
    have e : eqVal (check z) (check w) q := by rw [← hi, ← hj]; exact e
    exact ih z hz w q e ▸ hw
  · intro hz
    obtain ⟨j, hj, hc⟩ := check_child (P := P) hz
    obtain ⟨q, _, i, _, e⟩ := Reg.exists_of_ex (h2 j p (P.refl p) (by rw [hc]; trivial))
    obtain ⟨w, hw, hi, _⟩ := check_children x i
    have e : eqVal (check w) (check z) q := by rw [← hi, ← hj]; exact e
    exact ih w hw z q e ▸ hw

theorem mem_check_iff {x y : ZFSet.{u}} (p : P.C) :
    memVal (check y) (check x) p ↔ y ∈ x := by
  refine ⟨fun h => ?_, fun h => mem_check_of h p⟩
  obtain ⟨q, _, j, _, e⟩ := Reg.exists_of_ex h
  obtain ⟨w, hw, hj, _⟩ := check_children x j
  rw [hj] at e
  exact no_ne_check y w q e ▸ hw

/-! ## Forcing of formulas -/

/-- The variable denoted by a term. -/
def termVar {β : Type*} : setLanguage.Term β → β
  | .var k => k
  | .func f _ => Empty.elim f

/-- The Boolean value of a formula, with quantifiers ranging over the names in `D`. -/
def val (D : Set (Name P)) {α : Type v} :
    {n : ℕ} → setLanguage.BoundedFormula α n → (α → Name P) → (Fin n → Name P) → P.Val
  | _, .falsum, _, _ => ofProp False
  | _, .equal t u, a, b => eqVal (Sum.elim a b (termVar t)) (Sum.elim a b (termVar u))
  | _, .rel R ts, a, b => match R with
    | .mem => memVal (Sum.elim a b (termVar (ts 0))) (Sum.elim a b (termVar (ts 1)))
  | _, .imp φ ψ, a, b => imp (val D φ a b) (val D ψ a b)
  | _, .all φ, a, b => all fun x : D => val D φ a (Fin.snoc b x.1)

theorem reg_val (D : Set (Name P)) {α : Type v} {n : ℕ} (φ : setLanguage.BoundedFormula α n)
    (a : α → Name P) (b : Fin n → Name P) : Reg (val D φ a b) := by
  induction φ with
  | falsum => exact Reg.ofProp' _
  | equal t u => exact reg_eq _ _
  | rel R ts => cases R; exact reg_mem _ _
  | imp φ ψ i1 i2 => exact Reg.imp' (i1 b) (i2 b)
  | all φ ih => exact Reg.all' fun x => ih _

/-- The forcing relation over the full universe of names: `p ⊩ φ(a)`. -/
def Forces {α : Type v} (p : P.C) (φ : SetFormula α) (a : α → Name P) : Prop :=
  val Set.univ φ a Fin.elim0 p

/-- `1 ⊩ φ(ǎ)` with parameters from the ground model. -/
def ForcesCheck (P : Poset.{u}) {α : Type v} (φ : SetFormula α) (a : α → ZFSet.{u}) : Prop :=
  ∀ p : P.C, Forces p φ fun i => check (a i)

/-- `□_κ φ(a)` of Poveda, Section 2: every κ-directed-closed poset forces `φ(ǎ)`. -/
def Box (κ : Cardinal.{u}) {α : Type v} (φ : SetFormula α) (a : α → ZFSet.{u}) : Prop :=
  ∀ P : Poset.{u}, P.DirectedClosed κ → ForcesCheck P φ a

/-! ## The maximum principle -/

theorem val_congr {D : Set (Name P)} {α : Type v} {n : ℕ} (φ : setLanguage.BoundedFormula α n)
    {a a' : α → Name P} (b b' : Fin n → Name P) (p : P.C)
    (ha : ∀ i, eqVal (a i) (a' i) p) (hb : ∀ i, eqVal (b i) (b' i) p) :
    ∀ q, P.le q p → (val D φ a b q ↔ val D φ a' b' q) := by
  induction φ with
  | falsum => intros; rfl
  | equal t u =>
    intro q hq
    have E : ∀ k, eqVal (Sum.elim a b k) (Sum.elim a' b' k) q := fun k => by
      cases k with | inl i => exact (reg_eq _ _).mono (ha i) hq | inr i => exact (reg_eq _ _).mono (hb i) hq
    exact ⟨fun h => eq_trans _ _ _ (eq_symm _ _ (E _)) (eq_trans _ _ _ h (E _)),
      fun h => eq_trans _ _ _ (E _) (eq_trans _ _ _ h (eq_symm _ _ (E _)))⟩
  | rel R ts =>
    cases R; intro q hq
    have E : ∀ k, eqVal (Sum.elim a b k) (Sum.elim a' b' k) q := fun k => by
      cases k with | inl i => exact (reg_eq _ _).mono (ha i) hq | inr i => exact (reg_eq _ _).mono (hb i) hq
    exact ⟨fun h => mem_congr_right (E _) (mem_congr_left (E _) h),
      fun h => mem_congr_right (eq_symm _ _ (E _)) (mem_congr_left (eq_symm _ _ (E _)) h)⟩
  | imp φ ψ i1 i2 =>
    intro q hq
    exact forall₂_congr fun r hr => imp_congr (i1 b b' hb r (P.trans hr hq)) (i2 b b' hb r (P.trans hr hq))
  | all φ ih =>
    intro q hq
    refine forall_congr' fun x => ih _ _ ?_ q hq
    intro i; exact Fin.lastCases (by simpa using eq_refl x.1 p) (fun i => by simpa using hb i) i


theorem mix_aux {A : Set P.C} (x : A → Name P) :
    ∃ m : Name P, ∀ c : A, (∀ d : A, P.Compat c.1 d.1 → c = d) → eqVal m (x c) c.1 := by
  -- Index by triples (antichain member, child, strengthening below both).
  let Idx := Σ c : A, Σ i : (x c).I, {r : P.C // P.le r c.1 ∧ edge ((x c).cd i) r}
  let m : Name P := mk Idx (fun k => (x k.1).el k.2.1) (fun k => some k.2.2.1)
  refine ⟨m, fun c hc => eq_intro ?_ ?_⟩
  · intro (k : Idx) q hq hk
    refine (reg_mem (m.el k) (x c)).dense fun r hr => ?_
    obtain ⟨s, hs, hk'⟩ := hk r hr
    have e : c = k.1 := hc k.1 ⟨s, P.trans (P.trans hs hr) hq, P.trans hk' k.2.2.2.1⟩
    subst e
    exact ⟨s, hs, ex_intro (fun j => reg_child _ _ _) k.2.1
      ⟨(reg_edge _).mono k.2.2.2.2 hk', eq_refl _ _⟩⟩
  · intro i q hq hi r hr
    let k : Idx := ⟨c, i, r, P.trans hr hq, (reg_edge _).mono hi hr⟩
    exact ⟨r, P.refl r, (k : Idx), inGen_self r, eq_refl _ _⟩

/-- The mixing lemma. -/
theorem mixing {A : Set P.C} (hA : ∀ a ∈ A, ∀ b ∈ A, P.Compat a b → a = b) (x : A → Name P) :
    ∃ m : Name P, ∀ c : A, eqVal m (x c) c.1 :=
  let ⟨m, hm⟩ := mix_aux x; ⟨m, fun c => hm c fun d h => Subtype.ext (hA _ c.2 _ d.2 h)⟩

/-- The maximum principle: if `p ⊩ ∃ x, φ(x)` then `p ⊩ φ(τ)` for a single name `τ`. -/
theorem maximum_principle {α : Type v} (φ : setLanguage.BoundedFormula α 1) (a : α → Name P)
    {p : P.C} (h : ex (fun x : Name P => val Set.univ φ a (Fin.snoc Fin.elim0 x)) p) :
    ∃ τ : Name P, val Set.univ φ a (Fin.snoc Fin.elim0 τ) p := by
  obtain ⟨A, hA, hanti, hmax⟩ := P.exists_maxAntichain_below h
  obtain ⟨m, hm⟩ := mixing hanti fun c : A => (hA c.1 c.2).2.choose
  refine ⟨m, reg_of_antichain (reg_val _ φ a _) hmax fun c hc => ?_⟩
  exact (val_congr (D := Set.univ) φ _ _ c (fun i => eq_refl _ c)
    (fun | ⟨0, _⟩ => hm ⟨c, hc⟩) c (P.refl c)).2 (hA c hc).2.choose_spec


end

end ImOdLc.Forcing
