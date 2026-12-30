module

public import Woodin2019.Defs

/-!
# ZF and ZFC without the power set axiom

* `ZFmP`, `ZFCmP`: the theories ZF\Powerset and ZFC\Powerset, which are ZF and ZFC without the axiom
  of the power set. `axWO` is the Wellordering Principle, a sentence.
* `IsZFm W`: the laws of ZF\Powerset, with separation and replacement for the predicates that are
  definable with parameters. `models_ZFmP_iff`, `models_ZFCmP_iff`: a structure satisfies the theory
  exactly if it has these laws.
* `realize_axWO`: the Wellordering Principle in a transitive class that is closed under pairs.
* `models_of_closed`: a transitive class that contains `ω` and is closed under pairs, unions, definable
  subsets and definable images satisfies ZF\Powerset.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-! ### The theories -/

/-- The theory ZF\Powerset. -/
def ZFmP : L.Theory := ZF \ {axPower}

/-- The theory ZFC\Powerset. -/
def ZFCmP : L.Theory := ZFC \ {axPower}

/-- The formula "`(a, b) ∈ r`", where `r`, `a`, `b` are variables and the ordered pair is
`{{a}, {a, b}}`. -/
def ldOpMem {n : ℕ} (r a b : Fin n) : L.BoundedFormula Empty n :=
  ∃' ((Term.var (Sum.inr (Fin.last n)) ∈' Term.var (Sum.inr r.castSucc)) ⊓
    ∀' ((Term.var (Sum.inr (Fin.last (n + 1))) ∈' Term.var (Sum.inr (Fin.last n).castSucc)) ⇔
      ((∀' ((Term.var (Sum.inr (Fin.last (n + 2))) ∈'
          Term.var (Sum.inr (Fin.last (n + 1)).castSucc)) ⇔
        (Term.var (Sum.inr (Fin.last (n + 2))) ='
          Term.var (Sum.inr a.castSucc.castSucc.castSucc)))) ⊔
      ∀' ((Term.var (Sum.inr (Fin.last (n + 2))) ∈'
          Term.var (Sum.inr (Fin.last (n + 1)).castSucc)) ⇔
        ((Term.var (Sum.inr (Fin.last (n + 2))) ='
          Term.var (Sum.inr a.castSucc.castSucc.castSucc)) ⊔
        (Term.var (Sum.inr (Fin.last (n + 2))) ='
          Term.var (Sum.inr b.castSucc.castSucc.castSucc)))))))

/-- The **Wellordering Principle**: every set `x` has a relation `r` that is transitive and total on
`x`, and such that every nonempty subset of `x` has an `r`-minimal element. -/
def axWO : L.Sentence :=
  ∀' ∃' (
    (∀' ∀' ∀' ((&2 ∈' &0) ⟹ (&3 ∈' &0) ⟹ (&4 ∈' &0) ⟹
      ldOpMem 1 2 3 ⟹ ldOpMem 1 3 4 ⟹ ldOpMem 1 2 4)) ⊓
    (∀' ∀' ((&2 ∈' &0) ⟹ (&3 ∈' &0) ⟹ (ldOpMem 1 2 3 ⊔ ((&2 =' &3) ⊔ ldOpMem 1 3 2)))) ⊓
    ∀' ((∀' ((&3 ∈' &2) ⟹ (&3 ∈' &0))) ⟹ (∃' (&3 ∈' &2)) ⟹
      ∃' ((&3 ∈' &2) ⊓ ∀' ((&4 ∈' &2) ⟹ ∼(ldOpMem 1 4 3)))))

/-! ### The laws -/

/-- The laws of ZF\Powerset in the structure `W`. -/
structure IsZFm (W : Type u) [L.Structure W] : Prop where
  ext : ∀ x y : W, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : W, ∃ p : W, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : W, ∃ u : W, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  infinity : ∃ w : W, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : W, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : W → Prop, DP (fun c : Fin 1 → W => P (c 0)) → ∀ a : W, ∃ b : W,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x
  replacement : ∀ F : W → W → Prop, DP (fun c : Fin 2 → W => F (c 0) (c 1)) → ∀ a : W,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : W, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y

/-- The axiom of choice in the structure `W`, for families of disjoint nonempty sets. -/
def LdChoice (W : Type u) [L.Structure W] : Prop :=
  ∀ a : W, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : W, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y

section Models

variable {W : Type u} [L.Structure W]

private theorem dp_realize {n k : ℕ} (φ : L.BoundedFormula Empty (n + k)) (c : Fin n → W) :
    DP fun x : Fin k → W => φ.Realize Empty.elim (Fin.append c x) :=
  ((DP.of_formula (V := W) φ).subst (t := Fin.append (fun i _ => c i) fun i x => x i)
    (Fin.addCases (fun i => by simpa using DT.const (c i)) fun i => by
      simpa using DT.var (V := W) i)).congr fun x => iff_of_eq (congrArg _ (by
        ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp))

omit [L.Structure W] in
private theorem snoc_snoc_eq {n : ℕ} (c : Fin n → W) (x y : W) :
    (Fin.snoc (Fin.snoc c x : Fin (n + 1) → W) y : Fin (n + 2) → W) = Fin.append c ![x, y] := by
  ext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  · rw [Fin.snoc_last]; exact (Fin.append_right c ![x, y] 1).symm
  · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (Fin.append_right c ![x, y] 0).symm
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact (Fin.append_left c ![x, y] k).symm

/-- The axioms of separation in a structure in which they hold for the definable predicates. -/
theorem ld_realize_axSep (h : ∀ P : W → Prop, DP (fun c : Fin 1 → W => P (c 0)) → ∀ a : W, ∃ b : W,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x) {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) :
    W ⊨ axSep n φ := (SetModel.realize_axSep φ).2 fun c a => by
  obtain ⟨b, hb⟩ := h (fun x => φ.Realize Empty.elim (Fin.snoc c x)) ((dp_realize φ c).congr
    fun x => iff_of_eq (congrArg _ (by
      rw [← Fin.append_right_eq_snoc c fun _ => x 0]
      exact congrArg _ (funext fun i => by fin_cases i; rfl)))) a
  exact ⟨b, hb⟩

theorem IsZFm.realize_axSep (h : IsZFm W) {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) :
    W ⊨ axSep n φ := ld_realize_axSep h.sep φ

theorem IsZFm.realize_axRep (h : IsZFm W) {n : ℕ} (φ : L.BoundedFormula Empty (n + 2)) :
    W ⊨ axRep n φ := (SetModel.realize_axRep φ).2 fun c a h' =>
  h.replacement (fun x y => φ.Realize Empty.elim
    (Fin.snoc (Fin.snoc c x : Fin (n + 1) → W) y)) ((dp_realize φ c).congr
      fun x => iff_of_eq (congrArg _ (by
        rw [snoc_snoc_eq]; exact congrArg _ (funext fun i => by fin_cases i <;> rfl)))) a
    fun x hx y z => h' x y z hx

/-- A structure with the laws of ZF\Powerset satisfies the theory. -/
theorem IsZFm.models (h : IsZFm W) : W ⊨ ZFmP := by
  refine (Theory.model_iff _).2 ?_
  rintro φ ⟨(h1 | ⟨⟨n, φ⟩, rfl⟩) | ⟨⟨n, φ⟩, rfl⟩, h2⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [axExt, Sentence.Realize, Formula.Realize, Fin.snoc] using h.ext
    · simpa [axPair, Sentence.Realize, Formula.Realize, Fin.snoc] using h.pair
    · simpa [axUnion, Sentence.Realize, Formula.Realize, Fin.snoc] using h.union
    · exact (h2 rfl).elim
    · simpa [axInf, Sentence.Realize, Formula.Realize, Fin.snoc] using h.infinity
    · simpa [axFound, Sentence.Realize, Formula.Realize, Fin.snoc] using h.foundation
  · exact h.realize_axSep φ
  · exact h.realize_axRep φ

/-- A structure with the laws of ZFC\Powerset satisfies the theory. -/
theorem IsZFm.models_ZFCmP (h : IsZFm W) (h' : LdChoice W) : W ⊨ ZFCmP := by
  refine (Theory.model_iff _).2 ?_
  rintro φ ⟨h1 | rfl, h2⟩
  · exact (Theory.model_iff _).1 h.models φ ⟨h1, h2⟩
  · simpa [axChoice, Sentence.Realize, Formula.Realize, Fin.snoc, LdChoice] using h'

private theorem ne_axPower₁ : axExt ≠ axPower ∧ axPair ≠ axPower ∧ axUnion ≠ axPower ∧
    axInf ≠ axPower ∧ axFound ≠ axPower ∧ axChoice ≠ axPower := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp [axExt, axPair, axUnion, axInf, axFound, axChoice, axPower, BoundedFormula.ex,
      BoundedFormula.not, BoundedFormula.iff, memF, Relations.boundedFormula₂, min, max] at h

private theorem axSep_ne : ∀ {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)), axSep n φ ≠ axPower := by
  -- the formula under the quantifiers of `axSep` has another form than the one of `axPower`
  have key : ∀ (n : ℕ) (ψ : L.BoundedFormula Empty (n + 1)), (∃ χ, ψ = ∀' χ) →
      BoundedFormula.alls ψ ≠ axPower := by
    intro n
    induction n with
    | zero =>
      rintro ψ ⟨χ, rfl⟩ h
      simp [axPower, BoundedFormula.alls, BoundedFormula.ex, BoundedFormula.not] at h
    | succ n ih => exact fun ψ _ h => ih (∀' ψ) ⟨ψ, rfl⟩ h
  rintro (_ | n) φ h
  · simp [axSep, axPower, BoundedFormula.alls, BoundedFormula.ex, BoundedFormula.not,
      BoundedFormula.iff, min] at h
  · exact key n _ ⟨_, rfl⟩ h

private theorem axRep_ne : ∀ {n : ℕ} (φ : L.BoundedFormula Empty (n + 2)), axRep n φ ≠ axPower := by
  have key : ∀ (n : ℕ) (ψ : L.BoundedFormula Empty (n + 1)), (∃ χ, ψ = ∀' χ) →
      BoundedFormula.alls ψ ≠ axPower := by
    intro n
    induction n with
    | zero =>
      rintro ψ ⟨χ, rfl⟩ h
      simp [axPower, BoundedFormula.alls, BoundedFormula.ex, BoundedFormula.not] at h
    | succ n ih => exact fun ψ _ h => ih (∀' ψ) ⟨ψ, rfl⟩ h
  rintro (_ | n) φ h
  · simp [axRep, axPower, BoundedFormula.alls, BoundedFormula.ex, BoundedFormula.not] at h
  · exact key n _ ⟨_, rfl⟩ h

/-- A structure satisfies the theory ZF\Powerset exactly if it has the laws. -/
theorem models_ZFmP_iff : W ⊨ ZFmP ↔ IsZFm W := by
  refine ⟨fun h => ?_, IsZFm.models⟩
  have ax : ∀ φ ∈ ZF, φ ≠ axPower → W ⊨ φ := fun φ hφ h' =>
    Theory.realize_sentence_of_mem ZFmP ⟨hφ, h'⟩
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := ne_axPower₁
  have h1 := ax axExt (by simp [ZF]) e1
  have h2 := ax axPair (by simp [ZF]) e2
  have h3 := ax axUnion (by simp [ZF]) e3
  have h5 := ax axInf (by simp [ZF]) e4
  have h6 := ax axFound (by simp [ZF]) e5
  refine ⟨?_, ?_, ?_, ?_, ?_, fun P hP a => ?_, fun F hF a hfun => ?_⟩
  · simpa [axExt, Sentence.Realize, Formula.Realize, Fin.snoc] using h1
  · simpa [axPair, Sentence.Realize, Formula.Realize, Fin.snoc] using h2
  · simpa [axUnion, Sentence.Realize, Formula.Realize, Fin.snoc] using h3
  · simpa [axInf, Sentence.Realize, Formula.Realize, Fin.snoc] using h5
  · simpa [axFound, Sentence.Realize, Formula.Realize, Fin.snoc] using h6
  · obtain ⟨n, φ, c, hφ⟩ := hP.exists_formula
    obtain ⟨b, hb⟩ := (realize_axSep φ).1 (ax _ (.inl (.inr ⟨⟨n, φ⟩, rfl⟩)) (axSep_ne φ)) c a
    refine ⟨b, fun x => (hb x).trans (and_congr_right fun _ => ?_)⟩
    rw [← Fin.append_right_eq_snoc c fun _ => x]
    exact (hφ fun _ => x).symm
  · obtain ⟨n, φ, c, hφ⟩ := hF.exists_formula
    have key : ∀ x y, F x y ↔
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc c x : Fin (n + 1) → W) y) := fun x y => by
      rw [snoc_snoc_eq]; exact hφ ![x, y]
    simp only [key] at hfun ⊢
    exact (realize_axRep φ).1 (ax _ (.inr ⟨⟨n, φ⟩, rfl⟩) (axRep_ne φ)) c a
      fun x y z hx => hfun x hx y z

/-- A structure satisfies the theory ZFC\Powerset exactly if it has the laws and choice. -/
theorem models_ZFCmP_iff : W ⊨ ZFCmP ↔ IsZFm W ∧ LdChoice W := by
  refine ⟨fun h => ⟨models_ZFmP_iff.1 ((Theory.model_iff _).2 fun φ hφ =>
    (Theory.model_iff _).1 h φ ⟨.inl hφ.1, hφ.2⟩), ?_⟩, fun h => h.1.models_ZFCmP h.2⟩
  have h1 : W ⊨ axChoice :=
    Theory.realize_sentence_of_mem ZFCmP ⟨.inr rfl, ne_axPower₁.2.2.2.2.2⟩
  simpa [axChoice, Sentence.Realize, Formula.Realize, Fin.snoc, LdChoice] using h1

end Models

/-- The formula for `(a, b) ∈ r`, in any structure. -/
private theorem realize_ldOpMem' {W : Type u} [L.Structure W] {n : ℕ} (r a b : Fin n)
    (c : Fin n → W) : (ldOpMem r a b).Realize Empty.elim c ↔ ∃ p, p ∈ c r ∧
      ∀ z, z ∈ p ↔ (∀ w, w ∈ z ↔ w = c a) ∨ ∀ w, w ∈ z ↔ w = c a ∨ w = c b := by
  simp only [ldOpMem, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    realize_memF, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc]

/-! ### Transitive classes -/

section Classes

variable {V : Type u} [L.Structure V] [IsZF V] {N : V → Prop}

/-- Ordered pairs in a transitive class that is closed under pairs. -/
theorem realize_ldOpMem (ht : ∀ x y, N x → y ∈ x → N y)
    (hp : ∀ x y, N x → N y → N (upair x y)) {n : ℕ} (r a b : Fin n) (c : Fin n → classSub N) :
    (ldOpMem r a b).Realize Empty.elim c ↔ opair (c a : V) (c b) ∈ (c r : V) := by
  have hup : ∀ (z x y : classSub N), (∀ w : classSub N, w ∈ z ↔ w = x ∨ w = y) ↔
      (z : V) = upair (x : V) y := fun z x y => by
    refine ⟨fun h => ext fun v => ?_, fun h w => ?_⟩
    · rw [mem_upair]
      constructor
      · intro hv
        exact ((h ⟨v, ht _ _ z.property hv⟩).1 (coe_mem_coe.1 hv)).imp (congrArg Subtype.val)
          (congrArg Subtype.val)
      · rintro (rfl | rfl)
        · exact coe_mem_coe.2 ((h x).2 (.inl rfl))
        · exact coe_mem_coe.2 ((h y).2 (.inr rfl))
    · rw [← coe_mem_coe, h, mem_upair, Subtype.ext_iff, Subtype.ext_iff]
  have hup' : ∀ (z x : classSub N), (∀ w : classSub N, w ∈ z ↔ w = x) ↔
      (z : V) = upair (x : V) x := fun z x => by
    rw [← hup]; simp only [or_self]
  rw [realize_ldOpMem']
  simp only [hup, hup']
  constructor
  · rintro ⟨p, hpr, h2⟩
    have h3 : (p : V) = opair (c a : V) (c b) := ext fun v => by
      rw [opair, mem_upair]
      constructor
      · intro hv
        exact (h2 ⟨v, ht _ _ p.property hv⟩).1 (coe_mem_coe.1 hv)
      · rintro (rfl | rfl)
        · exact coe_mem_coe.2 ((h2 ⟨_, hp _ _ (c a).property (c a).property⟩).2 (.inl rfl))
        · exact coe_mem_coe.2 ((h2 ⟨_, hp _ _ (c a).property (c b).property⟩).2 (.inr rfl))
    exact h3 ▸ coe_mem_coe.2 hpr
  · intro h
    refine ⟨⟨_, ht _ _ (c r).property h⟩, coe_mem_coe.1 h, fun z => ?_⟩
    exact coe_mem_coe.symm.trans mem_upair

/-- The Wellordering Principle in a transitive class that is closed under pairs. -/
theorem realize_axWO (ht : ∀ x y, N x → y ∈ x → N y) (hp : ∀ x y, N x → N y → N (upair x y))
    (h : ∀ x, N x → ∃ r, N r ∧ IsWellOn r x) : classSub N ⊨ axWO := by
  have h1 : ∀ x : classSub N, ∃ r : classSub N, IsWellOn (r : V) x := fun x => by
    obtain ⟨r, hr, h2⟩ := h x x.property
    exact ⟨⟨r, hr⟩, h2⟩
  have key := fun {n : ℕ} (r a b : Fin n) (c : Fin n → classSub N) => realize_ldOpMem ht hp r a b c
  have hde : (default : Empty → classSub N) = Empty.elim := Subsingleton.elim _ _
  simp only [axWO, Sentence.Realize, Formula.Realize, hde, key, realize_memF, Function.comp,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_not]
  intro x
  obtain ⟨r, h2, h3, h4⟩ := h1 x
  refine ⟨r, ⟨fun a b c => ?_, fun a b => ?_⟩, fun B => ?_⟩
  · exact fun ha hb hc hab hbc => h2 a (coe_mem_coe.2 ha) b (coe_mem_coe.2 hb) c (coe_mem_coe.2 hc)
      hab hbc
  · exact fun ha hb => (h3 a (coe_mem_coe.2 ha) b (coe_mem_coe.2 hb)).imp id
      (Or.imp (fun h => Subtype.ext h) id)
  · intro hB hne
    obtain ⟨b, hb⟩ := hne
    obtain ⟨a, ha, h5⟩ := h4 B (fun z hz => coe_mem_coe.2 (hB ⟨z, ht _ _ B.property hz⟩
      (coe_mem_coe.1 hz))) ⟨b, coe_mem_coe.2 hb⟩
    exact ⟨⟨a, ht _ _ B.property ha⟩, coe_mem_coe.1 ha, fun c hc => h5 c (coe_mem_coe.2 hc)⟩

end Classes

section Closed

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop}

/-- A definable transitive class that contains `ω`, is closed under pairs and unions, and contains its
subsets of size at most `|x|` for each of its elements `x`, satisfies ZFC\Powerset and the
Wellordering Principle. -/
theorem models_of_closed (hd : DP fun c : Fin 1 → V => N (c 0)) (ht : ∀ x y, N x → y ∈ x → N y)
    (hω : N omega) (hp : ∀ x y, N x → N y → N (upair x y)) (hu : ∀ x, N x → N (sUnion x))
    (hc : ∀ x y, N x → (∀ z, z ∈ y → N z) → y ≼ᶜ x → N y) :
    classSub N ⊨ ZFCmP ∧ classSub N ⊨ axWO := by
  have hs : ∀ x y, N x → y ⊆ x → N y := fun x y hx hy =>
    hc x y hx (fun z hz => ht x z hx (hy z hz)) (leC_of_subset hy)
  have hZ : IsZFm (classSub N) := by
    refine ⟨fun x y h => ?_, fun x y => ⟨⟨_, hp _ _ x.property y.property⟩, fun z => ?_⟩,
      fun x => ⟨⟨_, hu _ x.property⟩, fun z => ?_⟩, ⟨⟨_, hω⟩, ?_, fun x hx => ?_⟩, fun x hx => ?_,
      fun P hP a => ?_, fun F hF a hfun => ?_⟩
    · refine Subtype.ext (ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
      · exact coe_mem_coe.2 ((h ⟨v, ht _ _ x.property hv⟩).1 (coe_mem_coe.1 hv))
      · exact coe_mem_coe.2 ((h ⟨v, ht _ _ y.property hv⟩).2 (coe_mem_coe.1 hv))
    · rw [Subtype.ext_iff, Subtype.ext_iff]
      exact coe_mem_coe.symm.trans mem_upair
    · refine (coe_mem_coe.symm.trans (mem_sUnion)).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨⟨y, ht _ _ x.property hy⟩, coe_mem_coe.1 hy, coe_mem_coe.1 h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨y, coe_mem_coe.2 hy, coe_mem_coe.2 h⟩
    · exact ⟨⟨∅, ht _ _ hω empty_mem_omega⟩, coe_mem_coe.1 empty_mem_omega, fun z hz =>
        notMem_empty _ (coe_mem_coe.2 hz)⟩
    · have h1 := succ_mem_omega (coe_mem_coe.2 hx)
      refine ⟨⟨_, ht _ _ hω h1⟩, coe_mem_coe.1 h1, fun z => ?_⟩
      rw [Subtype.ext_iff]
      exact (coe_mem_coe.symm.trans mem_succ).trans (or_congr coe_mem_coe Iff.rfl)
    · obtain ⟨y, hy⟩ := hx
      obtain ⟨z, hz, h1⟩ := IsZ.foundation (x : V) ⟨y, coe_mem_coe.2 hy⟩
      exact ⟨⟨z, ht _ _ x.property hz⟩, coe_mem_coe.1 hz, fun w hw hw' =>
        h1 w (coe_mem_coe.2 hw) (coe_mem_coe.2 hw')⟩
    · obtain ⟨P', hP', h1⟩ := DP.exists_lift hd hP
      have h2 : DP fun c : Fin 1 → V => P' fun _ => c 0 :=
        hP'.congr fun c => iff_of_eq (congrArg P' (funext fun i => by rw [Subsingleton.elim i 0]))
      refine ⟨⟨sep a fun x => P' fun _ => x, hs _ _ a.property fun x hx => ((mem_sep h2).1 hx).1⟩,
        fun x => ?_⟩
      rw [← coe_mem_coe]
      change (x : V) ∈ sep (a : V) (fun x => P' fun _ => x) ↔ _
      rw [mem_sep h2, coe_mem_coe]
      exact and_congr_right fun _ => h1 fun _ => x
    · obtain ⟨F', hF', h1⟩ := DP.exists_lift hd hF
      have h2 : ∀ x y : classSub N, F' ![(x : V), y] ↔ F x y := fun x y => by
        refine (iff_of_eq (congrArg F' ?_)).trans (h1 (![x, y]))
        exact funext fun i => by fin_cases i <;> rfl
      have hF₂ : DP fun c : Fin 2 → V => F' ![c 0, c 1] :=
        hF'.congr fun c => iff_of_eq (congrArg F' (funext fun i => by fin_cases i <;> rfl))
      have hFu : ∀ x : V, x ∈ (a : V) → ∀ y z, N y ∧ F' ![x, y] → N z ∧ F' ![x, z] → y = z :=
        fun x hx y z hy hz => congrArg Subtype.val (hfun ⟨x, ht _ _ a.property hx⟩
          (coe_mem_coe.1 hx) ⟨y, hy.1⟩ ⟨z, hz.1⟩ ((h2 _ _).1 hy.2) ((h2 _ _).1 hz.2))
      obtain ⟨b, hb⟩ := IsZF.replacement (fun x y => N y ∧ F' ![x, y])
        ((DP.comp₁ hd (DT.var 1)).and hF₂) (a : V) hFu
      have hb' : N b := by
        refine hc a b a.property (fun z hz => ?_) (leC_of_surj
          (F := fun x => sUnion (sep b fun y => F' ![x, y])) (fun y hy => ?_) ?_)
        · obtain ⟨x, -, hz, -⟩ := (hb z).1 hz; exact hz
        · obtain ⟨x, hx, hy1, hy2⟩ := (hb y).1 hy
          have hdx : DP fun c : Fin 1 → V => F' ![x, c 0] :=
            DP.comp₂ (P := fun x y => F' ![x, y]) hF₂ (DT.const x) (DT.var 0)
          refine ⟨x, hx, ext fun v => ?_⟩
          rw [mem_sUnion]
          constructor
          · rintro ⟨w, hw, hv⟩
            obtain ⟨hw, h3⟩ := (mem_sep hdx).1 hw
            obtain ⟨-, -, hw', -⟩ := (hb w).1 hw
            exact hFu x hx w y ⟨hw', h3⟩ ⟨hy1, hy2⟩ ▸ hv
          · exact fun hv => ⟨y, (mem_sep hdx).2 ⟨hy, hy2⟩, hv⟩
        · exact DT.sUnion (DT.sep (DT.const b)
            (DP.comp₂ (P := fun x y => F' ![x, y]) hF₂ (DT.var 0) (DT.var 1)))
      refine ⟨⟨b, hb'⟩, fun y => ?_⟩
      refine (coe_mem_coe.symm.trans (hb y)).trans ⟨?_, ?_⟩
      · rintro ⟨x, hx, -, h3⟩
        exact ⟨⟨x, ht _ _ a.property hx⟩, coe_mem_coe.1 hx, (h2 _ _).1 h3⟩
      · rintro ⟨x, hx, h3⟩
        exact ⟨x, coe_mem_coe.2 hx, y.property, (h2 _ _).2 h3⟩
  refine ⟨hZ.models_ZFCmP fun a hne hdis => ?_, realize_axWO ht hp fun x hx => ?_⟩
  · have h3 : ∀ x, x ∈ (a : V) → ∃ y, y ∈ x := fun x hx => by
      obtain ⟨y, hy⟩ := hne ⟨x, ht _ _ a.property hx⟩ (coe_mem_coe.1 hx)
      exact ⟨y, coe_mem_coe.2 hy⟩
    have h4 : ∀ x y, x ∈ (a : V) → y ∈ (a : V) → (∃ z, z ∈ x ∧ z ∈ y) → x = y :=
      fun x y hx hy ⟨z, hz, hz'⟩ => by
      have hx' := ht _ _ a.property hx
      exact congrArg Subtype.val (hdis ⟨x, hx'⟩ ⟨y, ht _ _ a.property hy⟩ (coe_mem_coe.1 hx)
        (coe_mem_coe.1 hy) ⟨⟨z, ht _ _ hx' hz⟩, coe_mem_coe.1 hz, coe_mem_coe.1 hz'⟩)
    obtain ⟨c, h1⟩ := IsZFC.choice (a : V) h3 h4
    refine ⟨⟨c ∩ sUnion a, hs _ _ (hu _ a.property) fun z hz => (mem_inter.1 hz).2⟩,
      fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := h1 x (coe_mem_coe.2 hx)
    have h2 := (hy y).2 rfl
    refine ⟨⟨y, ht _ _ x.property h2.2⟩, fun z => ?_⟩
    rw [Subtype.ext_iff, ← hy z, ← coe_mem_coe, ← coe_mem_coe, mem_inter]
    exact and_congr_left fun hz => and_iff_left (mem_sUnion.2 ⟨x, coe_mem_coe.2 hx, hz⟩)
  · obtain ⟨R, h1, h2, h3⟩ := exists_isWellOn_univ x
    have hU : N (x ∪ omega) := by
      have : x ∪ omega = sUnion (upair x omega) := ext fun z => by simp [mem_sUnion]
      exact this ▸ hu _ (hp _ _ hx hω)
    have hP : N (prod x x) := by
      refine hc _ _ hU (fun z hz => ?_) ((leC_of_subset ?_).trans (square_leC (leC_of_subset ?_)))
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
        exact hp _ _ (hp _ _ (ht _ _ hx ha) (ht _ _ hx ha)) (hp _ _ (ht _ _ hx ha) (ht _ _ hx hb))
      · intro z hz
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
        exact opair_mem_prod.2 ⟨mem_union.2 (.inl ha), mem_union.2 (.inl hb)⟩
      · exact fun z hz => mem_union.2 (.inr hz)
    have h4 : ∀ a b, a ∈ x → b ∈ x → (opair a b ∈ R ∩ prod x x ↔ opair a b ∈ R) := fun a b ha hb => by
      rw [mem_inter, opair_mem_prod]; exact and_iff_left ⟨ha, hb⟩
    refine ⟨R ∩ prod x x, hs _ _ hP fun z hz => (mem_inter.1 hz).2, fun a ha b hb c hc => ?_,
      fun a ha b hb => ?_, fun B hB hne => ?_⟩
    · rw [h4 a b ha hb, h4 b c hb hc, h4 a c ha hc]; exact h1 a ha b hb c hc
    · rw [h4 a b ha hb, h4 b a hb ha]; exact h2 a ha b hb
    · obtain ⟨a, ha, h5⟩ := h3 B hB hne
      exact ⟨a, ha, fun b hb h6 => h5 b hb ((h4 b a (hB b hb) (hB a ha)).1 h6)⟩

end Closed

end Woodin2019
