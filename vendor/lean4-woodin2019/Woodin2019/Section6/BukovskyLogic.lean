module

public import Woodin2019.Section6.ChainConditionBasic
public import SetModel.SetTheory.Skolem
public import SetModel.SetTheory.Submodel

/-!
# Infinitary sentences without quantifiers

The proof of Bukovský's theorem uses the theory of a set `A` of ordinals in the infinitary language with
a constant `c_α` for every ordinal `α`, a predicate `P` for the set `A` and a predicate `E` for the
membership relation. The sentences here are the sentences of this language that have no quantifiers.
They are the atomic sentences `P(c_α)` and `E(c_α, c_β)`, negations, and conjunctions of sets of
sentences. Every set is a formula: the sets of another form are formulas that are false.

* `fAt α`, `fLt α β`, `fNeg φ`, `fConj Φ`: the sentences `P(c_α)` and `E(c_α, c_β)`, the negation of
  `φ`, the conjunction of the set `Φ` of formulas.
* `fDisj Φ`: the disjunction of the set `Φ` of formulas, an abbreviation.
* `Tru A φ`: the formula `φ` is true for `A`; `tru_fAt`, `tru_fLt`, `tru_fNeg`, `tru_fConj`, and
  `EndEmb.truth_iff`: truth is absolute.
* `IsLang S θ`: the set `S` of formulas is closed under negations and under conjunctions of size less than `θ`;
  `isLang_Vs`: the set `V_θ`.
* `IsIncon S J`: the set `J` of theories has the closure properties of the set of the inconsistent theories.
* `IsTruth Tr`: the class `Tr` is a truth predicate for negations and conjunctions; `isTruth_tru`: truth for `A`.
* `IsRule S K T`: a rule of the calculus gives the inconsistency of the theory `T ⊆ S` from the
  inconsistency of the theories in `K`.
* `Incon S`: the set of the inconsistent theories `T ⊆ S`, the least set that is closed under the
  rules; `isIncon_incon`: its closure properties.
* `EndEmb.not_tru_of_incon`: soundness. The formulas of a theory that is inconsistent in a transitive
  model are not all true for a set `A` of `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-! ### Formulas and truth -/

/-- The atomic sentence `P(c_α)`, which says that `α ∈ A`. In a language with terms, this is the atomic formula `P(t)`
for the term `t = α`. -/
noncomputable def fAt (α : V) : V := opair ∅ α

/-- The atomic sentence `E(c_α, c_β)`, which says that `α ∈ β`. In a language with terms, this is the atomic formula
`E(t, u)` for the terms `t = α` and `u = β`. -/
noncomputable def fLt (α β : V) : V := opair (succ (succ (succ ∅))) (opair α β)

/-- The negation of the formula `φ`. -/
noncomputable def fNeg (φ : V) : V := opair (succ ∅) φ

/-- The conjunction of the set `Φ` of formulas. -/
noncomputable def fConj (Φ : V) : V := opair (succ (succ ∅)) Φ

@[defn] protected theorem DT.fAt {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fAt (f c) := by
  unfold fAt; prove_def

@[defn] protected theorem DT.fLt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => fLt (f c) (g c) := by unfold fLt; prove_def

@[defn] protected theorem DT.fNeg {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fNeg (f c) := by
  unfold fNeg; prove_def

@[defn] protected theorem DT.fConj {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => fConj (f c) := by unfold fConj; prove_def

/-- One step in the definition of the truth of a formula. The value `∅` stands for "true". -/
noncomputable def truH (A x h : V) : V :=
  tr ((∃ α, α ∈ A ∧ x = fAt α) ∨ (∃ β, ∃ α, α ∈ β ∧ x = fLt α β) ∨ (∃ ψ, x = fNeg ψ ∧ app h ψ ≠ ∅) ∨
    ∃ Φ, x = fConj Φ ∧ ∀ ψ, ψ ∈ Φ → app h ψ = ∅)

@[defn] protected theorem DT.truH {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => truH (f c) (g c) (h c) := by unfold truH; prove_def

theorem tr_of_not {p : Prop} (h : ¬ p) : tr p = succ (∅ : V) := ext fun z => by
  unfold tr; rw [mem_sep]; exact ⟨fun h => h.1, fun h' => ⟨h', h⟩⟩

/-- The formula `φ` is true for `A`. -/
def Tru (A φ : V) : Prop := recT (truH A) φ = ∅

@[defn] protected theorem DP.tru {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Tru (f c) (g c) := by unfold Tru; prove_def

theorem opair_mem_tc {i x : V} : x ∈ tc (opair i x) :=
  mem_tc.2 (.inr ⟨upair i x, mem_upair.2 (.inr rfl), subset_tc _ _ (mem_upair.2 (.inr rfl))⟩)

theorem tru_iff {A x : V} : Tru A x ↔ (∃ α, α ∈ A ∧ x = fAt α) ∨ (∃ β, ∃ α, α ∈ β ∧ x = fLt α β) ∨
    (∃ ψ, x = fNeg ψ ∧ ¬ Tru A ψ) ∨ ∃ Φ, x = fConj Φ ∧ ∀ ψ, ψ ∈ Φ → Tru A ψ := by
  have hd : DT fun c : Fin 1 → V => recT (truH A) (c 0) := by prove_def
  rw [Tru, recT_eq x (by prove_def), truH, tr_eq_empty]
  refine or_congr_right (or_congr_right (or_congr ?_ ?_))
  · refine exists_congr fun ψ => and_congr_right fun h => ?_
    subst h
    rw [app_lam (show ψ ∈ tc (fNeg ψ) from opair_mem_tc) hd]; rfl
  · refine exists_congr fun Φ => and_congr_right fun h => forall₂_congr fun ψ hψ => ?_
    subst h
    have h1 : Φ ∈ tc (fConj Φ) := opair_mem_tc
    rw [app_lam (tc_mono h1 _ (subset_tc _ _ hψ)) hd]; rfl

theorem fAt_ne_fNeg (α φ : V) : fAt α ≠ fNeg φ := fun h =>
  succ_ne_empty _ (opair_inj.1 h).1.symm

theorem fAt_ne_fConj (α Φ : V) : fAt α ≠ fConj Φ := fun h =>
  succ_ne_empty _ (opair_inj.1 h).1.symm

theorem fNeg_ne_fConj (φ Φ : V) : fNeg φ ≠ fConj Φ := fun h =>
  succ_ne_empty _ (succ_inj (opair_inj.1 h).1).symm

theorem fAt_ne_fLt (α β γ : V) : fAt α ≠ fLt β γ := fun h =>
  succ_ne_empty _ (opair_inj.1 h).1.symm

theorem fNeg_ne_fLt (φ α β : V) : fNeg φ ≠ fLt α β := fun h =>
  succ_ne_empty _ (succ_inj (opair_inj.1 h).1).symm

theorem fConj_ne_fLt (Φ α β : V) : fConj Φ ≠ fLt α β := fun h =>
  succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1)).symm

theorem tru_fAt {A α : V} : Tru A (fAt α) ↔ α ∈ A := by
  rw [tru_iff]
  constructor
  · rintro (⟨β, hβ, h⟩ | ⟨β, γ, -, h⟩ | ⟨ψ, h, -⟩ | ⟨Φ, h, -⟩)
    · exact (opair_inj.1 h).2 ▸ hβ
    · exact (fAt_ne_fLt _ _ _ h).elim
    · exact (fAt_ne_fNeg _ _ h).elim
    · exact (fAt_ne_fConj _ _ h).elim
  · exact fun h => .inl ⟨α, h, rfl⟩

theorem tru_fLt {A α β : V} : Tru A (fLt α β) ↔ α ∈ β := by
  rw [tru_iff]
  constructor
  · rintro (⟨γ, -, h⟩ | ⟨γ, ζ, h1, h⟩ | ⟨ψ, h, -⟩ | ⟨Φ, h, -⟩)
    · exact (fAt_ne_fLt _ _ _ h.symm).elim
    · obtain ⟨rfl, rfl⟩ := opair_inj.1 (opair_inj.1 h).2
      exact h1
    · exact (fNeg_ne_fLt _ _ _ h.symm).elim
    · exact (fConj_ne_fLt _ _ _ h.symm).elim
  · exact fun h => .inr (.inl ⟨β, α, h, rfl⟩)

theorem tru_fNeg {A φ : V} : Tru A (fNeg φ) ↔ ¬ Tru A φ := by
  rw [tru_iff]
  constructor
  · rintro (⟨β, hβ, h⟩ | ⟨β, γ, -, h⟩ | ⟨ψ, h, h1⟩ | ⟨Φ, h, -⟩)
    · exact (fAt_ne_fNeg _ _ h.symm).elim
    · exact (fNeg_ne_fLt _ _ _ h).elim
    · exact (opair_inj.1 h).2 ▸ h1
    · exact (fNeg_ne_fConj _ _ h).elim
  · exact fun h => .inr (.inr (.inl ⟨φ, rfl, h⟩))

theorem tru_fConj {A Φ : V} : Tru A (fConj Φ) ↔ ∀ φ, φ ∈ Φ → Tru A φ := by
  rw [tru_iff]
  constructor
  · rintro (⟨β, hβ, h⟩ | ⟨β, γ, -, h⟩ | ⟨ψ, h, h1⟩ | ⟨Ψ, h, h1⟩)
    · exact (fAt_ne_fConj _ _ h.symm).elim
    · exact (fConj_ne_fLt _ _ _ h).elim
    · exact (fNeg_ne_fConj _ _ h.symm).elim
    · exact (opair_inj.1 h).2 ▸ h1
  · exact fun h => .inr (.inr (.inr ⟨Φ, rfl, h⟩))

/-- The disjunction of the set `Φ` of formulas: the negation of the conjunction of their negations. -/
noncomputable def fDisj (Φ : V) : V := fNeg (fConj (repl Φ fNeg))

@[defn] protected theorem DT.fDisj {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => fDisj (f c) := by unfold fDisj; prove_def

theorem tru_fDisj {A Φ : V} : Tru A (fDisj Φ) ↔ ∃ φ, φ ∈ Φ ∧ Tru A φ := by
  rw [fDisj, tru_fNeg, tru_fConj]
  constructor
  · intro h
    by_contra hn
    refine h fun ψ hψ => ?_
    obtain ⟨φ, hφ, rfl⟩ := (mem_repl).1 hψ
    exact tru_fNeg.2 fun h1 => hn ⟨φ, hφ, h1⟩
  · rintro ⟨φ, hφ, h1⟩ h
    exact tru_fNeg.1 (h _ (mem_repl_of_mem hφ (by prove_def))) h1

/-! ### The calculus -/

/-- The theory `T` together with the formula `φ`. -/
noncomputable def ins (T φ : V) : V := T ∪ upair φ φ

@[defn] protected theorem DT.ins {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => ins (f c) (g c) := by unfold ins; prove_def

theorem mem_ins {T φ x : V} : x ∈ ins T φ ↔ x ∈ T ∨ x = φ := by simp [ins]

theorem subset_ins (T φ : V) : T ⊆ ins T φ := fun _ h => mem_ins.2 (.inl h)

theorem self_mem_ins (T φ : V) : φ ∈ ins T φ := mem_ins.2 (.inr rfl)

theorem ins_subset {T φ S : V} (hT : T ⊆ S) (hφ : φ ∈ S) : ins T φ ⊆ S := fun x hx => by
  rcases mem_ins.1 hx with h | rfl
  · exact hT x h
  · exact hφ

theorem union_subset {T T' S : V} (hT : T ⊆ S) (hT' : T' ⊆ S) : T ∪ T' ⊆ S := fun x hx =>
  (mem_union.1 hx).elim (hT x) (hT' x)

/-- The nonempty set `S` of formulas is closed under negations and under the conjunctions of its subsets of size less
than `θ`. -/
structure IsLang (S θ : V) : Prop where
  nonempty : ∃ φ, φ ∈ S
  neg : ∀ φ, φ ∈ S → fNeg φ ∈ S
  conj : ∀ Φ, Φ ⊆ S → SizeLt Φ θ → fConj Φ ∈ S

theorem IsLang.conj_pair {S θ φ ψ : V} (hS : IsLang S θ) (hθ : SmallCard θ) (hφ : φ ∈ S) (hψ : ψ ∈ S) :
    fConj (upair φ ψ) ∈ S := by
  refine hS.conj _ (fun x hx => by rcases mem_upair.1 hx with rfl | rfl <;> assumption) ?_
  have h : upair φ ψ = upair φ φ ∪ upair ψ ψ := ext fun z => by simp
  rw [h]
  exact hθ.union (hθ.singleton φ) (hθ.singleton ψ)

/-- The set `J` of theories `T ⊆ S` has the closure properties of the set of the inconsistent theories: a theory that
contains an element of `J` belongs to `J` (`mono`); `T ∈ J` if `T` contains `φ` and `¬φ` (`ax`), if `T ∪ {¬φ} ∈ J` for
all `φ ∈ Φ` and `T ∪ Φ ∈ J` (`cut`), if `⋀Φ ∈ T` and `T ∪ Φ ∈ J` (`conj`), or if `¬⋀Φ ∈ T` and `T ∪ {¬φ} ∈ J` for all
`φ ∈ Φ` (`nconj`). -/
@[mk_iff]
structure IsIncon (S J : V) : Prop where
  subset : ∀ {T}, T ∈ J → T ⊆ S
  mono : ∀ {T T'}, T ∈ J → T ⊆ T' → T' ⊆ S → T' ∈ J
  ax : ∀ {T φ}, T ⊆ S → φ ∈ T → fNeg φ ∈ T → T ∈ J
  cut : ∀ {T Φ}, T ⊆ S → (∀ φ, φ ∈ Φ → ins T (fNeg φ) ∈ J) → T ∪ Φ ∈ J → T ∈ J
  conj : ∀ {T Φ}, T ⊆ S → fConj Φ ∈ T → T ∪ Φ ∈ J → T ∈ J
  nconj : ∀ {T Φ}, T ⊆ S → fNeg (fConj Φ) ∈ T → (∀ φ, φ ∈ Φ → ins T (fNeg φ) ∈ J) → T ∈ J

theorem IsIncon.cut_one {S J T φ : V} (hJ : IsIncon S J) (hT : T ⊆ S) (h : ins T (fNeg φ) ∈ J) (h' : ins T φ ∈ J) :
    T ∈ J :=
  hJ.cut (Φ := upair φ φ) hT (fun ψ hψ => by rcases mem_upair.1 hψ with rfl | rfl <;> exact h) h'

/-- The class `Tr` of formulas is a truth predicate for negations and conjunctions. -/
structure IsTruth (Tr : V → Prop) : Prop where
  definable : DP fun c : Fin 1 → V => Tr (c 0)
  neg : ∀ φ, Tr (fNeg φ) ↔ ¬ Tr φ
  conj : ∀ Φ, Tr (fConj Φ) ↔ ∀ φ, φ ∈ Φ → Tr φ

theorem IsTruth.disj {Tr : V → Prop} (h : IsTruth Tr) {Φ : V} : Tr (fDisj Φ) ↔ ∃ φ, φ ∈ Φ ∧ Tr φ := by
  rw [fDisj, h.neg, h.conj]
  constructor
  · intro h1
    by_contra hn
    refine h1 fun ψ hψ => ?_
    obtain ⟨φ, hφ, rfl⟩ := (mem_repl).1 hψ
    exact (h.neg φ).2 fun h2 => hn ⟨φ, hφ, h2⟩
  · rintro ⟨φ, hφ, h1⟩ h2
    exact (h.neg φ).1 (h2 _ (mem_repl_of_mem hφ (by prove_def))) h1

theorem isTruth_tru (A : V) : IsTruth (Tru A) := ⟨by prove_def, fun _ => tru_fNeg, fun _ => tru_fConj⟩

/-- The theory `T ⊆ S` is inconsistent by a rule of the calculus, if the theories in `K` are
inconsistent. The rules are: a theory that contains an inconsistent theory is inconsistent; `T` is
inconsistent if it contains `φ` and `¬φ`; if `T ∪ {¬φ}` is inconsistent for all `φ ∈ Φ` and `T ∪ Φ` is
inconsistent; if `⋀Φ ∈ T` and `T ∪ Φ` is inconsistent; if `¬⋀Φ ∈ T` and `T ∪ {¬φ}` is inconsistent for
all `φ ∈ Φ`. -/
def IsRule (S K T : V) : Prop :=
  T ⊆ S ∧ ((∃ T', T' ∈ K ∧ T' ⊆ T) ∨ (∃ φ, φ ∈ T ∧ fNeg φ ∈ T) ∨
    (∃ Φ, (∀ φ, φ ∈ Φ → ins T (fNeg φ) ∈ K) ∧ T ∪ Φ ∈ K) ∨
    (∃ Φ, fConj Φ ∈ T ∧ T ∪ Φ ∈ K) ∨
    ∃ Φ, fNeg (fConj Φ) ∈ T ∧ ∀ φ, φ ∈ Φ → ins T (fNeg φ) ∈ K)

@[defn] protected theorem DP.isRule {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsRule (f c) (g c) (h c) := by unfold IsRule; prove_def

theorem IsRule.mono {S K K' T : V} (h : IsRule S K T) (hK : K ⊆ K') : IsRule S K' T := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨T', h1, h2⟩ | h1 | ⟨Φ, h1, h2⟩ | ⟨Φ, h1, h2⟩ | ⟨Φ, h1, h2⟩
  · exact .inl ⟨T', hK _ h1, h2⟩
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl ⟨Φ, fun φ hφ => hK _ (h1 φ hφ), hK _ h2⟩))
  · exact .inr (.inr (.inr (.inl ⟨Φ, h1, hK _ h2⟩)))
  · exact .inr (.inr (.inr (.inr ⟨Φ, h1, fun φ hφ => hK _ (h2 φ hφ)⟩)))

/-- The theories whose inconsistency has a derivation of rank at most `α`. -/
noncomputable def inconL (S α : V) : V :=
  recV (fun α f => sep (power S) (IsRule S (bigU α (app f)))) α

@[defn] protected theorem DT.inconL {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => inconL (f c) (g c) := by unfold inconL; prove_def

theorem mem_inconL {S α T : V} : T ∈ inconL S α ↔ IsRule S (bigU α (inconL S)) T := by
  have h : inconL S α = sep (power S) (IsRule S (bigU α (inconL S))) := by
    change recV _ α = _
    rw [recV_eq α (by prove_def)]
    congr 2
    exact bigU_congr fun β hβ => by
      rw [app_lam hβ (F := fun β => recV _ β) (by prove_def)]; rfl
  rw [h, mem_sep, mem_power]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The set of the inconsistent theories `T ⊆ S`. -/
noncomputable def Incon (S : V) : V := sep (power S) fun T => ∃ α, IsOrd α ∧ T ∈ inconL S α

@[defn] protected theorem DT.incon {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => Incon (f c) := by unfold Incon; prove_def

theorem mem_incon {S T : V} : T ∈ Incon S ↔ ∃ α, IsOrd α ∧ T ∈ inconL S α := by
  have : T ∈ Incon S ↔ T ∈ power S ∧ ∃ α, IsOrd α ∧ T ∈ inconL S α := mem_sep
  rw [this, mem_power]
  exact ⟨fun h => h.2, fun ⟨α, hα, h⟩ => ⟨(mem_inconL.1 h).1, α, hα, h⟩⟩

/-- The inconsistent theories have derivations of bounded rank. -/
theorem exists_incon_subset (S : V) : ∃ β, IsOrd β ∧ Incon S ⊆ bigU β (inconL S) := by
  obtain ⟨f, hf, hf'⟩ := exists_fn_ord (R := fun T α => T ∈ inconL S α) (Incon S)
    (fun T hT => mem_incon.1 hT) (by prove_def)
  have hd : DT fun c : Fin 1 → V => succ (app f (c 0)) := by prove_def
  refine ⟨bigU (Incon S) fun T => succ (app f T), isOrd_sUnion fun α hα => ?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, rfl⟩ := (mem_repl hd).1 hα
    exact (hf' T hT).1.succ
  · exact (mem_bigU).2 ⟨app f T, (mem_bigU hd).2 ⟨T, hT, mem_succ.2 (.inr rfl)⟩, (hf' T hT).2.1⟩

namespace Incon

variable {S T T' φ Φ : V}

theorem subset (h : T ∈ Incon S) : T ⊆ S := by
  obtain ⟨α, -, h⟩ := mem_incon.1 h; exact (mem_inconL.1 h).1

theorem of_rule (h : IsRule S (Incon S) T) : T ∈ Incon S := by
  obtain ⟨β, hβ, h1⟩ := exists_incon_subset S
  exact mem_incon.2 ⟨β, hβ, mem_inconL.2 (h.mono h1)⟩

theorem mono (h : T ∈ Incon S) (hT : T ⊆ T') (hT' : T' ⊆ S) : T' ∈ Incon S :=
  of_rule ⟨hT', .inl ⟨T, h, hT⟩⟩

theorem ax (hT : T ⊆ S) (h : φ ∈ T) (h' : fNeg φ ∈ T) : T ∈ Incon S :=
  of_rule ⟨hT, .inr (.inl ⟨φ, h, h'⟩)⟩

theorem cut (hT : T ⊆ S) (h : ∀ φ, φ ∈ Φ → ins T (fNeg φ) ∈ Incon S) (h' : T ∪ Φ ∈ Incon S) :
    T ∈ Incon S := of_rule ⟨hT, .inr (.inr (.inl ⟨Φ, h, h'⟩))⟩

theorem conj (hT : T ⊆ S) (h : fConj Φ ∈ T) (h' : T ∪ Φ ∈ Incon S) : T ∈ Incon S :=
  of_rule ⟨hT, .inr (.inr (.inr (.inl ⟨Φ, h, h'⟩)))⟩

theorem nconj (hT : T ⊆ S) (h : fNeg (fConj Φ) ∈ T)
    (h' : ∀ φ, φ ∈ Φ → ins T (fNeg φ) ∈ Incon S) : T ∈ Incon S :=
  of_rule ⟨hT, .inr (.inr (.inr (.inr ⟨Φ, h, h'⟩)))⟩

end Incon

/-- The inconsistent theories of the calculus have the closure properties `IsIncon`. -/
theorem isIncon_incon (S : V) : IsIncon S (Incon S) :=
  ⟨Incon.subset, Incon.mono, Incon.ax, Incon.cut, Incon.conj, Incon.nconj⟩

/-- For a regular uncountable cardinal `θ`, the set `V_θ` of formulas is closed under the formation of formulas with
conjunctions of size less than `θ`. -/
theorem isLang_Vs {θ : V} (hθ : SmallCard θ) : IsLang (Vs θ) θ := by
  have hL : IsLim θ := hθ.1.1
  have hω : omega ∈ θ := hθ.2.1
  have hmem : ∀ {α : V}, α ∈ θ → α ∈ Vs θ := fun hα => by
    rw [mem_Vs hL.1, rk_ord (hL.1.mem hα)]; exact hα
  have h0 : ∅ ∈ θ := hL.1.trans empty_mem_omega hω
  have h1 := hL.2.2 _ h0
  exact ⟨⟨_, hmem h0⟩, fun φ hφ => opair_mem_Vs hL (hmem h1) hφ,
    fun Φ hΦ h => opair_mem_Vs hL (hmem (hL.2.2 _ h1)) (hθ.mem_Vs h hΦ)⟩

theorem fAt_mem_Vs {θ α : V} (hθ : IsLim θ) (hα : α ∈ θ) : fAt α ∈ Vs θ := by
  have hmem : ∀ {α : V}, α ∈ θ → α ∈ Vs θ := fun hα => by
    rw [mem_Vs hθ.1, rk_ord (hθ.1.mem hα)]; exact hα
  have h0 : ∅ ∈ θ := (isOrd_empty.subset_iff (hθ.1.mem hα)).1
    (fun x hx => (notMem_empty x hx).elim) |>.elim (fun h => hθ.1.trans h hα) fun h => h ▸ hα
  exact opair_mem_Vs hθ (hmem h0) (hmem hα)

end Defs

/-! ### Absoluteness and soundness -/

section EndEmb

variable {W : Type v} [L.Structure W] [IsZF W] [IsZF V] (e : EndEmb W V)

@[simp] theorem _root_.SetModel.EndEmb.map_fAt (α : W) : e (fAt α) = fAt (e α) := by simp [fAt]

@[simp] theorem _root_.SetModel.EndEmb.map_fLt (α β : W) : e (fLt α β) = fLt (e α) (e β) := by
  simp [fLt]

@[simp] theorem _root_.SetModel.EndEmb.map_fNeg (φ : W) : e (fNeg φ) = fNeg (e φ) := by simp [fNeg]

@[simp] theorem _root_.SetModel.EndEmb.map_fConj (Φ : W) : e (fConj Φ) = fConj (e Φ) := by
  simp [fConj]

theorem _root_.SetModel.EndEmb.map_fDisj (Φ : W) : e (fDisj Φ) = fDisj (e Φ) := by
  unfold fDisj
  rw [e.map_fNeg, e.map_fConj, e.map_repl (F' := fNeg) fun φ _ => e.map_fNeg φ]

theorem _root_.SetModel.EndEmb.map_tr (p : Prop) : e (tr p) = tr p := by
  by_cases hp : p
  · rw [tr_eq_empty.2 hp, tr_eq_empty.2 hp, e.map_empty]
  · rw [tr_of_not hp, tr_of_not hp, e.map_succ, e.map_empty]

/-- **Soundness.** The formulas of a theory that is inconsistent in the transitive model `W` are not
all true for a set `A` of `V`. -/
theorem _root_.SetModel.EndEmb.not_tru_of_incon {S T : W} (h : T ∈ Incon S) (A : V) :
    ¬ ∀ φ, φ ∈ T → Tru A (e φ) := by
  have hneg : ∀ φ : W, Tru A (e (fNeg φ)) ↔ ¬ Tru A (e φ) := fun φ => by rw [e.map_fNeg, tru_fNeg]
  have hconj : ∀ Φ : W, Tru A (e (fConj Φ)) ↔ ∀ φ, φ ∈ Φ → Tru A (e φ) := fun Φ => by
    rw [e.map_fConj, tru_fConj, e.forall_mem]
  obtain ⟨α, hα, hT⟩ := mem_incon.1 h
  have hd : DT fun c : Fin 1 → W => inconL S (c 0) := by prove_def
  let F := lam (succ α) (inconL S)
  have key : ∀ β, β ∈ e (succ α) → ∀ T, T ∈ app (e F) β → ¬ ∀ φ, φ ∈ T → Tru A φ := fun β => by
    refine mem_induction (P := fun β => β ∈ e (succ α) → ∀ T, T ∈ app (e F) β →
      ¬ ∀ φ, φ ∈ T → Tru A φ) (by prove_def) (fun β ih hβ T hT => ?_) β
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    rw [← e.map_app, app_lam hβ' hd] at hT
    obtain ⟨T, hT', rfl⟩ := e.mem_map.1 hT
    rw [e.forall_mem]
    have ih' : ∀ T', T' ∈ bigU β (inconL S) → ¬ ∀ φ, φ ∈ T' → Tru A (e φ) := fun T' h1 => by
      obtain ⟨γ, hγ, h1⟩ := (mem_bigU hd).1 h1
      have hγ' := hα.succ.trans hγ hβ'
      have h2 := ih (e γ) (e.mem_iff.2 hγ) (e.mem_iff.2 hγ') (e T')
        (by rw [← e.map_app, app_lam hγ' hd]; exact e.mem_iff.2 h1)
      rwa [e.forall_mem] at h2
    -- a theory whose formulas are true, together with a true formula
    have hins : ∀ {φ}, (∀ ψ, ψ ∈ T → Tru A (e ψ)) → Tru A (e φ) →
        ∀ ψ, ψ ∈ ins T φ → Tru A (e ψ) := fun h1 h2 ψ hψ => by
      rcases mem_ins.1 hψ with h3 | rfl
      · exact h1 ψ h3
      · exact h2
    intro htr
    rcases (mem_inconL.1 hT').2 with ⟨T', h1, h2⟩ | ⟨φ, h1, h2⟩ | ⟨Φ, h1, h2⟩ | ⟨Φ, h1, h2⟩ |
      ⟨Φ, h1, h2⟩
    · exact ih' T' h1 fun φ hφ => htr φ (h2 φ hφ)
    · exact (hneg φ).1 (htr _ h2) (htr _ h1)
    · refine ih' _ h2 fun φ hφ => (mem_union.1 hφ).elim (htr φ) fun hφ => ?_
      by_contra hn
      exact ih' _ (h1 φ hφ) (hins htr ((hneg φ).2 hn))
    · exact ih' _ h2 fun φ hφ => (mem_union.1 hφ).elim (htr φ) ((hconj Φ).1 (htr _ h1) φ)
    · refine (hneg _).1 (htr _ h1) ((hconj Φ).2 fun φ hφ => ?_)
      by_contra hn
      exact ih' _ (h2 φ hφ) (hins htr ((hneg φ).2 hn))
  have hα' : α ∈ succ α := mem_succ.2 (.inr rfl)
  have h1 := key (e α) (e.mem_iff.2 hα') (e T)
    (by rw [← e.map_app, app_lam hα' hd]; exact e.mem_iff.2 hT)
  rwa [e.forall_mem] at h1

/-- The truth of a formula is absolute. -/
theorem _root_.SetModel.EndEmb.truth_iff {A φ : W} : Tru (e A) (e φ) ↔ Tru A φ := by
  have key : ∀ φ : W, Tru (e A) (e φ) ↔ Tru A φ := fun φ => by
    have hd : DT fun c : Fin 1 → W => recT (truH A) (c 0) := by prove_def
    have h1 : e (recT (truH A) φ) = recT (truH (e A)) (e φ) := by
      refine e.map_recT (fun x h => ?_) φ
      refine (e.map_tr _).trans (congrArg _ (propext (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))))
      · rw [e.exists_mem (P := fun α => e x = fAt α)]
        exact exists_congr fun α => and_congr_right fun _ => by rw [← e.map_fAt, e.eq_iff]
      · constructor
        · rintro ⟨β, α, h3, rfl⟩
          exact ⟨e β, e α, e.mem_iff.2 h3, e.map_fLt α β⟩
        · rintro ⟨β, α, h3, h4⟩
          obtain ⟨y, z, rfl, -, h5⟩ := e.opair_eq h4
          obtain ⟨a, b, rfl, rfl, rfl⟩ := e.opair_eq h5.symm
          exact ⟨b, a, e.mem_iff.1 h3, e.inj (h4.trans (e.map_fLt a b).symm)⟩
      · constructor
        · rintro ⟨ψ, rfl, h3⟩
          exact ⟨e ψ, e.map_fNeg ψ, fun h4 => h3 (e.inj (by rw [e.map_app, h4, e.map_empty]))⟩
        · rintro ⟨ψ, h3, h4⟩
          obtain ⟨y, z, rfl, -, rfl⟩ := e.opair_eq h3
          refine ⟨z, ?_, fun h5 => h4 (by rw [← e.map_app, h5, e.map_empty])⟩
          exact e.inj (h3.trans (e.map_fNeg z).symm)
      · constructor
        · rintro ⟨Φ, rfl, h3⟩
          refine ⟨e Φ, e.map_fConj Φ, e.forall_mem.2 fun ψ hψ => ?_⟩
          rw [← e.map_app, h3 ψ hψ, e.map_empty]
        · rintro ⟨Φ, h3, h4⟩
          obtain ⟨y, z, rfl, -, rfl⟩ := e.opair_eq h3
          refine ⟨z, e.inj (h3.trans (e.map_fConj z).symm), fun ψ hψ => e.inj ?_⟩
          rw [e.map_app, h4 _ (e.mem_iff.2 hψ), e.map_empty]
    rw [Tru, Tru, ← h1, ← e.map_empty, e.eq_iff]
  exact key φ

end EndEmb

end Woodin2019
