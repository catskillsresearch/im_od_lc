module

public import Woodin2019.Section6.BukovskyModelsLanguage

/-!
# Structures for the infinitary language and satisfaction

A structure for the language `L_{γ⁺,ω}` of the proof of Theorem 6.5 consists of a nonempty set `M`, a function
`c : γ → M` that interprets the constants, a set `P ⊆ M` and a relation `E ⊆ M × M`. The equality is the equality of
`M`. An assignment is a finite sequence `s` of elements of `M`, with the value `s(k)` of the variable `v_k`.

* `BkStr γ M c P E`: `(M, c, P, E)` is a structure.
* `bkSat M c P E φ`: the set of the assignments that satisfy the formula `φ`, by recursion on `φ`; the clauses are
  `mem_bkSat_atom`, `mem_bkSat_neg`, `mem_bkSat_conj` and `mem_bkSat_ex`.
* `BkMod γ T`: the theory `T` has a model.
* `bkTr γ A φ`: the sentence `φ` is true in the structure `(γ, A, <)`, in which `c_α` is `α`. This is a truth predicate
  (`isTruth_bkTr`).
* `EndEmb.map_bkSat`, `EndEmb.bkMod`, `EndEmb.bkTr_iff`: satisfaction is absolute between transitive models, since
  assignments are finite.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-! ### Atomic formulas -/

/-- `x` is the value of the term `t` for the interpretation `c` of the constants and the assignment `s`. -/
def BkVal (c s t x : V) : Prop := (∃ α, t = bkCst α ∧ opair α x ∈ c) ∨ ∃ k, t = bkVar k ∧ opair k x ∈ s

@[defn] protected theorem DP.bkVal {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => BkVal (f c) (g c) (h c) (k c) := by unfold BkVal; prove_def

/-- The set `φ` is the atomic formula with the relation symbol `i` and the terms `t` and `u`: the formula `P(t)` for
`i = 0` and `u = t`, the formula `E(t, u)` for `i = 1`, and the formula `t = u` for `i = 2`. -/
def BkAtom (φ i t u : V) : Prop :=
  (i = ∅ ∧ φ = fAt t ∧ u = t) ∨ (i = succ ∅ ∧ φ = fLt t u) ∨ (i = succ (succ ∅) ∧ φ = fEq t u)

@[defn] protected theorem DP.bkAtom {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => BkAtom (f c) (g c) (h c) (k c) := by unfold BkAtom; prove_def

/-- The relation with the symbol `i` holds for `x` and `y`. -/
def BkHolds (P E i x y : V) : Prop :=
  (i = ∅ ∧ x ∈ P) ∨ (i = succ ∅ ∧ opair x y ∈ E) ∨ (i = succ (succ ∅) ∧ x = y)

@[defn] protected theorem DP.bkHolds {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k)
    (hl : DT l) : DP fun c => BkHolds (f c) (g c) (h c) (k c) (l c) := by unfold BkHolds; prove_def

/-! ### Satisfaction -/

/-- The assignment `s` satisfies the formula `φ` in `(M, c, P, E)`; `g` gives the assignments that satisfy the parts of
`φ`. -/
def BkSatStep (M c P E φ g s : V) : Prop :=
  (∃ i t u x y, BkAtom φ i t u ∧ BkVal c s t x ∧ BkVal c s u y ∧ BkHolds P E i x y) ∨
  (∃ χ, φ = fNeg χ ∧ s ∉ app g χ) ∨ (∃ Φ, φ = fConj Φ ∧ ∀ χ, χ ∈ Φ → s ∈ app g χ) ∨
  ∃ χ, φ = fEx χ ∧ ∃ x, x ∈ M ∧ snoc s x ∈ app g χ

@[defn] protected theorem DP.bkSatStep {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => BkSatStep (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold BkSatStep; prove_def

/-- The set of the assignments that satisfy the formula `φ` in the structure `(M, c, P, E)`. -/
noncomputable def bkSat (M c P E φ : V) : V := recT (fun φ g => sep (FinSeq M) (BkSatStep M c P E φ g)) φ

@[defn] protected theorem DT.bkSat {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) : DT fun c => bkSat (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold bkSat; prove_def

/-- `(M, c, P, E)` is a structure for the language with the constants `c_α` for `α < γ`. -/
def BkStr (γ M c P E : V) : Prop := (∃ x, x ∈ M) ∧ IsFunc c γ M ∧ P ⊆ M ∧ E ⊆ prod M M

@[defn] protected theorem DP.bkStr {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k)
    (hl : DT l) : DP fun c => BkStr (f c) (g c) (h c) (k c) (l c) := by unfold BkStr; prove_def

/-- The theory `T` has a model. -/
def BkMod (γ T : V) : Prop := ∃ M c P E, BkStr γ M c P E ∧ ∀ φ, φ ∈ T → ∅ ∈ bkSat M c P E φ

@[defn] protected theorem DP.bkMod {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => BkMod (f c) (g c) := by unfold BkMod; prove_def

/-- The sentence `φ` is true in the structure `(γ, A, <)`, in which the constant `c_α` is `α`. -/
def bkTr (γ A φ : V) : Prop :=
  ∅ ∈ bkSat γ (lam γ fun α => α) A (sep (prod γ γ) fun z => pfst z ∈ psnd z) φ

@[defn] protected theorem DP.bkTr {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => bkTr (f c) (g c) (h c) := by unfold bkTr; prove_def

section Uniform

variable {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.bkSat (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => bkSat (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold Woodin2019.bkSat BkSatStep BkAtom BkVal BkHolds recT recU; prove_up

@[defnu] protected theorem UP.bkMod (h₁ : UT f₁) (h₂ : UT f₂) : UP fun A c => BkMod (f₁ A c) (f₂ A c) := by
  unfold BkMod BkStr; prove_up

@[defnu] protected theorem UP.bkTr (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => bkTr (f₁ A c) (f₂ A c) (f₃ A c) := by unfold bkTr; prove_up

end Uniform

/-! ### The clauses -/

variable {γ M c P E φ χ Φ s i t u : V}

theorem BkAtom.ne_fNeg (h : BkAtom φ i t u) : φ ≠ fNeg χ := by
  rintro rfl
  rcases h with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    simp [fAt, fLt, fEq, fNeg, opair_inj, bk_succ_inj, bk_succ_ne, succ_ne_empty] at h

theorem BkAtom.ne_fConj (h : BkAtom φ i t u) : φ ≠ fConj Φ := by
  rintro rfl
  rcases h with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    simp [fAt, fLt, fEq, fConj, opair_inj, bk_succ_inj, bk_succ_ne, succ_ne_empty] at h

theorem BkAtom.ne_fEx (h : BkAtom φ i t u) : φ ≠ fEx χ := by
  rintro rfl
  rcases h with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    simp [fAt, fLt, fEq, fEx, opair_inj, bk_succ_inj, succ_ne_empty] at h

theorem BkAtom.unique {i' t' u' : V} (h : BkAtom φ i t u) (h' : BkAtom φ i' t' u') : i' = i ∧ t' = t ∧ u' = u := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, h, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp [fAt, fLt, fEq, opair_inj, bk_succ_inj, bk_succ_ne, succ_ne_empty] at h ⊢ <;> simp [h]

theorem fNeg_ne_fEx : fNeg φ ≠ fEx χ := fun h => by
  simp [fNeg, fEx, opair_inj, bk_succ_inj, bk_succ_ne] at h

theorem fConj_ne_fEx : fConj Φ ≠ fEx χ := fun h => by
  simp [fConj, fEx, opair_inj, bk_succ_inj, bk_succ_ne] at h

theorem fNeg_inj : fNeg φ = fNeg χ ↔ φ = χ := by simp [fNeg, opair_inj]

theorem fConj_inj {Ψ : V} : fConj Φ = fConj Ψ ↔ Φ = Ψ := by simp [fConj, opair_inj]

theorem fEx_inj : fEx φ = fEx χ ↔ φ = χ := by simp [fEx, opair_inj]

theorem bkSat_subset : bkSat M c P E φ ⊆ FinSeq M := fun s hs => by
  rw [bkSat, recT_eq, mem_sep] at hs; exact hs.1

theorem mem_bkSat : s ∈ bkSat M c P E φ ↔
    s ∈ FinSeq M ∧ BkSatStep M c P E φ (lam (tc φ) (bkSat M c P E)) s := by
  rw [bkSat, recT_eq, mem_sep]; rfl

theorem app_bkSat (h : χ ∈ tc φ) : app (lam (tc φ) (bkSat M c P E)) χ = bkSat M c P E χ := app_lam h (by prove_def)

theorem mem_bkSat_atom (hs : s ∈ FinSeq M) (h : BkAtom φ i t u) :
    s ∈ bkSat M c P E φ ↔ ∃ x y, BkVal c s t x ∧ BkVal c s u y ∧ BkHolds P E i x y := by
  rw [mem_bkSat, and_iff_right hs]
  constructor
  · rintro (⟨i', t', u', x, y, h1, h2⟩ | ⟨χ, h1, -⟩ | ⟨Φ, h1, -⟩ | ⟨χ, h1, -⟩)
    · obtain ⟨rfl, rfl, rfl⟩ := h.unique h1
      exact ⟨x, y, h2⟩
    · exact (h.ne_fNeg h1).elim
    · exact (h.ne_fConj h1).elim
    · exact (h.ne_fEx h1).elim
  · rintro ⟨x, y, h1⟩
    exact .inl ⟨i, t, u, x, y, h, h1⟩

theorem mem_bkSat_neg (hs : s ∈ FinSeq M) : s ∈ bkSat M c P E (fNeg φ) ↔ s ∉ bkSat M c P E φ := by
  rw [mem_bkSat, and_iff_right hs]
  have h0 := app_bkSat (M := M) (c := c) (P := P) (E := E) (show φ ∈ tc (fNeg φ) from opair_mem_tc)
  constructor
  · rintro (⟨i, t, u, x, y, h, -⟩ | ⟨χ, h, h1⟩ | ⟨Φ, h, -⟩ | ⟨χ, h, -⟩)
    · exact (h.ne_fNeg rfl).elim
    · obtain rfl := fNeg_inj.1 h
      rwa [h0] at h1
    · exact (fNeg_ne_fConj _ _ h).elim
    · exact (fNeg_ne_fEx h).elim
  · exact fun h => .inr (.inl ⟨φ, rfl, by rwa [h0]⟩)

theorem mem_bkSat_conj (hs : s ∈ FinSeq M) :
    s ∈ bkSat M c P E (fConj Φ) ↔ ∀ φ, φ ∈ Φ → s ∈ bkSat M c P E φ := by
  rw [mem_bkSat, and_iff_right hs]
  have h0 : ∀ φ, φ ∈ Φ → app (lam (tc (fConj Φ)) (bkSat M c P E)) φ = bkSat M c P E φ := fun φ hφ =>
    app_bkSat (tc_mono (show Φ ∈ tc (fConj Φ) from opair_mem_tc) _ (subset_tc _ _ hφ))
  constructor
  · rintro (⟨i, t, u, x, y, h, -⟩ | ⟨χ, h, h1⟩ | ⟨Φ, h, h1⟩ | ⟨χ, h, -⟩) φ hφ
    · exact (h.ne_fConj rfl).elim
    · exact (fNeg_ne_fConj _ _ h.symm).elim
    · obtain rfl := fConj_inj.1 h
      have := h1 φ hφ
      rwa [h0 φ hφ] at this
    · exact (fConj_ne_fEx h).elim
  · exact fun h => .inr (.inr (.inl ⟨Φ, rfl, fun φ hφ => by rw [h0 φ hφ]; exact h φ hφ⟩))

theorem mem_bkSat_ex (hs : s ∈ FinSeq M) :
    s ∈ bkSat M c P E (fEx φ) ↔ ∃ x, x ∈ M ∧ snoc s x ∈ bkSat M c P E φ := by
  rw [mem_bkSat, and_iff_right hs]
  have h0 := app_bkSat (M := M) (c := c) (P := P) (E := E) (show φ ∈ tc (fEx φ) from opair_mem_tc)
  constructor
  · rintro (⟨i, t, u, x, y, h, -⟩ | ⟨χ, h, h1⟩ | ⟨Φ, h, -⟩ | ⟨χ, h, h1⟩)
    · exact (h.ne_fEx rfl).elim
    · exact (fNeg_ne_fEx h.symm).elim
    · exact (fConj_ne_fEx h.symm).elim
    · obtain rfl := fEx_inj.1 h
      rwa [h0] at h1
  · exact fun h => .inr (.inr (.inr ⟨φ, rfl, by rwa [h0]⟩))

/-- A set that is not a formula is false. -/
theorem not_mem_bkSat (h1 : ∀ i t u, ¬ BkAtom φ i t u) (h2 : ∀ χ, φ ≠ fNeg χ) (h3 : ∀ Φ, φ ≠ fConj Φ)
    (h4 : ∀ χ, φ ≠ fEx χ) : s ∉ bkSat M c P E φ := fun h => by
  rcases (mem_bkSat.1 h).2 with ⟨i, t, u, x, y, h, -⟩ | ⟨χ, h, -⟩ | ⟨Φ, h, -⟩ | ⟨χ, h, -⟩
  · exact h1 _ _ _ h
  · exact h2 _ h
  · exact h3 _ h
  · exact h4 _ h

/-! ### The structure `(γ, A, <)` -/

theorem isTruth_bkTr (γ A : V) : IsTruth (bkTr γ A) :=
  ⟨by prove_def, fun _ => mem_bkSat_neg (empty_mem_FinSeq _), fun _ => mem_bkSat_conj (empty_mem_FinSeq _)⟩

theorem bkVal_bkCst {α x : V} : BkVal c s (bkCst α) x ↔ opair α x ∈ c := by simp [BkVal]

theorem bkVal_bkVar {k x : V} : BkVal c s (bkVar k) x ↔ opair k x ∈ s := by simp [BkVal]

theorem opair_mem_ident {α x : V} : opair α x ∈ lam γ (fun α => α) ↔ α ∈ γ ∧ x = α := by
  rw [mem_lam (F := fun α : V => α) (by prove_def)]
  constructor
  · rintro ⟨β, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact ⟨h1, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨x, h, rfl⟩

/-- The sentence `P(c_α)` says that `α ∈ A`. -/
theorem bkTr_fAt {A α : V} (hα : α ∈ γ) : bkTr γ A (fAt (bkCst α)) ↔ α ∈ A := by
  rw [bkTr, mem_bkSat_atom (empty_mem_FinSeq _) (.inl ⟨rfl, rfl, rfl⟩)]
  simp only [bkVal_bkCst, opair_mem_ident, BkHolds]
  constructor
  · rintro ⟨x, y, ⟨-, rfl⟩, -, ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact h
    all_goals exact (bk_succ_ne _ h).elim
  · exact fun h => ⟨α, α, ⟨hα, rfl⟩, ⟨hα, rfl⟩, .inl ⟨trivial, h⟩⟩

/-- The sentence `E(c_α, c_β)` says that `α < β`. -/
theorem bkTr_fLt {A α β : V} (hα : α ∈ γ) (hβ : β ∈ γ) : bkTr γ A (fLt (bkCst α) (bkCst β)) ↔ α ∈ β := by
  rw [bkTr, mem_bkSat_atom (empty_mem_FinSeq _) (.inr (.inl ⟨rfl, rfl⟩))]
  simp only [bkVal_bkCst, opair_mem_ident, BkHolds]
  constructor
  · rintro ⟨x, y, ⟨-, rfl⟩, ⟨-, rfl⟩, ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact (succ_ne_empty _ h).elim
    · have := ((mem_sep (P := fun z => pfst z ∈ psnd z)).1 h).2
      rwa [pfst_opair, psnd_opair] at this
    · exact (bk_succ_ne _ (succ_inj h)).elim
  · refine fun h => ⟨α, β, ⟨hα, rfl⟩, ⟨hβ, rfl⟩, .inr (.inl ⟨trivial, (mem_sep (P := fun z => pfst z ∈ psnd z)).2
      ⟨opair_mem_prod.2 ⟨hα, hβ⟩, ?_⟩⟩)⟩
    rwa [pfst_opair, psnd_opair]

theorem bkStr_ident {A : V} (hγ : ∃ α, α ∈ γ) (hA : A ⊆ γ) :
    BkStr γ γ (lam γ fun α => α) A (sep (prod γ γ) fun z => pfst z ∈ psnd z) :=
  ⟨hγ, (isFn_lam _ (by prove_def)).isFunc fun α hα => by rwa [app_lam hα (by prove_def)], hA,
    fun _ h => ((mem_sep (P := fun z => pfst z ∈ psnd z)).1 h).1⟩

/-- A theory whose sentences are true in `(γ, A, <)` has a model. -/
theorem BkMod.of_bkTr {A T : V} (hγ : ∃ α, α ∈ γ) (hA : A ⊆ γ) (h : ∀ φ, φ ∈ T → bkTr γ A φ) : BkMod γ T :=
  ⟨_, _, _, _, bkStr_ident hγ hA, h⟩

end Defs

/-! ### Absoluteness -/

section EndEmb

variable {W : Type v} [L.Structure W] [IsZF W] [IsZF V] (e : EndEmb W V)

theorem _root_.SetModel.EndEmb.bk_opair_eq {t x : W} {a : V} (h : e x = opair (e t) a) :
    ∃ b, x = opair t b ∧ a = e b := e.eq_opair h

theorem _root_.SetModel.EndEmb.bk_opair_opair_eq {t x : W} {a b : V} (h : e x = opair (e t) (opair a b)) :
    ∃ a' b', x = opair t (opair a' b') ∧ a = e a' ∧ b = e b' := by
  obtain ⟨y, rfl, h1⟩ := e.eq_opair h
  obtain ⟨y, z, rfl, h2, h3⟩ := e.opair_eq h1.symm
  exact ⟨y, z, rfl, h2, h3⟩

theorem _root_.SetModel.EndEmb.bkVal_iff {c s t : W} {x : V} :
    BkVal (e c) (e s) (e t) x ↔ ∃ y, x = e y ∧ BkVal c s t y := by
  constructor
  · rintro (⟨α, h, h1⟩ | ⟨α, h, h1⟩)
    · obtain ⟨α, x, h2, rfl, rfl⟩ := e.opair_mem.1 h1
      exact ⟨x, rfl, .inl ⟨α, e.inj (h.trans (e.map_bkCst α).symm), h2⟩⟩
    · obtain ⟨α, x, h2, rfl, rfl⟩ := e.opair_mem.1 h1
      exact ⟨x, rfl, .inr ⟨α, e.inj (h.trans (e.map_bkVar α).symm), h2⟩⟩
  · rintro ⟨x, rfl, ⟨α, rfl, h⟩ | ⟨α, rfl, h⟩⟩
    · exact .inl ⟨e α, e.map_bkCst α, by rwa [← e.map_opair, e.mem_iff]⟩
    · exact .inr ⟨e α, e.map_bkVar α, by rwa [← e.map_opair, e.mem_iff]⟩

theorem _root_.SetModel.EndEmb.bkAtom_iff {φ : W} {i t u : V} :
    BkAtom (e φ) i t u ↔ ∃ i' t' u', i = e i' ∧ t = e t' ∧ u = e u' ∧ BkAtom φ i' t' u' := by
  constructor
  · rintro (⟨rfl, h, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · obtain ⟨b, h1, rfl⟩ := e.eq_opair (x := φ) (t := ∅) (by rw [e.map_empty]; exact h)
      exact ⟨∅, b, b, e.map_empty.symm, rfl, rfl, .inl ⟨rfl, h1, rfl⟩⟩
    · obtain ⟨a, b, h1, rfl, rfl⟩ := e.bk_opair_opair_eq (t := succ (succ (succ ∅))) (by simpa [fLt] using h)
      exact ⟨succ ∅, a, b, by simp, rfl, rfl, .inr (.inl ⟨rfl, h1⟩)⟩
    · obtain ⟨a, b, h1, rfl, rfl⟩ := e.bk_opair_opair_eq (t := succ (succ (succ (succ ∅)))) (by simpa [fEq] using h)
      exact ⟨succ (succ ∅), a, b, by simp, rfl, rfl, .inr (.inr ⟨rfl, h1⟩)⟩
  · rintro ⟨i, t, u, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl ⟨e.map_empty, e.map_fAt _, rfl⟩
    · exact .inr (.inl ⟨by simp, e.map_fLt _ _⟩)
    · exact .inr (.inr ⟨by simp, e.map_fEq _ _⟩)

theorem _root_.SetModel.EndEmb.bkHolds_iff {P E i x y : W} :
    BkHolds (e P) (e E) (e i) (e x) (e y) ↔ BkHolds P E i x y := by
  unfold BkHolds
  rw [← e.map_empty, ← e.map_succ, ← e.map_succ, ← e.map_opair]
  simp only [e.eq_iff, e.mem_iff]

theorem _root_.SetModel.EndEmb.bkSatStep_iff {M c P E φ g s : W} :
    BkSatStep (e M) (e c) (e P) (e E) (e φ) (e g) (e s) ↔ BkSatStep M c P E φ g s := by
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · constructor
    · rintro ⟨i, t, u, x, y, h1, h2, h3, h4⟩
      obtain ⟨i, t, u, rfl, rfl, rfl, h1'⟩ := e.bkAtom_iff.1 h1
      obtain ⟨x, rfl, h2'⟩ := e.bkVal_iff.1 h2
      obtain ⟨y, rfl, h3'⟩ := e.bkVal_iff.1 h3
      exact ⟨i, t, u, x, y, h1', h2', h3', e.bkHolds_iff.1 h4⟩
    · rintro ⟨i, t, u, x, y, h1, h2, h3, h4⟩
      exact ⟨e i, e t, e u, e x, e y, e.bkAtom_iff.2 ⟨i, t, u, rfl, rfl, rfl, h1⟩, e.bkVal_iff.2 ⟨x, rfl, h2⟩,
        e.bkVal_iff.2 ⟨y, rfl, h3⟩, e.bkHolds_iff.2 h4⟩
  · constructor
    · rintro ⟨χ, h, h1⟩
      obtain ⟨χ, h2, rfl⟩ := e.bk_opair_eq (t := succ ∅) (by simpa [fNeg] using h)
      exact ⟨χ, h2, by rwa [← e.map_app, e.mem_iff] at h1⟩
    · rintro ⟨χ, rfl, h1⟩
      exact ⟨e χ, e.map_fNeg χ, by rwa [← e.map_app, e.mem_iff]⟩
  · constructor
    · rintro ⟨Φ, h, h1⟩
      obtain ⟨Φ, h2, rfl⟩ := e.bk_opair_eq (t := succ (succ ∅)) (by simpa [fConj] using h)
      exact ⟨Φ, h2, fun χ hχ => by have := h1 _ (e.mem_iff.2 hχ); rwa [← e.map_app, e.mem_iff] at this⟩
    · rintro ⟨Φ, rfl, h1⟩
      exact ⟨e Φ, e.map_fConj Φ, e.forall_mem.2 fun χ hχ => by rw [← e.map_app, e.mem_iff]; exact h1 χ hχ⟩
  · constructor
    · rintro ⟨χ, h, h1⟩
      obtain ⟨χ, h2, rfl⟩ := e.bk_opair_eq (t := succ (succ (succ (succ (succ ∅))))) (by simpa [fEx] using h)
      obtain ⟨x, hx, h1⟩ := e.exists_mem.1 h1
      exact ⟨χ, h2, x, hx, by rwa [← e.map_snoc, ← e.map_app, e.mem_iff] at h1⟩
    · rintro ⟨χ, rfl, x, hx, h1⟩
      exact ⟨e χ, e.map_fEx χ, e x, e.mem_iff.2 hx, by rwa [← e.map_snoc, ← e.map_app, e.mem_iff]⟩

/-- Satisfaction is absolute. -/
theorem _root_.SetModel.EndEmb.map_bkSat (M c P E φ : W) :
    e (bkSat M c P E φ) = bkSat (e M) (e c) (e P) (e E) (e φ) :=
  e.map_recT (fun φ g => by
    rw [e.map_sep (P' := BkSatStep (e M) (e c) (e P) (e E) (e φ) (e g)) fun s _ => e.bkSatStep_iff,
      e.map_FinSeq]) φ

theorem _root_.SetModel.EndEmb.bkStr_iff {γ M c P E : W} :
    BkStr (e γ) (e M) (e c) (e P) (e E) ↔ BkStr γ M c P E := by
  unfold BkStr
  rw [e.isFunc_iff, e.subset_iff, ← e.map_prod, e.subset_iff]
  refine and_congr_left fun _ => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ⟨e x, e.mem_iff.2 hx⟩⟩
  obtain ⟨x, hx, -⟩ := e.mem_map.1 hx
  exact ⟨x, hx⟩

/-- A theory that has a model in a transitive model of set theory has a model. -/
theorem _root_.SetModel.EndEmb.bkMod {γ T : W} (h : BkMod γ T) : BkMod (e γ) (e T) := by
  obtain ⟨M, c, P, E, h1, h2⟩ := h
  refine ⟨e M, e c, e P, e E, e.bkStr_iff.2 h1, e.forall_mem.2 fun φ hφ => ?_⟩
  rw [← e.map_bkSat, ← e.map_empty, e.mem_iff]
  exact h2 φ hφ

/-- The truth in `(γ, A, <)` is absolute. -/
theorem _root_.SetModel.EndEmb.bkTr_iff {γ A φ : W} : bkTr (e γ) (e A) (e φ) ↔ bkTr γ A φ := by
  have h1 : e (lam γ fun α => α) = lam (e γ) fun α => α := e.map_lam (fun _ _ => rfl)
  have h2 : e (sep (prod γ γ) fun z => pfst z ∈ psnd z) = sep (prod (e γ) (e γ)) fun z => pfst z ∈ psnd z := by
    rw [e.map_sep (P' := fun z => pfst z ∈ psnd z) fun z _ => by rw [← e.map_pfst, ← e.map_psnd, e.mem_iff],
      e.map_prod]
  rw [bkTr, bkTr, ← h1, ← h2, ← e.map_bkSat, ← e.map_empty, e.mem_iff]

end EndEmb

end Woodin2019
