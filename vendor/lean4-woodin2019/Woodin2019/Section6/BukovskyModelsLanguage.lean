module

public import Woodin2019.Section6.BukovskyLogic
public import Woodin2019.Section1.InnerModelsHereditary
public import Woodin2019.Section2.CountableTransfer

/-!
# The infinitary language of the proof of Bukovský's theorem

For an infinite ordinal `γ`, the language `L_{γ⁺,ω}` of the proof of Theorem 6.5 has a constant `c_α` for every ordinal
`α < γ`, a unary predicate `P`, a binary predicate `E`, equality, negations, conjunctions of at most `γ` formulas, and
quantifiers. Disjunctions and universal quantifiers are abbreviations.

The variables are `v_0, v_1, …`. In a formula whose free variables are among `v_0, …, v_{m-1}`, the quantifier binds the
variable `v_m`: the formula `∃ φ` of level `m` is the formula `∃ v_m φ`, for a formula `φ` of level `m + 1`. Every
formula of `L_{γ⁺,ω}` with finitely many free variables has this form after a change of its bound variables. A sentence
is a formula of level `0`.

* `bkCst α`, `bkVar k`: the terms `c_α` and `v_k`.
* `fAt t`, `fLt t u`, `fEq t u`, `fNeg φ`, `fConj Φ`, `fEx φ`: the formulas `P(t)`, `E(t, u)`, `t = u`, `¬φ`, `⋀Φ` and
  `∃ φ`.
* `BkForm γ m φ`: the set `φ` is a formula of level `m`. The definition says that a set `X` of pairs of a level and a
  formula witnesses the construction of `φ`.
* `bkS γ`: the set of the sentences; `mem_bkS`: it contains all sentences, since they belong to `H(γ⁺)`.
* `isLang_bkS`: the closure of the set of the sentences.
* `EndEmb.bkForm`, `EndEmb.map_bkS_subset`: the formulas and the sentences of a transitive model are formulas and
  sentences.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-! ### Terms and formulas -/

/-- The constant `c_α`. -/
noncomputable def bkCst (α : V) : V := opair ∅ α

/-- The variable `v_k`. -/
noncomputable def bkVar (k : V) : V := opair (succ ∅) k

/-- The formula `t = u`. -/
noncomputable def fEq (t u : V) : V := opair (succ (succ (succ (succ ∅)))) (opair t u)

/-- The formula `∃ φ`, which binds the variable `v_m` in a formula of level `m`. -/
noncomputable def fEx (φ : V) : V := opair (succ (succ (succ (succ (succ ∅))))) φ

@[defn] protected theorem DT.bkCst {f : (Fin n → V) → V} (hf : DT f) : DT fun c => bkCst (f c) := by
  unfold bkCst; prove_def

@[defn] protected theorem DT.bkVar {f : (Fin n → V) → V} (hf : DT f) : DT fun c => bkVar (f c) := by
  unfold bkVar; prove_def

@[defn] protected theorem DT.fEq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => fEq (f c) (g c) := by unfold fEq; prove_def

@[defn] protected theorem DT.fEx {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fEx (f c) := by
  unfold fEx; prove_def

theorem bk_succ_inj {x y : V} : succ x = succ y ↔ x = y := ⟨succ_inj, congrArg _⟩

theorem bk_succ_ne (x : V) : (∅ : V) ≠ succ x := (succ_ne_empty x).symm

@[simp] theorem bkCst_inj {α β : V} : bkCst α = bkCst β ↔ α = β := by simp [bkCst, opair_inj]

@[simp] theorem bkVar_inj {k l : V} : bkVar k = bkVar l ↔ k = l := by simp [bkVar, opair_inj]

@[simp] theorem bkCst_ne_bkVar (α k : V) : bkCst α ≠ bkVar k := fun h => bk_succ_ne _ (opair_inj.1 h).1

@[simp] theorem bkVar_ne_bkCst (k α : V) : bkVar k ≠ bkCst α := (bkCst_ne_bkVar α k).symm

/-- `t` is a term of level `m`: a constant `c_α` for `α < γ`, or a variable `v_k` for `k < m`. -/
def BkTerm (γ m t : V) : Prop := (∃ α, α ∈ γ ∧ t = bkCst α) ∨ ∃ k, k ∈ m ∧ t = bkVar k

@[defn] protected theorem DP.bkTerm {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => BkTerm (f c) (g c) (h c) := by unfold BkTerm; prove_def

/-- The set `ψ` is an atomic formula of level `m`, or it is built in one step from formulas `χ` with a level `l` such
that `(l, χ) ∈ X`. -/
def BkStepForm (γ X m ψ : V) : Prop :=
  (∃ t, BkTerm γ m t ∧ ψ = fAt t) ∨ (∃ t u, (BkTerm γ m t ∧ BkTerm γ m u) ∧ ψ = fLt t u) ∨
  (∃ t u, (BkTerm γ m t ∧ BkTerm γ m u) ∧ ψ = fEq t u) ∨ (∃ χ, opair m χ ∈ X ∧ ψ = fNeg χ) ∨
  (∃ Φ, (Φ ≼ᶜ γ ∧ ∀ χ, χ ∈ Φ → opair m χ ∈ X) ∧ ψ = fConj Φ) ∨ ∃ χ, opair (succ m) χ ∈ X ∧ ψ = fEx χ

@[defn] protected theorem DP.bkStepForm {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => BkStepForm (f c) (g c) (h c) (k c) := by unfold BkStepForm; prove_def

/-- The set `φ` is a formula of level `m` of the language `L_{γ⁺,ω}` with the constants `c_α` for `α < γ`. -/
def BkForm (γ m φ : V) : Prop :=
  ∃ X, opair m φ ∈ X ∧ ∀ w, w ∈ X → ∃ l ψ, w = opair l ψ ∧ BkStepForm γ X l ψ

@[defn] protected theorem DP.bkForm {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => BkForm (f c) (g c) (h c) := by unfold BkForm; prove_def

/-- The set `S_N` of the sentences of the language, if it is defined in `N`. -/
noncomputable def bkS (γ : V) : V := sep (Hc (cardSucc γ)) (BkForm γ ∅)

@[defn] protected theorem DT.bkS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => bkS (f c) := by
  unfold bkS; prove_def

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.fAt (hf : UT f) : UT fun A c => fAt (f A c) := by unfold Woodin2019.fAt; prove_up

@[defnu] protected theorem UT.fLt (hf : UT f) (hg : UT g) : UT fun A c => fLt (f A c) (g A c) := by
  unfold Woodin2019.fLt; prove_up

@[defnu] protected theorem UT.fNeg (hf : UT f) : UT fun A c => fNeg (f A c) := by unfold Woodin2019.fNeg; prove_up

@[defnu] protected theorem UT.fConj (hf : UT f) : UT fun A c => fConj (f A c) := by
  unfold Woodin2019.fConj; prove_up

@[defnu] protected theorem UT.fEq (hf : UT f) (hg : UT g) : UT fun A c => fEq (f A c) (g A c) := by
  unfold Woodin2019.fEq; prove_up

@[defnu] protected theorem UT.fEx (hf : UT f) : UT fun A c => fEx (f A c) := by unfold Woodin2019.fEx; prove_up

@[defnu] protected theorem UT.bkCst (hf : UT f) : UT fun A c => bkCst (f A c) := by
  unfold Woodin2019.bkCst; prove_up

@[defnu] protected theorem UT.bkVar (hf : UT f) : UT fun A c => bkVar (f A c) := by
  unfold Woodin2019.bkVar; prove_up

@[defnu] protected theorem UP.bkForm (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => BkForm (f A c) (g A c) (h A c) := by unfold BkForm BkStepForm BkTerm; prove_up

@[defnu] protected theorem UT.bkS (hf : UT f) : UT fun A c => bkS (f A c) := by
  unfold Woodin2019.bkS Hc; prove_up

end Uniform

/-! ### The construction of formulas -/

variable {γ m X Y φ ψ Φ t : V}

theorem BkStepForm.mono (h : BkStepForm γ X m ψ) (hX : X ⊆ Y) : BkStepForm γ Y m ψ := by
  rcases h with h | h | h | ⟨χ, h, e⟩ | ⟨Φ, h, e⟩ | ⟨χ, h, e⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl ⟨χ, hX _ h, e⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨Φ, ⟨h.1, fun χ hχ => hX _ (h.2 χ hχ)⟩, e⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨χ, hX _ h, e⟩))))

/-- A formula is built in one step from formulas, in a set of formulas. -/
theorem BkForm.step (h : BkForm γ m φ) : ∃ X, (∀ l ψ, opair l ψ ∈ X → BkForm γ l ψ) ∧ BkStepForm γ X m φ := by
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨l, ψ, e, h3⟩ := h2 _ h1
  obtain ⟨rfl, rfl⟩ := opair_inj.1 e
  exact ⟨X, fun l ψ h => ⟨X, h, h2⟩, h3⟩

/-- A set that is built in one step from the formulas of a set is a formula. -/
theorem BkForm.of_step (h : ∀ w, w ∈ X → ∃ l ψ, w = opair l ψ ∧ BkStepForm γ X l ψ) (h' : BkStepForm γ X m φ) :
    BkForm γ m φ := by
  have hX : X ⊆ X ∪ upair (opair m φ) (opair m φ) := fun _ h => mem_union.2 (.inl h)
  refine ⟨X ∪ upair (opair m φ) (opair m φ), mem_union.2 (.inr (mem_upair.2 (.inl rfl))), fun w hw => ?_⟩
  rcases mem_union.1 hw with hw | hw
  · obtain ⟨l, ψ, e, h1⟩ := h w hw
    exact ⟨l, ψ, e, h1.mono hX⟩
  · rw [mem_upair, or_self] at hw
    exact ⟨m, φ, hw, h'.mono hX⟩

theorem BkForm.atom (h : BkStepForm γ ∅ m φ) : BkForm γ m φ :=
  .of_step (X := ∅) (fun w hw => (notMem_empty w hw).elim) h

theorem BkForm.fAt (h : BkTerm γ m t) : BkForm γ m (fAt t) := .atom (.inl ⟨t, h, rfl⟩)

theorem BkForm.fNeg (h : BkForm γ m φ) : BkForm γ m (fNeg φ) :=
  let ⟨_, h1, h2⟩ := h; .of_step h2 (.inr (.inr (.inr (.inl ⟨φ, h1, rfl⟩))))

theorem BkForm.fEx (h : BkForm γ (succ m) φ) : BkForm γ m (fEx φ) :=
  let ⟨_, h1, h2⟩ := h; .of_step h2 (.inr (.inr (.inr (.inr (.inr ⟨φ, h1, rfl⟩)))))

end Defs

section ZFC

variable [IsZFC V] {γ m φ Φ : V}

theorem BkForm.fConj (hΦ : Φ ≼ᶜ γ) (h : ∀ φ, φ ∈ Φ → BkForm γ m φ) : BkForm γ m (fConj Φ) := by
  obtain ⟨f, hf, h1⟩ := exists_fn (R := fun φ X => opair m φ ∈ X ∧ ∀ w, w ∈ X → ∃ l ψ, w = opair l ψ ∧
    BkStepForm γ X l ψ) Φ h
  have hd : DT fun c : Fin 1 → V => app f (c 0) := by prove_def
  have hX : ∀ φ, φ ∈ Φ → app f φ ⊆ bigU Φ (app f) := fun φ hφ w hw => (mem_bigU hd).2 ⟨φ, hφ, hw⟩
  refine .of_step (X := bigU Φ (app f)) (fun w hw => ?_) (.inr (.inr (.inr (.inr (.inl ⟨Φ, ⟨hΦ, fun φ hφ =>
    hX φ hφ _ (h1 φ hφ).1⟩, rfl⟩)))))
  obtain ⟨φ, hφ, hw⟩ := (mem_bigU hd).1 hw
  obtain ⟨l, ψ, e, h2⟩ := (h1 φ hφ).2 w hw
  exact ⟨l, ψ, e, h2.mono (hX φ hφ)⟩

theorem bk_sizeLt_iff (hγ : omega ⊆ γ) : SizeLt Φ (cardSucc γ) ↔ Φ ≼ᶜ γ := by
  obtain ⟨-, h1⟩ := cardSucc_spec (leC_of_subset hγ)
  constructor
  · rintro ⟨α, hα, h⟩; exact h.trans ((h1 α).1 hα).2
  · intro h
    obtain ⟨κ, hκ, h2, h3⟩ := exists_card Φ
    exact ⟨κ, (h1 κ).2 ⟨hκ.1, h3.trans h⟩, h2⟩

/-- The formulas are hereditarily of size at most `γ`. -/
theorem BkForm.mem_Hc (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hm : m ∈ (omega : V)) (h : BkForm γ m φ) :
    φ ∈ Hc (cardSucc γ) := by
  obtain ⟨hr, hω⟩ := isReg_cardSucc hγ
  have hL := hr.1
  have hω' := hr.isCard.1.1 _ hω
  have hord : ∀ {α : V}, α ∈ cardSucc γ → α ∈ Hc (cardSucc γ) := fun h => ord_mem_Hc hr.isCard hω' h
  have hγ' := mem_cardSucc_self hγo hγ
  have hnat : ∀ {k : V}, k ∈ (omega : V) → k ∈ Hc (cardSucc γ) := fun h => hord (hω' _ h)
  have h0 : (∅ : V) ∈ omega := empty_mem_omega
  have hterm : ∀ {m t : V}, m ∈ (omega : V) → BkTerm γ m t → t ∈ Hc (cardSucc γ) := fun hm ht => by
    rcases ht with ⟨α, hα, rfl⟩ | ⟨k, hk, rfl⟩
    · exact opair_mem_Hc hr hω (hnat h0) (hord (hL.1.trans hα hγ'))
    · exact opair_mem_Hc hr hω (hnat (succ_mem_omega h0)) (hnat (mem_omega_subset hm k hk))
  have key : ∀ m, m ∈ (omega : V) → BkForm γ m φ → φ ∈ Hc (cardSucc γ) := by
    refine tc_induction (P := fun φ => ∀ m, m ∈ (omega : V) → BkForm γ m φ → φ ∈ Hc (cardSucc γ))
      (fun φ ih m hm h => ?_) φ
    obtain ⟨X, hX, hs⟩ := h.step
    clear h
    have h1 := succ_mem_omega h0
    have h2 := succ_mem_omega h1
    have h3 := succ_mem_omega h2
    have h4 := succ_mem_omega h3
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, u, ht, rfl⟩ | ⟨t, u, ht, rfl⟩ | ⟨χ, h, rfl⟩ | ⟨Φ, h, rfl⟩ | ⟨χ, h, rfl⟩
    · exact opair_mem_Hc hr hω (hnat h0) (hterm hm ht)
    · exact opair_mem_Hc hr hω (hnat h3) (opair_mem_Hc hr hω (hterm hm ht.1) (hterm hm ht.2))
    · exact opair_mem_Hc hr hω (hnat h4) (opair_mem_Hc hr hω (hterm hm ht.1) (hterm hm ht.2))
    · exact opair_mem_Hc hr hω (hnat h1) (ih χ opair_mem_tc m hm (hX _ _ h))
    · refine opair_mem_Hc hr hω (hnat h2) (mem_Hc_of_subset hr hω (fun χ hχ => ?_) ((bk_sizeLt_iff hγ).2 h.1))
      exact ih χ (tc_mono opair_mem_tc _ (subset_tc _ _ hχ)) m hm (hX _ _ (h.2 χ hχ))
    · exact opair_mem_Hc hr hω (hnat (succ_mem_omega h4)) (ih χ opair_mem_tc _ (succ_mem_omega hm) (hX _ _ h))
  exact key m hm h

/-- The set `bkS γ` contains all sentences of the language. -/
theorem mem_bkS (hγ : omega ⊆ γ) (hγo : IsOrd γ) : φ ∈ bkS γ ↔ BkForm γ ∅ φ :=
  (mem_sep).trans (and_iff_right_of_imp fun h => h.mem_Hc hγ hγo empty_mem_omega)

/-- The set of the sentences is closed under negations and under conjunctions of at most `γ` sentences. -/
theorem isLang_bkS (hγ : omega ⊆ γ) (hγo : IsOrd γ) : IsLang (bkS γ) (cardSucc γ) := by
  refine ⟨⟨fConj ∅, (mem_bkS hγ hγo).2 (.fConj (leC_of_subset fun x hx => (notMem_empty x hx).elim)
    fun φ hφ => (notMem_empty φ hφ).elim)⟩, fun φ h => ?_, fun Φ h1 h2 => ?_⟩
  · exact (mem_bkS hγ hγo).2 ((mem_bkS hγ hγo).1 h).fNeg
  · exact (mem_bkS hγ hγo).2 (.fConj ((bk_sizeLt_iff hγ).1 h2) fun φ hφ => (mem_bkS hγ hγo).1 (h1 φ hφ))

/-- The atomic sentence `P(c_α)`. -/
theorem fAt_bkCst_mem {α : V} (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hα : α ∈ γ) : fAt (bkCst α) ∈ bkS γ :=
  (mem_bkS hγ hγo).2 (.fAt (.inl ⟨α, hα, rfl⟩))

/-- The transitive closure of a sentence has size at most `γ`. -/
theorem tc_leC_of_mem_bkS (hγ : omega ⊆ γ) (h : φ ∈ bkS γ) : tc φ ≼ᶜ γ := by
  have h1 := (mem_Hc_iff_tc (isReg_cardSucc hγ).1.isCard).1 ((mem_sep).1 h).1
  refine (leC_of_subset ?_).trans ((bk_sizeLt_iff hγ).1 h1)
  exact tc_mono (subset_tc _ _ (mem_upair.2 (.inl rfl)))

end ZFC

section EndEmb

variable {W : Type v} [L.Structure W] [IsZF W] [IsZF V] (e : EndEmb W V)

@[simp] theorem _root_.SetModel.EndEmb.map_bkCst (α : W) : e (bkCst α) = bkCst (e α) := by simp [bkCst]

@[simp] theorem _root_.SetModel.EndEmb.map_bkVar (α : W) : e (bkVar α) = bkVar (e α) := by simp [bkVar]

@[simp] theorem _root_.SetModel.EndEmb.map_fEq (t u : W) : e (fEq t u) = fEq (e t) (e u) := by simp [fEq]

@[simp] theorem _root_.SetModel.EndEmb.map_fEx (φ : W) : e (fEx φ) = fEx (e φ) := by simp [fEx]

theorem _root_.SetModel.EndEmb.bkTerm {γ m t : W} (h : BkTerm γ m t) : BkTerm (e γ) (e m) (e t) := by
  rcases h with ⟨α, hα, rfl⟩ | ⟨k, hk, rfl⟩
  · exact .inl ⟨e α, e.mem_iff.2 hα, e.map_bkCst α⟩
  · exact .inr ⟨e k, e.mem_iff.2 hk, e.map_bkVar k⟩

/-- A formula of a transitive model is a formula. -/
theorem _root_.SetModel.EndEmb.bkForm {γ m φ : W} (h : BkForm γ m φ) : BkForm (e γ) (e m) (e φ) := by
  obtain ⟨X, h1, h2⟩ := h
  refine ⟨e X, by rw [← e.map_opair]; exact e.mem_iff.2 h1, e.forall_mem.2 fun w hw => ?_⟩
  obtain ⟨l, ψ, rfl, h3⟩ := h2 w hw
  refine ⟨e l, e ψ, e.map_opair l ψ, ?_⟩
  have hX : ∀ {l χ : W}, opair l χ ∈ X → opair (e l) (e χ) ∈ e X := fun h => by
    rw [← e.map_opair]; exact e.mem_iff.2 h
  rcases h3 with ⟨t, ht, rfl⟩ | ⟨t, u, ht, rfl⟩ | ⟨t, u, ht, rfl⟩ | ⟨χ, h, rfl⟩ | ⟨Φ, h, rfl⟩ | ⟨χ, h, rfl⟩
  · exact .inl ⟨e t, e.bkTerm ht, e.map_fAt t⟩
  · exact .inr (.inl ⟨e t, e u, ⟨e.bkTerm ht.1, e.bkTerm ht.2⟩, e.map_fLt t u⟩)
  · exact .inr (.inr (.inl ⟨e t, e u, ⟨e.bkTerm ht.1, e.bkTerm ht.2⟩, e.map_fEq t u⟩))
  · exact .inr (.inr (.inr (.inl ⟨e χ, hX h, e.map_fNeg χ⟩)))
  · obtain ⟨⟨i, hi⟩, h⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨e Φ, ⟨⟨e i, e.isInj_iff.2 hi⟩, e.forall_mem.2 fun χ hχ => hX (h χ hχ)⟩,
      e.map_fConj Φ⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨e χ, by rw [← e.map_succ]; exact hX h, e.map_fEx χ⟩))))

end EndEmb

/-- The sentences of a transitive model are sentences. -/
theorem _root_.SetModel.EndEmb.map_bkS_subset {W : Type v} [L.Structure W] [IsZFC W] [IsZFC V] (e : EndEmb W V)
    {γ T : W} (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hT : T ⊆ bkS γ) : e T ⊆ bkS (e γ) := by
  refine e.forall_mem.2 fun φ hφ => ?_
  refine (mem_bkS (by rw [← e.map_omega]; exact e.subset_iff.2 hγ) (e.isOrd_iff.2 hγo)).2 ?_
  have h := e.bkForm ((mem_bkS hγ hγo).1 (hT φ hφ))
  rwa [e.map_empty] at h

end Woodin2019
