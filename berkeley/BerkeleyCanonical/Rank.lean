module

public import BerkeleyCanonical.Clubs
public import SetModel.SetTheory.Collapse

/-!
# Galvin–Hajnal rank

The Galvin–Hajnal order and the internal rank of a function in `(G_{<κ}, <_GH)`, as used in
Definition 2.1 of the Berkeley Inner Model Theory Group, *A canonical model of set theory*
(December 28, 2026). The rank is defined by recursion on the well-founded relation `<_GH` once
that relation is known to be well-founded; the recursive clause itself is first-order, and is
evaluated by recursion on codes so that later separation is legitimate.

The ambient theory is ZFC, matching Section 2 of the paper.
-/

@[expose] public section

open Classical

set_option maxHeartbeats 800000

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### The Galvin–Hajnal order -/

/-- A member of `G`: a function `P_{ω₁}(X) → Ord`. -/
def IsGFn (X f : V) : Prop :=
  IsFn f (Pomega1 X) ∧ ∀ a, a ∈ Pomega1 X → IsOrd (app f a)

@[defn] theorem DP.isGFn {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsGFn (f c) (g c) := by unfold IsGFn; prove_def

/-- The value of `f` at the trace of `a` on the support `X`. -/
noncomputable def gap (X f a : V) : V := app f (a ∩ X)

@[defn] theorem DT.gapFn {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => gap (f c) (g c) (h c) := by unfold BerkeleyCanonical.gap; prove_def

/-- `f ∈ G_{<κ}`: the support has size less than `κ`. -/
def Below (κ X f : V) : Prop := IsGFn X f ∧ SizeLt X κ

@[defn] theorem DP.below {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => Below (f c) (g c) (h c) := by unfold Below; prove_def

/-- Comparison of two functions on a club. -/
def GHCmp (R : V → V → Prop) (X f Y g : V) : Prop :=
  Club (X ∪ Y) fun a => R (gap X f a) (gap Y g a)

/-- `f <_GH g`. -/
def GHLt (X f Y g : V) : Prop := GHCmp (· ∈ ·) X f Y g

/-- `f ≤_GH g`. -/
def GHLe (X f Y g : V) : Prop := GHCmp (fun α β => α ∈ β ∨ α = β) X f Y g

@[defn] theorem DP.ghLt {n : ℕ} {f g h k : (Fin n → V) → V}
    (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => GHLt (f c) (g c) (h c) (k c) := by
  unfold GHLt GHCmp Club; prove_def

@[defn] theorem DP.ghLe {n : ℕ} {f g h k : (Fin n → V) → V}
    (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => GHLe (f c) (g c) (h c) (k c) := by
  unfold GHLe GHCmp Club; prove_def

theorem GHLe.refl {X f : V} (_hf : IsGFn X f) : GHLe X f X f :=
  Club.of_all fun _ _ => .inr rfl

theorem GHLt.le {X f Y g : V} (h : GHLt X f Y g) : GHLe X f Y g :=
  h.mono fun _ _ h => .inl h

/-- The constant function with value `α` and empty support. -/
noncomputable def constFn (α : V) : V :=
  lam (Pomega1 ∅) fun _ => α

theorem isGFn_const {α : V} (hα : IsOrd α) : IsGFn ∅ (constFn α) := by
  refine ⟨isFn_lam _, fun a ha => ?_⟩
  rw [constFn, app_lam ha]
  exact hα

/-! ### Codes for the recursive rank predicate -/

/-- The code of the predicate “Galvin–Hajnal rank `< α` in `G_{<κ}`”. The code stores `κ`, `α`,
and the codes for every `β ∈ α`. -/
noncomputable def rankCode (κ α : V) : V :=
  recV (fun α g => opair (opair κ α) g) α

@[defn] theorem DT.rankCode {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => rankCode (f c) (g c) :=
  DT.recV (H := fun c α g => opair (opair (f c) α) g) (by prove_def) hg

theorem rankCode_eq (κ α : V) :
    rankCode κ α = opair (opair κ α) (lam α (rankCode κ)) := by
  have hH : DT fun c : Fin 2 → V => opair (opair κ (c 0)) (c 1) := by prove_def
  exact recV_eq (H := fun α g => opair (opair κ α) g) α hH

/-- The cardinal parameter stored in a rank code. -/
noncomputable def rankK (c : V) : V := pfst (pfst c)

/-- The ordinal stored in a rank code. -/
noncomputable def rankA (c : V) : V := psnd (pfst c)

/-- The function sending `β ∈ α` to the rank code at `β`. -/
noncomputable def rankCs (c : V) : V := psnd c

@[defn] theorem DT.rankKFn {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => rankK (f c) := by unfold BerkeleyCanonical.rankK; prove_def

@[defn] theorem DT.rankAFn {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => rankA (f c) := by unfold BerkeleyCanonical.rankA; prove_def

@[defn] theorem DT.rankCsFn {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => rankCs (f c) := by unfold BerkeleyCanonical.rankCs; prove_def

theorem rankK_code (κ α : V) : rankK (rankCode κ α) = κ := by
  rw [rankCode_eq, rankK, pfst_opair, pfst_opair]

theorem rankA_code (κ α : V) : rankA (rankCode κ α) = α := by
  rw [rankCode_eq, rankA, pfst_opair, psnd_opair]

theorem rankCs_code (κ α : V) : rankCs (rankCode κ α) = lam α (rankCode κ) := by
  rw [rankCode_eq, rankCs, psnd_opair]

theorem mem_opair_snd (a b : V) : b ∈ tc (opair a b) :=
  mem_tc.2 (.inr ⟨upair a b, mem_upair.2 (.inr rfl), mem_tc.2 (.inl (mem_upair.2 (.inr rfl)))⟩)

theorem rankCode_mem_tc {κ α β : V} (hβ : β ∈ α) : rankCode κ β ∈ tc (rankCode κ α) := by
  have hlam : lam α (rankCode κ) ∈ tc (rankCode κ α) := by
    rw [rankCode_eq]
    exact mem_opair_snd _ _
  have hpair : opair β (rankCode κ β) ∈ lam α (rankCode κ) :=
    (mem_lam (by prove_def)).2 ⟨β, hβ, rfl⟩
  have hpair' : opair β (rankCode κ β) ∈ tc (rankCode κ α) :=
    isTrans_tc (rankCode κ α) _ hlam _ hpair
  have hsub : opair β (rankCode κ β) ⊆ tc (rankCode κ α) :=
    isTrans_tc (rankCode κ α) _ hpair'
  exact tc_subset (isTrans_tc _) hsub _ (mem_opair_snd _ _)

/-! ### Evaluation of the rank predicate -/

/-- A predicate on codes and functions satisfies the recursive Galvin–Hajnal rank clauses. -/
def RankSpec (R : V → V → V → Prop) : Prop :=
  ∀ c X f, R c X f ↔
    Below (rankK c) X f ∧
      ∀ Y g, Below (rankK c) Y g → GHLt Y g X f →
        ∃ β, β ∈ rankA c ∧ R (app (rankCs c) β) Y g

/-- `f` has Galvin–Hajnal rank less than `α` in `G_{<κ}`. The predicate is the unique solution
of the recursive rank clauses; those clauses are first-order. -/
def GHRankLt (κ α X f : V) : Prop :=
  ∀ R, RankSpec R → R (rankCode κ α) X f

/-- Two functions have the same Galvin–Hajnal rank when they satisfy the same rank bounds. -/
def SameGHRank (κ X f Y g : V) : Prop :=
  ∀ α, IsOrd α → (GHRankLt κ α X f ↔ GHRankLt κ α Y g)

/-- The Galvin–Hajnal rank of `f` in `G_{<κ}`, when it exists: the least ordinal `ρ` such that
the rank of `f` is less than `succ ρ`. -/
noncomputable def GHRank (κ X f : V) : V :=
  lst fun ρ => IsOrd ρ ∧ GHRankLt κ (succ ρ) X f ∧ ∀ σ, σ ∈ ρ → ¬ GHRankLt κ (succ σ) X f

end BerkeleyCanonical
