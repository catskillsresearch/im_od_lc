module

public import Woodin2019.Defs
public import Woodin2019.Section1.LargeCardinals
public import SetModel.Embeddings.InnerModels
public import SetModel.SetTheory.ClassStructure
public import SetModel.SetTheory.Measures
public import SetModel.SetTheory.Collapse

/-!
# Choiceless notions for the Berkeley model

Notions used in the conditional formalization of Theorem 3.11. The ambient
universe `V` is a model of ZFC. The class `N` is a model of ZF and is not
assumed to satisfy choice. Regularity, successors, measurability and
extendibility inside `N` are the corresponding predicates of the structure
`(N, ∈)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace ImOdLc.Berkeley

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V]

/-! ## Inner models of ZF -/

/-- A transitive class that contains every ordinal, is definable with
parameters, and satisfies ZF. Unlike upstream `Woodin2019.IsInnerModel`, this
does not require choice. -/
structure IsZFInner (N : V → Prop) : Prop where
  definable : DP fun c : Fin 1 → V => N (c ⟨0, Nat.zero_lt_one⟩)
  trans : ∀ x y, N x → y ∈ x → N y
  ord : ∀ α, IsOrd α → N α
  zf : IsZF (classSub N)

namespace IsZFInner

variable {N : V → Prop} (hN : IsZFInner N)

/-- The inclusion of `N` into `V`. -/
def emb : EndEmb (classSub N) V := classEmb hN.trans

@[simp] theorem emb_apply (x : classSub N) : hN.emb x = x := rfl

theorem empty [IsZF V] (hN : IsZFInner N) : N ∅ := hN.ord _ isOrd_empty

theorem omega [IsZF V] (hN : IsZFInner N) : N SetModel.omega := hN.ord _ isOrd_omega

end IsZFInner

/-! ## Internal predicates of `N` -/

/-- `κ` is regular in `N`. -/
def IsRegInN (N : V → Prop) [IsZF (classSub N)] (κ : V) : Prop :=
  ∃ h : N κ, IsReg (⟨κ, h⟩ : classSub N)

/-- `κ` is measurable in `N`. -/
def IsMeasurableInN (N : V → Prop) [IsZF (classSub N)] (κ : V) : Prop :=
  ∃ h : N κ, IsMeasurable (⟨κ, h⟩ : classSub N)

/-- `κ` is extendible in `N`. -/
def IsExtendibleInN (N : V → Prop) [IsZF (classSub N)] (κ : V) : Prop :=
  ∃ h : N κ, IsExtendible (⟨κ, h⟩ : classSub N)

/-- The successor cardinal of `λ` computed in `N`. This is the least ordinal that
does not inject into `λ` by a function belonging to `N`. -/
noncomputable def succN [IsZF V] (N : V → Prop) (lam : V) : V :=
  cardSuccIn N lam

/-! ## Weak extender models without choice -/

/-- `N_α = V_α ∩ N`. -/
noncomputable def rankN [IsZF V] (N : V → Prop)
    (_hN : DP fun c : Fin 1 → V => N (c ⟨0, Nat.zero_lt_one⟩)) (α : V) : V :=
  sep (Vs α) N

theorem mem_rankN [IsZF V] {N : V → Prop}
    {hN : DP fun c : Fin 1 → V => N (c ⟨0, Nat.zero_lt_one⟩)} {α x : V} :
    x ∈ rankN N hN α ↔ x ∈ Vs α ∧ N x :=
  mem_sep hN

/-- The Mostowski collapse of the set `σ`. -/
noncomputable def collapse [IsZF V] (σ : V) : V :=
  col σ σ

/-- **Definition 3.5.** `N` is a weak extender model for the supercompactness
of `δ`, without assuming choice in `N`. For every ordinal `α` there is a
normal fine `δ`-complete ultrafilter `U` on `P_δ(N_α)` such that:

1. `(P_δ(N_α))^N ∈ U`;
2. `U ∩ N ∈ N`;
3. for `U`-almost every `σ`, the transitive collapse of `σ` is `N_ᾱ` for some
   `ᾱ`.
-/
structure IsChoicelessWeakExtender [IsZF V] (N : V → Prop) (δ : V) : Prop where
  inner : IsZFInner N
  supercompact : IsSupercompact δ
  measure : ∀ α, IsOrd α →
    ∃ U, IsNormalMeasure U δ (rankN N inner.definable α) ∧
      sep (Pk δ (rankN N inner.definable α)) N ∈ U ∧
      N (sep U N) ∧
      AEs U δ (rankN N inner.definable α) fun σ =>
        ∃ β, IsOrd β ∧ collapse σ = rankN N inner.definable β

/-! ## Large-cardinal classes -/

/-- A proper class of extendible cardinals. -/
def ClassOfExt (V : Type u) [L.Structure V] [IsZF V] : Prop :=
  ∀ α : V, IsOrd α → ∃ κ : V, α ∈ κ ∧ IsExtendible κ

/-- `μ` is a singular limit of extendible cardinals. -/
def SingLimExt [IsZF V] (μ : V) : Prop :=
  IsSing μ ∧ ∀ α, α ∈ μ → ∃ δ, α ∈ δ ∧ δ ∈ μ ∧ IsExtendible δ

end ImOdLc.Berkeley
