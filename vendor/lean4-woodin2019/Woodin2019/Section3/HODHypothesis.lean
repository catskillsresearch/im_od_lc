module

public import Woodin2019.Section1.LargeCardinalsExtendible
public import Woodin2019.Section1.StationarySplitting
public import Woodin2019.Section1.StationarySolovay

/-!
# The HOD Hypothesis and the HOD Conjecture (Section 3): definitions

The class HOD is `SetModel.HD ∅`, and `SetModel.HM ∅` is the structure `(HOD, ∈)`. The set
`{α < κ | cof(α) = ω}` is `SetModel.cofOmega κ` (`cofOmega_eq`).

* `IsStatPart T lam κ S`: `T` is a partition `⟨T_α | α < λ⟩` of `S` into stationary subsets of `κ`.
* `IsOmegaStronglyMeasurable κ` (Definition 3.3): `κ` is `ω`-strongly measurable in HOD.
* `HODHypothesis V`, `WeakHODConjecture`, `HODConjecture`, `StrongHODConjecture` (Definition 3.6).
* `definition3_3_zero`: the conditions of Definition 3.3 for `λ = 0`.
* `text3_conjectures`: the implications between the conjectures.
* `lcMerge T ζ S`: the partition of `S` given by a family of disjoint subsets of `S`.
* `remark3_7`: if `V = HOD`, then no cardinal is `ω`-strongly measurable in HOD.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `T` is a partition `⟨T_α | α < λ⟩` of the set `S` into stationary subsets of `κ`. -/
structure IsStatPart (T lam κ S : V) : Prop where
  isFn : IsFn T lam
  subset : ∀ α, α ∈ lam → app T α ⊆ S
  stationary : ∀ α, α ∈ lam → IsStationary (app T α) κ
  disjoint : ∀ α β, α ∈ lam → β ∈ lam → α ≠ β → app T α ∩ app T β = ∅
  cover : ∀ x, x ∈ S → ∃ α, α ∈ lam ∧ x ∈ app T α

theorem isStatPart_iff {T lam κ S : V} : IsStatPart T lam κ S ↔ IsFn T lam ∧
    (∀ α, α ∈ lam → app T α ⊆ S) ∧ (∀ α, α ∈ lam → IsStationary (app T α) κ) ∧
    (∀ α, ∀ β, α ∈ lam → β ∈ lam → α ≠ β → app T α ∩ app T β = ∅) ∧
    ∀ x, x ∈ S → ∃ α, α ∈ lam ∧ x ∈ app T α :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

@[defn] protected theorem DP.isStatPart {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsStatPart (f c) (g c) (h c) (k c) := by
  simp only [isStatPart_iff]; prove_def

@[defnu] protected theorem UP.isStatPart {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) (hk : UT k) :
    UP fun A c => IsStatPart (f A c) (g A c) (h A c) (k A c) := by
  simp only [isStatPart_iff]; prove_up

/-- The partitions into `κ` many stationary subsets of `κ` of Section 1.5. -/
theorem isStatPartition_iff {P κ S : V} : IsStatPartition P κ S ↔ IsStatPart P κ κ S :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- **Definition 3.3** (`def:3.3`). The uncountable regular cardinal `κ` is **`ω`-strongly measurable
in HOD** if there is `λ < κ` such that the following hold, where `S = {α < κ | cof(α) = ω}`:

1. `(2^λ)^HOD < κ`, that is, the set `P(λ) ∩ HOD` has size less than `κ` in HOD;
2. there is no partition `⟨T_α | α < λ⟩ ∈ HOD` of `S` into stationary sets.

The stationary sets are those of `V`. The ordinal `λ` has to be nonzero, which the notes do not say: for
`λ = 0` both conditions hold for every `κ`. -/
def IsOmegaStronglyMeasurable (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∃ lam, lam ∈ κ ∧ ∅ ∈ lam ∧
    SizeLtIn (HD ∅) (sep (power lam) (HD ∅)) κ ∧
    ¬ ∃ T, HD ∅ T ∧ IsStatPart T lam κ (cofOmega κ)

@[defn] protected theorem DP.isOmegaStronglyMeasurable {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsOmegaStronglyMeasurable (f c) := by
  unfold IsOmegaStronglyMeasurable SizeLtIn; prove_def

@[defnu] protected theorem UP.isOmegaStronglyMeasurable {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) : UP fun A c => IsOmegaStronglyMeasurable (f A c) := by
  unfold IsOmegaStronglyMeasurable SizeLtIn; prove_up

variable (V)

/-- **Definition 3.6(1)** (`def:3.6(1)`). The **HOD Hypothesis**: there is a proper class of regular
cardinals that are not `ω`-strongly measurable in HOD. -/
def HODHypothesis : Prop :=
  ∀ α : V, IsOrd α → ∃ κ : V, α ∈ κ ∧ IsReg κ ∧ ¬ IsOmegaStronglyMeasurable κ

end Defs

/-- **Definition 3.6(2)** (`def:3.6(2)`). The **Weak HOD Conjecture**: the HOD Hypothesis is provable
from ZFC and "there is an extendible cardinal". Provability in a theory is expressed by truth in its
countable models. -/
def WeakHODConjecture : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], (∃ δ : V, IsExtendible δ) → HODHypothesis V

/-- **Definition 3.6(3)** (`def:3.6(3)`). The **HOD Conjecture**: the HOD Hypothesis is provable from
ZFC and "there is a supercompact cardinal". Provability in a theory is expressed by truth in its
countable models. -/
def HODConjecture : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], (∃ δ : V, IsSupercompact δ) → HODHypothesis V

/-- **Definition 3.6(4)** (`def:3.6(4)`). The **Strong HOD Conjecture**: the HOD Hypothesis is provable
from ZFC. Provability in a theory is expressed by truth in its countable models. -/
def StrongHODConjecture : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], HODHypothesis V

/-- **Section 3** (`txt:3-conjectures`). The Strong HOD Conjecture implies the HOD Conjecture, and the
HOD Conjecture implies the Weak HOD Conjecture, since extendible cardinals are supercompact. -/
theorem text3_conjectures : (StrongHODConjecture.{u} → HODConjecture.{u}) ∧
    (HODConjecture.{u} → WeakHODConjecture.{u}) :=
  ⟨fun h V _ _ _ _ => h V, fun h V _ _ _ ⟨δ, hδ⟩ => h V ⟨δ, (lemma1_27 hδ).1⟩⟩

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Ordinal definable sets of ordinals and functions -/

/-- An ordinal definable set of ordinals belongs to HOD. -/
theorem HD.lc_of_ord {P A κ : V} (hκ : IsOrd κ) (hA : A ⊆ κ) (h : IsOD P A) : HD P A :=
  .of_subset h fun u hu => .ord (hκ.mem (hA u hu))

/-- An ordinal definable function on a set in HOD with values in HOD belongs to HOD. -/
theorem HD.lc_of_fn {P T X : V} (h : IsOD P T) (hT : IsFn T X) (hX : HD P X)
    (h' : ∀ x, x ∈ X → HD P (app T x)) : HD P T := .of_subset h fun u hu => by
  obtain ⟨a, ha, rfl⟩ := hT.mem_iff.1 hu
  exact .opair (hX.mem ha) (h' a ha)

theorem HD.lc_cofOmega {κ : V} (hκ : IsOrd κ) : HD ∅ (cofOmega κ) :=
  HD.lc_of_ord hκ (fun _ h => (mem_cofOmega.1 h).1)
    (IsOD.op₁ (F := fun _ x => cofOmega x) (by prove_up) (.ord hκ))

/-! ### Partitions from disjoint families -/

/-- The partition of `S` that is given by a family `⟨T_α | α < ζ⟩` of disjoint subsets of `S`: the set
of the elements of `S` in no `T_α` is added to the piece number `0`. -/
noncomputable def lcMerge (T ζ S : V) : V :=
  lam ζ fun α => sep S fun x => x ∈ app T α ∨ (α = ∅ ∧ ∀ β, β ∈ ζ → x ∉ app T β)

theorem lc_app_merge {T ζ S α x : V} (hα : α ∈ ζ) : x ∈ app (lcMerge T ζ S) α ↔
    x ∈ S ∧ (x ∈ app T α ∨ (α = ∅ ∧ ∀ β, β ∈ ζ → x ∉ app T β)) := by
  rw [lcMerge, app_lam hα (by prove_def), mem_sep (by prove_def)]

/-- Disjoint stationary subsets `⟨T_α | α < ζ⟩` of `S`, where `ζ ≠ 0`, give a partition of `S` into `ζ`
many stationary sets. -/
theorem lc_isStatPart_merge {T ζ κ S : V} (h0 : ∅ ∈ ζ) (h1 : ∀ α, α ∈ ζ → app T α ⊆ S)
    (h2 : ∀ α, α ∈ ζ → IsStationary (app T α) κ)
    (h3 : ∀ α β, α ∈ ζ → β ∈ ζ → α ≠ β → app T α ∩ app T β = ∅) :
    IsStatPart (lcMerge T ζ S) ζ κ S := by
  refine ⟨isFn_lam _ (by prove_def), fun α hα x hx => ((lc_app_merge hα).1 hx).1, fun α hα C hC => ?_,
    fun α β hα hβ hne => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, hxC⟩ := h2 α hα C hC
    exact ⟨x, (lc_app_merge hα).2 ⟨h1 α hα x hx, .inl hx⟩, hxC⟩
  · refine eq_empty_iff.2 fun x hx => ?_
    obtain ⟨h4, h5⟩ := mem_inter.1 hx
    obtain ⟨-, h4⟩ := (lc_app_merge hα).1 h4
    obtain ⟨-, h5⟩ := (lc_app_merge hβ).1 h5
    rcases h4 with h4 | ⟨h4, h6⟩ <;> rcases h5 with h5 | ⟨h5, h7⟩
    · exact eq_empty_iff.1 (h3 α β hα hβ hne) x (mem_inter.2 ⟨h4, h5⟩)
    · exact h7 α hα h4
    · exact h6 β hβ h5
    · exact hne (h4.trans h5.symm)
  · by_cases h : ∃ β, β ∈ ζ ∧ x ∈ app T β
    · obtain ⟨β, hβ, h4⟩ := h
      exact ⟨β, hβ, (lc_app_merge hβ).2 ⟨hx, .inl h4⟩⟩
    · push Not at h
      exact ⟨∅, h0, (lc_app_merge h0).2 ⟨hx, .inr ⟨rfl, h⟩⟩⟩

@[defnu] protected theorem UT.lcMerge {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => lcMerge (f A c) (g A c) (h A c) := by
  unfold Woodin2019.lcMerge; prove_up

theorem HD.lc_merge {T ζ κ S : V} (hκ : IsOrd κ) (hζ : IsOrd ζ) (hS : S ⊆ κ) (hSo : IsOD ∅ S)
    (hT : IsOD ∅ T) : HD ∅ (lcMerge T ζ S) := by
  have h := IsOD.op₃ (F := fun _ T ζ S => lcMerge T ζ S) (by prove_up) hT (.ord hζ) hSo
  exact HD.lc_of_fn h (isFn_lam _ (by prove_def)) (.ord hζ) fun α hα =>
    HD.lc_of_ord hκ (fun x hx => hS x ((lc_app_merge hα).1 hx).1)
      (IsOD.op₂ (F := fun _ T α => app T α) (by prove_up) h (.ord (hζ.mem hα)))

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Definition 3.3 for `λ = 0`** (`def:3.3-zero`). For every uncountable regular cardinal `κ` the two
conditions of Definition 3.3 hold for `λ = 0`: the stationary set `{α < κ | cof(α) = ω}` is not empty,
and so it has no partition with an empty set of pieces. -/
theorem definition3_3_zero {κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) :
    SizeLtIn (HD ∅) (sep (power ∅) (HD ∅)) κ ∧
      ¬ ∃ T : V, HD ∅ T ∧ IsStatPart T ∅ κ (cofOmega κ) := by
  have h1 : succ (∅ : V) ∈ κ := hκ.1.2.2 _ (hκ.1.1.trans empty_mem_omega hω)
  refine ⟨⟨succ ∅, h1, lam (succ ∅) fun x => x, ?_, ?_⟩, ?_⟩
  · refine HD.lc_of_fn (IsOD.op₁ (F := fun _ x => lam x fun y => y) (by prove_up)
      (.ord (hκ.1.1.mem h1))) (isFn_lam _) (.ord (hκ.1.1.mem h1)) fun x hx => ?_
    rw [app_lam hx]
    exact .ord ((hκ.1.1.mem h1).mem hx)
  · have h2 : sep (power (∅ : V)) (HD ∅) = succ ∅ := SetModel.ext fun x => by
      rw [mem_sep (by prove_def), mem_power, mem_succ]
      constructor
      · rintro ⟨h3, -⟩
        exact .inr (eq_empty_iff.2 fun z hz => notMem_empty z (h3 z hz))
      · rintro (h3 | rfl)
        · exact (notMem_empty _ h3).elim
        · exact ⟨fun z hz => hz, .empty⟩
    rw [h2]
    exact ⟨(isFn_lam _).isFunc fun x hx => by rwa [app_lam hx], fun x y hx hy h => by
      rwa [app_lam hx, app_lam hy] at h⟩
  · rintro ⟨T, -, hT⟩
    obtain ⟨α, hα, -, -⟩ := (isStationary_cofOmega (hκ.smallCard hω)).exists_mem (hκ.smallCard hω) hω
    obtain ⟨β, hβ, -⟩ := hT.cover α hα
    exact notMem_empty β hβ

/-- **Remark 3.7** (`rem:3.7`). If `V = HOD`, then no cardinal is `ω`-strongly measurable in HOD, and
the HOD Hypothesis holds, by Theorem 1.40.

The notes claim that the HOD Hypothesis is consistent with the existence of an extendible cardinal, since
`V = HOD` can be forced. This is `remark3_7_consistent` in `Woodin2019.Section6.CodingForcingConsistency`. The
comparison with the Ultimate-`L` Conjecture and the `Ω` Conjecture in the remark is about open problems and
is not a mathematical statement of the notes. -/
theorem remark3_7 (h : ∀ x : V, HD ∅ x) :
    (∀ κ : V, ¬ IsOmegaStronglyMeasurable κ) ∧ HODHypothesis V := by
  have h1 : ∀ κ : V, ¬ IsOmegaStronglyMeasurable κ := by
    rintro κ ⟨hκ, hω, lam, hl, h0, -, hn⟩
    obtain ⟨P, hP⟩ := theorem1_40 hκ hω (fun _ h => (mem_cofOmega.1 h).1)
      (isStationary_cofOmega (hκ.smallCard hω))
    have hs : ∀ α, α ∈ lam → α ∈ κ := fun α hα => hκ.1.1.trans hα hl
    exact hn ⟨_, h _, lc_isStatPart_merge h0 (fun α hα => hP.subset α (hs α hα))
      (fun α hα => hP.stationary α (hs α hα))
      fun α β hα hβ => hP.disjoint α β (hs α hα) (hs β hβ)⟩
  refine ⟨h1, fun α hα => ?_⟩
  obtain ⟨κ, hκ, hακ⟩ := exists_isReg_mem α hα
  exact ⟨κ, hακ, hκ, h1 κ⟩

end Woodin2019
