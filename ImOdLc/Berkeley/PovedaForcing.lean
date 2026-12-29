module
public import ImOdLc.Berkeley.Forced

/-!
# Poveda's forcing in Section 2.4

The structure `M_λ` and the poset `P_λ`, presented by an algebra `Poveda.Str`, and the
combinatorial content of Lemmas 2.19–2.21 and Corollary 2.22. Statements about `ot(⋃Ḣ ∩ ξ)` are interpreted in the forcing relation.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Poveda (Str)

/-- The structure `M_λ = (V_{λ+ω}, κ, ≺, U_n)` with its poset `P_λ`. -/
structure MLam (κ : Cardinal.{u}) (lam : Ordinal.{u}) where
  A : Str.{u}
  U : Measure κ (V (lam + Ordinal.omega0))
  hδ : A.δ = κ.ord
  hθ : A.θ = lam + Ordinal.omega0
  hμ : A.μ = ℵ₁
  elem : ∀ X, A.IsMod X → IsElementarySubstructure X (V A.θ)
  hasK : ∀ X, A.IsMod X → κ.ord.toZFSet ∈ X
  hasU : ∀ X, A.IsMod X → ∀ n : ℕ,
    ZFSet.sep (fun B => ∀ᶠ i in U.U, U.pt i ∩ V (lam + n) ∈ B)
      (ZFSet.powerset (ZFSet.powerset (V (lam + n)))) ∈ X

namespace MLam
variable {κ : Cardinal.{u}} {lam : Ordinal.{u}} (M : MLam κ lam)

/-- Conditions of `P_λ`. -/
abbrev Cd := M.A.poset.C

/-- The set underlying a condition. -/
abbrev s (X : M.Cd) : ZFSet.{u} := Str.val X

/-- The order of `P_λ`. -/
abbrev le (Y X : M.Cd) : Prop := M.A.poset.le Y X

theorem sub_of_le {Y X : M.Cd} (h : M.le Y X) : M.s X ⊆ M.s Y := (Str.le_iff.1 h).1

/-- `X⟨σ⟩`. -/
def adj (X σ : ZFSet.{u}) : ZFSet.{u} :=
  M.A.H ((X : Set ZFSet.{u}) ∪ Set.range fun n : ℕ => σ ∩ V (lam + n))

/-- The conclusion of Lemma 2.19 at `σ`. -/
def Good (X Y : M.Cd) (σ : ZFSet.{u}) : Prop :=
  ∃ X' : M.Cd, M.s X' = M.adj (M.s X) σ ∧ M.le X' X ∧ ∀ Z, M.le Z X' → ∃ W, M.le W Y ∧ M.s Z ⊆ M.s W

/-- Lemma 2.19 for `M`. -/
def Amalgamates : Prop := ∀ X Y : M.Cd, M.s X ⊆ M.s Y → ∀ᶠ i in M.U.U, M.Good X Y (M.U.pt i)

/-- One step: densely, some `β < ξ` in `⋃Ḣ` has at least `γ` predecessors in `⋃Ḣ`, for each
`γ < α`. -/
def geStep (ξ α : Ordinal.{u}) (ih : ∀ γ < α, Ordinal.{u} → M.Cd → Prop) (X : M.Cd) : Prop :=
  ∀ γ (h : γ < α), M.A.poset.DenseBelow X fun Z => ∃ β < ξ, β.toZFSet ∈ M.s Z ∧ ih γ h β Z

/-- `X` forces `ot(⋃Ḣ ∩ ξ) ≥ α`. -/
def Ge (X : M.Cd) (ξ α : Ordinal.{u}) : Prop :=
  (wellFounded_lt (α := Ordinal.{u})).fix (C := fun _ => Ordinal.{u} → M.Cd → Prop)
    (fun α ih ξ X => M.geStep ξ α ih X) α ξ X

/-- `X` forces `ot(⋃Ḣ ∩ ξ) = α`. -/
def Dec (X : M.Cd) (ξ α : Ordinal.{u}) : Prop :=
  M.Ge X ξ α ∧ ∀ Z, M.le Z X → ¬ M.Ge Z ξ (α + 1)

/-- `α` is a possible value of `ot(⋃Ḣ ∩ ξ)` below `X`. -/
def Poss (X : M.Cd) (ξ α : Ordinal.{u}) : Prop := ∃ Y, M.le Y X ∧ M.Dec Y ξ α

/-- Every condition has an extension deciding `ot(⋃Ḣ ∩ ξ)`. -/
def Decides (ξ : Ordinal.{u}) : Prop := ∀ X : M.Cd, ∃ α, M.Poss X ξ α

variable {M}

theorem ge_iff {X : M.Cd} {ξ α : Ordinal.{u}} : M.Ge X ξ α ↔
    ∀ γ < α, M.A.poset.DenseBelow X fun Z => ∃ β < ξ, β.toZFSet ∈ M.s Z ∧ M.Ge Z β γ := by
  unfold Ge; rw [WellFounded.fix_eq]; rfl

theorem Ge.mono {X Y : M.Cd} {ξ α : Ordinal.{u}} (h : M.Ge X ξ α) (l : M.le Y X) : M.Ge Y ξ α :=
  ge_iff.2 fun γ g W m => ge_iff.1 h γ g W (M.A.poset.trans m l)

theorem Ge.of_dense {X : M.Cd} {ξ α : Ordinal.{u}} (h : M.A.poset.DenseBelow X fun Z => M.Ge Z ξ α) :
    M.Ge X ξ α := ge_iff.2 fun γ g W m =>
  let ⟨Z, l, k⟩ := h W m; let ⟨Z', l', k'⟩ := ge_iff.1 k γ g Z (M.A.poset.refl Z)
  ⟨Z', M.A.poset.trans l' l, k'⟩

theorem Ge.down {X : M.Cd} {ξ α β : Ordinal.{u}} (h : M.Ge X ξ α) (l : β ≤ α) : M.Ge X ξ β :=
  ge_iff.2 fun γ g => ge_iff.1 h γ (g.trans_le l)

/-- **Lemma 2.20**, in the form established in its proof: for dense `D` and `X ⊆ Y`, the set
`E` of extensions of `Y` that include an extension of `X` lying in `D` is dense below `Y`. -/
theorem lemma_2_20 (hM : M.Amalgamates) {D : M.Cd → Prop} (hD : M.A.poset.Dense D) {X Y : M.Cd}
    (hXY : M.s X ⊆ M.s Y) :
    M.A.poset.DenseBelow Y fun Z => ∃ W, D W ∧ M.s W ⊆ M.s Z ∧ M.le W X := by
  intro Y' hY'
  obtain ⟨_, X', _, hX', amp⟩ := (hM X Y' fun _ m => M.sub_of_le hY' (hXY m)).exists
  obtain ⟨W, hW, dW⟩ := hD X'
  obtain ⟨Z, hZ, sZ⟩ := amp W hW
  exact ⟨Z, hZ, W, dW, sZ, M.A.poset.trans hW hX'⟩

/-- **Lemma 2.21**. -/
theorem lemma_2_21 (hM : M.Amalgamates) {ξ α : Ordinal.{u}} :
    ∀ {X Y : M.Cd}, M.s X ⊆ M.s Y → M.Ge X ξ α → M.Ge Y ξ α := by
  induction α using WellFoundedLT.induction generalizing ξ with
  | _ α ih =>
    intro X Y hXY h
    refine ge_iff.2 fun γ g Y' hY' => ?_
    obtain ⟨_, X', _, hX', amp⟩ := (hM X Y' fun _ m => M.sub_of_le hY' (hXY m)).exists
    obtain ⟨W, hW, β, hβ, mβ, k⟩ := ge_iff.1 h γ g X' hX'
    obtain ⟨Z, hZ, sZ⟩ := amp W hW
    exact ⟨Z, hZ, β, hβ, sZ mβ, ih γ g sZ k⟩

/-- **Corollary 2.22**, given that the value of `ot(⋃Ḣ ∩ ξ)` can always be decided. -/
theorem corollary_2_22 (hM : M.Amalgamates) (X : M.Cd) {ξ : Ordinal.{u}} (hd : M.Decides ξ) :
    ∀ᶠ i in M.U.U, ∃ X' : M.Cd, M.s X' = M.adj (M.s X) (M.U.pt i) ∧ M.le X' X ∧ ∃ α, M.Dec X' ξ α := by
  obtain ⟨Y, hY, _, nb⟩ := csInf_mem (s := {α | M.Poss X ξ α}) (hd X)
  filter_upwards [hM X Y (M.sub_of_le hY)] with i hi
  obtain ⟨X', e, hX', amp⟩ := hi
  refine ⟨X', e, hX', sInf {α | M.Poss X ξ α}, Ge.of_dense fun W hW => ?_, fun Z hZ g => ?_⟩
  · obtain ⟨β, Z, hZ, kk⟩ := hd W
    have l : M.le Z X := M.A.poset.trans hZ (M.A.poset.trans hW hX')
    exact ⟨Z, hZ, kk.1.down (csInf_le' (show M.Poss X ξ β from ⟨Z, l, kk⟩))⟩
  · obtain ⟨Y', hY', sY⟩ := amp Z hZ
    exact nb Y' hY' (lemma_2_21 hM sY g)

end MLam

end

end ImOdLc.Berkeley
