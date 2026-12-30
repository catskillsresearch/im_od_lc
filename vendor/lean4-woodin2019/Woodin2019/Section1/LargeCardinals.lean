module

public import Woodin2019.Defs
public import SetModel.Embeddings.CompleteUltrapower
public import SetModel.Embeddings.StronglyCompact

/-!
# Ultrafilters, ultrapowers and large cardinals: the definitions of Section 1.3

* `IsUF U X`, `IsNonprincipal U X`, `IsCompl U X δ` (Definition 1.13): `U` is an ultrafilter on the
  set `X`, it is non-principal, it is `δ`-complete.
* `IsUniform U κ`: every final segment of `κ` belongs to `U`.
* `IsMeasurable κ` (Definition 1.15): `κ` is a measurable cardinal.
* `jUlt U S`: the ultrapower embedding `j_U : V → M_U`. The class `M_U` is `SetModel.Ult U S`,
  the transitive collapse of `V^S/U`, and `SetModel.cl U S f` is the element of `M_U` that the
  function `f` on `S` represents.
* `IsSetUlt U S X π Y`: the transitive set `Y` is isomorphic to the ultrapower `X^S/U`, and the
  function `π` on `X^S` gives the isomorphism.
* `derW U κ`: the ultrafilter `{X ⊆ κ | κ ∈ j_U(X)}`.
* `IsNormalUF U κ` (Definition 1.16): `U` is a normal ultrafilter on `κ`.
* `IsFine U κ lam`, `IsNormal U κ lam` (Definition 1.18), for ultrafilters on `P_κ(λ)`, which is
  `SetModel.Pk κ lam`.
* `IsLamSupercompact κ lam` (Definition 1.22): `κ` is `λ`-supercompact.

For Definitions 1.19 and 1.26 the predicates `SetModel.IsStronglyCompact`,
`SetModel.IsSupercompact` and `SetModel.IsExtendible` of the libraries are used. They are equivalent
to the definitions of the notes by `definition1_19_1`, `definition1_19_2` and `definition1_26`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Ultrafilters -/

/-- The intersection `⋂ Z` of a family `Z` of subsets of `X`; the empty intersection is `X`. -/
noncomputable def interIn (X Z : V) : V := sep X fun x => ∀ A, A ∈ Z → x ∈ A

@[defn] protected theorem DT.interIn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => interIn (f c) (g c) := by unfold Woodin2019.interIn; prove_def

theorem mem_interIn {X Z x : V} : x ∈ interIn X Z ↔ x ∈ X ∧ ∀ A, A ∈ Z → x ∈ A := mem_sep

/-- `U` is an ultrafilter on the set `X`. -/
structure IsUF (U X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ X
  empty_notMem : ∅ ∉ U
  inter : ∀ A B, A ∈ U → B ∈ U → A ∩ B ∈ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ X → B ∈ U
  ultra : ∀ A, A ⊆ X → A ∈ U ∨ X \ A ∈ U

theorem isUF_iff {U X : V} : IsUF U X ↔ (∀ A, A ∈ U → A ⊆ X) ∧ ∅ ∉ U ∧
    (∀ A, ∀ B, A ∈ U → B ∈ U → A ∩ B ∈ U) ∧ (∀ A, ∀ B, A ∈ U → A ⊆ B → B ⊆ X → B ∈ U) ∧
    ∀ A, A ⊆ X → A ∈ U ∨ X \ A ∈ U :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

@[defn] protected theorem DP.isUF {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsUF (f c) (g c) := DP.congr (by prove_def) fun _ => isUF_iff

/-- **Definition 1.13(1).** The ultrafilter `U` on `X` is **non-principal**: `{a} ∉ U` for all
`a ∈ X`. -/
def IsNonprincipal (U X : V) : Prop := ∀ a, a ∈ X → upair a a ∉ U

@[defn] protected theorem DP.isNonprincipal {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsNonprincipal (f c) (g c) := by unfold IsNonprincipal; prove_def

/-- **Definition 1.13(2).** The family `U` of subsets of `X` is **`δ`-complete**: `⋂ Z ∈ U` for all
`Z ⊆ U` with `|Z| < δ`. -/
def IsCompl (U X δ : V) : Prop := ∀ Z, Z ⊆ U → SizeLt Z δ → interIn X Z ∈ U

@[defn] protected theorem DP.isCompl {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsCompl (f c) (g c) (h c) := by unfold IsCompl; prove_def

/-- The family `U` of subsets of `κ` is **uniform**: `{β < κ | α < β} ∈ U` for all `α < κ`. -/
def IsUniform (U κ : V) : Prop := ∀ α, α ∈ κ → sep κ (fun β => α ∈ β) ∈ U

@[defn] protected theorem DP.isUniform {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsUniform (f c) (g c) := by unfold IsUniform; prove_def

/-- **Definition 1.15.** The uncountable regular cardinal `κ` is a **measurable cardinal**: there is
a non-principal `κ`-complete ultrafilter on `κ`. -/
def IsMeasurable (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∃ U, IsUF U κ ∧ IsNonprincipal U κ ∧ IsCompl U κ κ

@[defn] protected theorem DP.isMeasurable {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsMeasurable (f c) := by unfold IsMeasurable; prove_def

/-- **Definition 1.16.** `U` is a **normal** ultrafilter on `κ`: it is a uniform ultrafilter, and
for all `f : κ → κ` with `{α < κ | f(α) < α} ∈ U` there is `α₀ < κ` with
`{α < κ | f(α) = α₀} ∈ U`. -/
def IsNormalUF (U κ : V) : Prop :=
  IsUF U κ ∧ IsUniform U κ ∧ ∀ f, IsFunc f κ κ → sep κ (fun α => app f α ∈ α) ∈ U →
    ∃ α₀, α₀ ∈ κ ∧ sep κ (fun α => app f α = α₀) ∈ U

@[defn] protected theorem DP.isNormalUF {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsNormalUF (f c) (g c) := by unfold IsNormalUF; prove_def

/-! ### Ultrafilters on `P_κ(λ)` -/

/-- **Definition 1.18(1).** The ultrafilter `U` on `P_κ(λ)` is **fine**:
`{σ ∈ P_κ(λ) | α ∈ σ} ∈ U` for all `α < λ`. -/
def IsFine (U κ lam : V) : Prop := ∀ α, α ∈ lam → sep (Pk κ lam) (fun σ => α ∈ σ) ∈ U

@[defn] protected theorem DP.isFine {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsFine (f c) (g c) (h c) := by unfold IsFine; prove_def

/-- **Definition 1.18(2).** The ultrafilter `U` on `P_κ(λ)` is **normal**: for all
`f : P_κ(λ) → λ` with `{σ ∈ P_κ(λ) | f(σ) ∈ σ} ∈ U` there is `α₀ < λ` with
`{σ ∈ P_κ(λ) | f(σ) = α₀} ∈ U`. (The notes print `f(σ) ∈ α₀` in the last set.) -/
def IsNormal (U κ lam : V) : Prop :=
  ∀ f, IsFunc f (Pk κ lam) lam → sep (Pk κ lam) (fun σ => app f σ ∈ σ) ∈ U →
    ∃ α₀, α₀ ∈ lam ∧ sep (Pk κ lam) (fun σ => app f σ = α₀) ∈ U

@[defn] protected theorem DP.isNormal {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsNormal (f c) (g c) (h c) := by unfold IsNormal; prove_def

/-- **Definition 1.22.** The uncountable regular cardinal `κ` is **`λ`-supercompact**, for an ordinal
`λ ≥ κ`: there is a `κ`-complete, normal, fine ultrafilter on `P_κ(λ)`. (The notes omit the word
"normal", which Lemma 1.23 needs.) -/
def IsLamSupercompact (κ lam : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ IsOrd lam ∧ κ ⊆ lam ∧
    ∃ U, IsUF U (Pk κ lam) ∧ IsCompl U (Pk κ lam) κ ∧ IsNormal U κ lam ∧ IsFine U κ lam

@[defn] protected theorem DP.isLamSupercompact {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsLamSupercompact (f c) (g c) := by unfold IsLamSupercompact; prove_def

end ZF

/-! ### Ultrapowers -/

section Ultrapower

variable [IsZFC V]

/-- The ultrapower embedding `j_U : V → M_U` given by the ultrafilter `U` on `S`: the value at `x`
is represented by the constant function with value `x`. -/
noncomputable def jUlt (U S x : V) : V := cl U S (constFn S x)

/-- The transitive set `Y` is isomorphic to the ultrapower `X^S/U`, and `π` gives the isomorphism:
`π` is a function from the set `X^S` of the functions from `S` to `X` onto `Y`, with `π(f) = π(g)`
exactly if `f = g` almost everywhere, and `π(f) ∈ π(g)` exactly if `f(s) ∈ g(s)` for almost all `s`.
In the notation of the notes, `Y = X_U`. -/
structure IsSetUlt (U S X π Y : V) : Prop where
  trans : IsTrans Y
  func : IsFunc π (funcs S X) Y
  surj : ∀ y, y ∈ Y → ∃ f, IsFunc f S X ∧ app π f = y
  eq_iff : ∀ f g, IsFunc f S X → IsFunc g S X →
    (app π f = app π g ↔ sep S (fun s => app f s = app g s) ∈ U)
  mem_iff : ∀ f g, IsFunc f S X → IsFunc g S X →
    (app π f ∈ app π g ↔ sep S (fun s => app f s ∈ app g s) ∈ U)

/-- The ultrafilter `W = {X ⊆ κ | κ ∈ j_U(X)}` on `κ`. -/
noncomputable def derW (U κ : V) : V := sep (power κ) fun X => κ ∈ jUlt U κ X

end Ultrapower

end Woodin2019
