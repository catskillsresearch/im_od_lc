module

public import Woodin2019.DefsUltimateL
public import SetModel.Embeddings.ClassEmbeddings
public import SetModel.Embeddings.SingularCardinals

/-!
# Shared definitions

`V` is an arbitrary model of ZFC. An inner model is a transitive class of `V` that is definable with
parameters, contains the ordinals and satisfies ZFC (`IsInnerModel`), and a class function
is a function on `V` that is definable with parameters.

* `HasCover N δ`, `HasApprox N δ`: the `δ`-cover and the `δ`-approximation property (Definition 6.1);
  `HasCoverIn M N δ`, `HasApproxIn M N δ`: the same properties of `N` in the class `M`.
* `HasUniformCover N δ` (Definition 6.3), `HasWeakCover N δ` (Definition 6.6).
* `Hc γ`: the set `H(γ)` (Definition 1.28).
* `cof α`: the cofinality of the ordinal `α`.
* `IsClassEmb j N M`: `j` is an elementary embedding of the class `N` in the class `M`.
* `IsCritP j κ`: `κ` is the critical point of `j`.
* `derExt N j η`: the `N`-extender of length `η` defined by `j` (Section 1.4).
* `IsUltExt N E η j M`: `M` is the transitive collapse of the ultrapower of `N` by the `N`-extender
  `E` of length `η`, and `j` is the ultrapower embedding.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-! ### Cardinals -/

/-- `γ` is an infinite strong limit cardinal. -/
def IsStrongLimit (γ : V) : Prop := IsCard γ ∧ omega ⊆ γ ∧ ∀ α, α ∈ γ → SizeLt (power α) γ

/-- The function `f` from the ordinal `μ` is cofinal in the ordinal `α`. -/
def IsCofFn (f μ α : V) : Prop := IsFunc f μ α ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ μ ∧ β ⊆ app f ξ

/-- The cofinality of the ordinal `α`: the least `μ` with a cofinal function from `μ` to `α`. -/
noncomputable def cof (α : V) : V := lst fun μ => ∃ f, IsCofFn f μ α

/-- `H(γ)`: the union of the transitive sets of size less than `γ`. -/
noncomputable def Hc (γ : V) : V := sep (Vs γ) fun x => ∃ M, IsTrans M ∧ SizeLt M γ ∧ x ∈ M

/-! ### Cover and approximation -/

/-- The **`δ`-cover property**: every `σ ⊆ N` of size less than `δ` is a subset of some `τ ∈ N` of
size less than `δ`. -/
def HasCover (N : V → Prop) (δ : V) : Prop :=
  ∀ σ, (∀ x, x ∈ σ → N x) → SizeLt σ δ → ∃ τ, N τ ∧ σ ⊆ τ ∧ SizeLt τ δ

/-- The **`δ`-approximation property**: a set `X ⊆ N` belongs to `N` if `X ∩ τ` belongs to `N` for
every `τ ∈ N` of size less than `δ`. -/
def HasApprox (N : V → Prop) (δ : V) : Prop :=
  ∀ X, (∀ x, x ∈ X → N x) → (∀ τ, N τ → SizeLt τ δ → N (X ∩ τ)) → N X

/-- The class `N ⊆ M` has the `δ`-cover property in `M`. -/
def HasCoverIn (M N : V → Prop) (δ : V) : Prop :=
  ∀ σ, M σ → (∀ x, x ∈ σ → N x) → SizeLtIn M σ δ → ∃ τ, N τ ∧ σ ⊆ τ ∧ SizeLtIn M τ δ

/-- The class `N ⊆ M` has the `δ`-approximation property in `M`. -/
def HasApproxIn (M N : V → Prop) (δ : V) : Prop :=
  ∀ X, M X → (∀ x, x ∈ X → N x) → (∀ τ, N τ → SizeLtIn M τ δ → N (X ∩ τ)) → N X

/-- The **uniform `δ`-cover property**: every function `F` on an ordinal `θ` whose values are subsets
of `N` of size less than `δ` has a function `H ∈ N` on `θ` with such values and `F(α) ⊆ H(α)` for all
`α < θ`. -/
def HasUniformCover (N : V → Prop) (δ : V) : Prop :=
  ∀ θ F, IsOrd θ → IsFn F θ →
    (∀ α, α ∈ θ → (∀ x, x ∈ app F α → N x) ∧ SizeLt (app F α) δ) →
    ∃ H, N H ∧ IsFn H θ ∧ ∀ α, α ∈ θ → app F α ⊆ app H α ∧ SizeLt (app H α) δ

/-- The **weak `δ`-cover property**: every `σ ⊆ N` of size `δ` is a subset of some `τ ∈ N` of size
`δ`. -/
def HasWeakCover (N : V → Prop) (δ : V) : Prop :=
  ∀ σ, (∀ x, x ∈ σ → N x) → σ ≼ᶜ δ → δ ≼ᶜ σ → ∃ τ, N τ ∧ σ ⊆ τ ∧ τ ≼ᶜ δ ∧ δ ≼ᶜ τ

/-- The class `M` is closed under sequences of length `δ`. -/
def IsClosedSeq (M : V → Prop) (δ : V) : Prop :=
  ∀ f, IsFn f δ → (∀ α, α ∈ δ → M (app f α)) → M f

/-! ### Forcing over an inner model -/

/-- Every antichain of the forcing notion `(P, R)` that belongs to the class `N` has size less than
`δ` in `N`: the forcing notion is `δ`-cc in `N`. -/
def IsCCIn (N : V → Prop) (P R δ : V) : Prop :=
  ∀ A, N A → A ⊆ P → (∀ p q, p ∈ A → q ∈ A → (∃ r, Le P R r p ∧ Le P R r q) → p = q) →
    SizeLtIn N A δ

/-- `V = N[g]`: the filter `g` is `N`-generic on the forcing notion `(P, R)` of `N`, and every set is
the value of a name in `N`. -/
structure IsForcingExt (N : V → Prop) (P R g : V) : Prop where
  mem_P : N P
  mem_R : N R
  isPoset : IsPoset P R
  generic : IsGenericOver N P R g
  exists_name : ∀ x, ∃ τ, N τ ∧ x = ev g τ

end Defs

/-! ### Embeddings of classes -/

/-- The class function `j` is an elementary embedding of the class `N` in the class `M`. The values
of `j` outside `N` have no role. -/
structure IsClassEmb (j : V → V) (N M : V → Prop) : Prop where
  def_j : DT fun c : Fin 1 → V => j (c 0)
  mem : ∀ x, N x → M (j x)
  elem : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V), (∀ i, N (c i)) →
    (RC M φ (fun i => j (c i)) ↔ RC N φ c)

section Extenders

variable [IsZF V]

/-- `κ` is the critical point of `j`, the least ordinal that `j` moves. -/
def IsCritP (j : V → V) (κ : V) : Prop := IsOrd κ ∧ (∀ α, α ∈ κ → j α = α) ∧ j κ ≠ κ

/-- The least ordinal `α` with `η ≤ j(α)`. -/
noncomputable def lenBase (j : V → V) (η : V) : V := lst fun α => η ⊆ j α

/-- The `N`-extender of length `η` defined by `j`: the function that takes a finite set `s ⊆ η` to
the set of all `Z ∈ N` with `Z ⊆ [η̄]^{<ω}` and `s ∈ j(Z)`, where `η̄` is the least `α` with
`η ≤ j(α)`. -/
noncomputable def derExt (N : V → Prop) (j : V → V) (η : V) : V :=
  lam (fins η) fun s => sep (power (fins (lenBase j η))) fun Z => N Z ∧ s ∈ j Z

/-- `E` is an `N`-extender of length `η`, the class `M` is the transitive collapse of `Ult₀(N, E)`
and `j` is the ultrapower embedding: `j : N → M` is elementary, `E` is the `N`-extender of length `η`
defined by `j`, and every element of `M` is `j(f)(s)` for a function `f ∈ N` and a finite set
`s ⊆ η`. -/
structure IsUltExt (N : V → Prop) (E η : V) (j : V → V) (M : V → Prop) : Prop where
  emb : IsClassEmb j N M
  def_M : DP fun c : Fin 1 → V => M (c 0)
  trans : ∀ x y, M x → y ∈ x → M y
  isOrd : IsOrd η
  exists_le : ∃ α, IsOrd α ∧ η ⊆ j α
  eq : E = derExt N j η
  exists_rep : ∀ y, M y →
    ∃ f s, N f ∧ IsFn f (fins (lenBase j η)) ∧ s ∈ fins η ∧ y = app (j f) s

/-- The image `⋃ {j(x) : x ∈ N}` of the class `N` under `j`, written `j(N)`. -/
def imCls (j : V → V) (N : V → Prop) (y : V) : Prop := ∃ α, IsOrd α ∧ y ∈ j (sep (Vs α) N)

end Extenders

end Woodin2019
