module

public import Woodin2019.Defs
public import SetModel.UniversallyBaire.OfTrees
public import Woodin2019.DefsUltimateL

/-!
# Universally Baire sets (Section 2)

A set `A ⊆ ω^ω` is universally Baire if `IsUB A`, and `uBs V` is the set `Γ^∞` of the universally Baire
sets. A tree on `ω × λ` is given as the set of the pairs `(s, t)` of sequences of the same length for
which the sequence of the pairs `(s(i), t(i))` belongs to the tree (`IsTreeOn`); `IsBranch T lam x f`
says that `(x, f) ∈ [T]`, and `proj T lam` is the projection `p[T]`.

* `definition2_1`: the definition of the universally Baire sets.
* `IsLamSuslin lam A` (Definition 2.2): the set `A` is `λ`-Suslin.
* `lemma2_3`: universally Baire sets and trees that project to complements in generic extensions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- **Definition 2.1** (`def:2.1`). The set `A ⊆ ω^ω` is **universally Baire** if for all topological
spaces `Ω` and all continuous functions `π : Ω → ω^ω` the set `π⁻¹[A]` has the property of Baire in
`Ω`. -/
theorem definition2_1 [IsZF V] {A : V} : IsUB A ↔ A ⊆ Rl V ∧
    ∀ Ω τ π, IsTop Ω τ → IsContR Ω τ π → HasBP Ω τ (pre Ω π A) := Iff.rfl

/-- **Definition 2.2** (`def:2.2`). The set `A ⊆ ω^ω` is **`λ`-Suslin**, for an ordinal `λ`, if there is
a tree `T` on `ω × λ` with `A = p[T]`. -/
def IsLamSuslin [IsZF V] (lam A : V) : Prop := IsOrd lam ∧ ∃ T, IsTreeOn T lam ∧ A = proj T lam

@[defn] protected theorem DP.isLamSuslin [IsZF V] {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsLamSuslin (f c) (g c) := by unfold IsLamSuslin; prove_def

/-- **Lemma 2.3** (`lem:2.3`). Suppose that `A ⊆ ω^ω`. Then `A` is universally Baire if and only if for
all partial orders `ℙ` there are `λ` and trees `S`, `T` on `ω × λ` such that

* `p[S] = A` and `p[T] = ω^ω \ A`;
* if `G ⊆ ℙ` is `V`-generic, then `p[S] = (ω^ω)^{V[G]} \ p[T]` in `V[G]`.

Generic filters exist over the countable models, so `V` is countable. -/
theorem lemma2_3 [IsZFC V] [Countable V] {A : V} (hA : A ⊆ Rl V) :
    IsUB A ↔ ∀ ℙ : ForcingNotion V, ∃ lam S T, IsOrd lam ∧ IsTreeOn S lam ∧ IsTreeOn T lam ∧
      (proj S lam = A ∧ proj T lam = Rl V \ A) ∧ ∀ G : Generic ℙ,
        proj (G.chkEmb S) (G.chkEmb lam) = Rl G.Ext \ proj (G.chkEmb T) (G.chkEmb lam) := by
  rw [isUB_iff_isCompl hA]
  refine forall_congr' fun ℙ => ⟨?_, ?_⟩
  · rintro ⟨S, T, lam, h⟩
    exact ⟨lam, S, T, h.isOrd, h.tree₀, h.tree₁, ⟨h.proj₀, h.proj₁⟩, h.generic⟩
  · rintro ⟨lam, S, T, h1, h2, h3, ⟨h4, h5⟩, h6⟩
    exact ⟨S, T, lam, h1, h2, h3, h4, h5, h6⟩

end Woodin2019
