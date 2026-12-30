module

public import Woodin2019.Basic.Cardinals
public import Woodin2019.Section1.DeterminacyDegrees
public import Woodin2019.Section1.DeterminacyGames
public import Woodin2019.Section1.DeterminacyTuring
public import SetModel.HODWoodin.DegreeModels
public import SetModel.Suslin.LargerModel
public import SetModel.Suslin.OrdinalDeterminacy
public import SetModel.Determinacy.CodingLemma
public import SetModel.OrdinalDefinability.MeasuresAboveTheta

/-!
# Games and determinacy axioms (Section 1.7)

The game `G_A` on a set `X` with the payoff set `A ⊆ X^ω` is determined if `IsDet X evs A`; here `evs`
is the set of the even numbers, the moves of Player I (`text1_7_games`). The axiom of determinacy is
`AD V`.

* `ADR V`: the axiom of determinacy for games on the reals.
* `lemma1_69`: AD implies Turing Determinacy.
* `lemma1_70`: some game on `ω₁` is not determined.
* `Tht V` (Definition 1.71): the ordinal `Θ`.
* `text1_7_theta_choice`: `Θ = c⁺` under the axiom of choice.
* `text1_7_theta_limit`: under AD, `Θ` is a limit cardinal.
* `lemma1_72`: under AD, `P(α)` is an image of the reals for `α < Θ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Games -/

/-- **Section 1.7** (`txt:1.7-games`). The game `G_A` on `X` with the payoff set `A ⊆ X^ω` is
determined exactly if there is a function `τ : X^{<ω} → X` that is a winning strategy for one of the
players. The function `τ` is a winning strategy for Player I if every `f ∈ X^ω` with
`f(2k) = τ(f|2k)` for all `k < ω` belongs to `A`, and a winning strategy for Player II if no `f ∈ X^ω`
with `f(2k + 1) = τ(f|(2k + 1))` for all `k < ω` belongs to `A`. -/
theorem text1_7_games {X A : V} : IsDet X evs A ↔ ∃ τ, IsFunc τ (FinSeq X) X ∧
    ((∀ f, IsFunc f omega X →
        (∀ k, k ∈ (omega : V) → app f (dbl k) = app τ (rst f (dbl k))) → f ∈ A) ∨
      ∀ f, IsFunc f omega X →
        (∀ k, k ∈ (omega : V) → app f (succ (dbl k)) = app τ (rst f (succ (dbl k)))) → f ∉ A) := by
  have hE : ∀ {k : V}, k ∈ (omega : V) → dbl k ∈ (evs : V) := fun hk => mem_evs.2 ⟨dbl_mem hk, _, hk, rfl⟩
  have hO : ∀ {k : V}, k ∈ (omega : V) → succ (dbl k) ∈ (omega : V) \ evs := fun hk =>
    mem_sdiff.2 ⟨succ_mem_omega (dbl_mem hk), succ_dbl_notMem_evs hk⟩
  have h1 : ∀ σ f : V, Follows σ evs f ↔
      ∀ k, k ∈ (omega : V) → app f (dbl k) = app σ (rst f (dbl k)) := fun σ f => by
    refine ⟨fun h k hk => h _ (dbl_mem hk) (hE hk), fun h n hn hnE => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (mem_evs_iff hn).1 hnE
    exact h k hk
  have h2 : ∀ σ f : V, Follows σ (omega \ evs) f ↔
      ∀ k, k ∈ (omega : V) → app f (succ (dbl k)) = app σ (rst f (succ (dbl k))) := fun σ f => by
    refine ⟨fun h k hk => h _ (succ_mem_omega (dbl_mem hk)) (hO hk), fun h n hn hnE => ?_⟩
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hn
    · exact ((mem_sdiff.1 hnE).2 (hE hk)).elim
    · exact h k hk
  constructor
  · rintro (⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩)
    · exact ⟨τ, hτ, .inl fun f hf h3 => h f hf ((h1 _ _).2 h3)⟩
    · exact ⟨τ, hτ, .inr fun f hf h3 => (mem_sdiff.1 (h f hf ((h2 _ _).2 h3))).2⟩
  · rintro ⟨τ, hτ, h | h⟩
    · exact .inl ⟨τ, hτ, fun f hf h3 => h f hf ((h1 _ _).1 h3)⟩
    · exact .inr ⟨τ, hτ, fun f hf h3 => mem_sdiff.2 ⟨mem_funcs.2 hf, h f hf ((h2 _ _).1 h3)⟩⟩

variable (V) in
/-- The axiom **AD_ℝ** (`def:1.7-adr`): for every `A ⊆ (ω^ω)^ω`, the game on `ω^ω` given by `A` is
determined. -/
def ADR : Prop := ∀ A, A ⊆ funcs omega (Rl V) → IsDet (Rl V) evs A

@[defn] theorem DP.adr : DP fun _ : Fin n → V => ADR V := by unfold ADR; prove_def

/-- **Lemma 1.69** (Martin; `lem:1.69`). Assume AD. Then Turing Determinacy holds. The proof needs
no form of choice. The proof is Martin's: a winning strategy in the game on `ω` given by a set of reals
that is invariant under Turing equivalence is the base of a cone, see `isDegree_TRed`. -/
theorem lemma1_69 (h : AD V) : TuringDet V :=
  turingDet_iff.2 fun A hA hinv => isDegree_TRed.cone (h A hA) hinv

/-- **Lemma 1.70** (`lem:1.70`). There is a set `A ⊆ ω₁^ω` such that the game on `ω₁` given by `A` is
not determined. This is a theorem of ZF. The proof is the standard one. If all games on `ω₁` are
determined, then AD holds, so that there is no sequence of distinct reals of length `ω₁`. In the game in
which Player I plays an ordinal `α < ω₁` and Player II plays a real that codes `α`, Player I has no
winning strategy, and a winning strategy for Player II gives such a sequence. -/
theorem lemma1_70 : ∃ A : V, A ⊆ funcs omega (cardSucc omega) ∧
    ¬ IsDet (cardSucc omega) evs A :=
  ld_exists_not_isDet isOmega1_cardSucc

/-! ### The ordinal `Θ` -/

variable (V) in
/-- **Definition 1.71** (`def:1.71`). The ordinal **`Θ`** is the supremum of the ordinals `α` such that
there is a surjection `π : ω^ω → α`. -/
noncomputable def Tht : V := lst fun θ => ∀ α, IsOrd α → IsImR α → α ⊆ θ

@[defn] theorem DT.Tht : DT fun _ : Fin n → V => Tht V := by unfold Woodin2019.Tht; prove_def

/-- The ordinal `Θ` is the set of the ordinals that are empty or an image of the reals. -/
theorem isTheta_Tht : IsTheta (Tht V) := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  have h1 : ∀ α, IsOrd α → IsImR α → α ⊆ θ := fun α hα h => hθ.1.1 _ (hθ.mem_of_isImR hα h)
  obtain ⟨h2, h3, h4⟩ := lst_spec (P := fun θ : V => ∀ α, IsOrd α → IsImR α → α ⊆ θ) hθ.1 h1
  suffices h : Tht V = θ from h ▸ hθ
  rcases h2.mem_or_subset hθ.1 with h | h
  · have h5 := hθ.isLim.2.2 _ h
    have h6 : succ (Tht V) ⊆ Tht V :=
      h3 _ h2.succ (hθ.isImR h5 fun h0 => notMem_empty (Tht V) (h0 ▸ mem_succ.2 (.inr rfl)))
    exact (mem_irrefl _ (h6 _ (mem_succ.2 (.inr rfl)))).elim
  · exact Subset.antisymm (lst_subset (P := fun θ : V => ∀ α, IsOrd α → IsImR α → α ⊆ θ) hθ.1 h1) h

/-- **Section 1.7** (`txt:1.7-theta-limit`). Assume AD. Then `Θ` is a limit cardinal. -/
theorem text1_7_theta_limit (h : AD V) :
    IsCard (Tht V) ∧ ∀ κ, κ ∈ Tht V → ∃ μ, μ ∈ Tht V ∧ IsCard μ ∧ κ ∈ μ := by
  have hθ := isTheta_Tht (V := V)
  have hcard : ∀ κ, κ ∈ Tht V → ∃ μ, μ ∈ Tht V ∧ IsCard μ ∧ κ ∈ μ := fun κ hκ => by
    -- the ordinals that inject into the infinite ordinal `κ ∪ ω`
    have h1 := hθ.isOrd.union_mem hκ hθ.omega_mem
    have hO := hθ.isOrd.mem h1
    obtain ⟨μ, hμ, h2⟩ := exists_hartogs (κ ∪ omega)
    refine ⟨μ, h.hartogs_mem_theta hθ h1 (fun z hz => mem_union.2 (.inr hz)) hμ.1 h2, hμ, ?_⟩
    exact (h2 _).2 ⟨hθ.isOrd.mem hκ, leC_of_subset fun z hz => mem_union.2 (.inl hz)⟩
  refine ⟨⟨hθ.isOrd, fun κ hκ h1 => ?_⟩, hcard⟩
  obtain ⟨μ, hμ, h2, h3⟩ := hcard κ hκ
  exact h2.2 κ h3 ((leC_of_subset (hθ.isOrd.1 _ hμ)).trans h1)

/-- **Lemma 1.72** (Moschovakis; `lem:1.72`). Assume AD and let `α < Θ`. Then there is a surjection
`π : ω^ω → P(α)`. -/
theorem lemma1_72 (h : AD V) {α : V} (hα : α ∈ Tht V) :
    ∃ π, IsFunc π (Rl V) (power α) ∧
      ∀ s, s ∈ power α → ∃ x, x ∈ Rl V ∧ app π x = s := by
  have hθ := isTheta_Tht (V := V)
  by_cases h0 : α = ∅
  · subst h0
    exact isImR_of (F := fun _ => ∅) (fun _ _ => mem_power.2 (Subset.refl _)) fun s hs =>
      ⟨cstR ∅, cstR_mem empty_mem_omega, (eq_empty_iff.2 fun z hz =>
        notMem_empty z (mem_power.1 hs z hz)).symm⟩
  · exact h.isImR_power (hθ.isOrd.mem hα) (hθ.isImR hα h0)

end ZF

section ZFC

variable [IsZFC V]

/-- **Section 1.7** (`txt:1.7-choice`). The axiom of determinacy contradicts the axiom of choice. -/
theorem text1_7_choice : ¬ AD V := fun h => by
  obtain ⟨κ, hκ, h1, -⟩ := exists_card (Rl V)
  exact not_Rl_leC_omega (h.countable_of_leC_ord (.refl _) hκ.1 h1)

/-- **Section 1.7** (`txt:1.7-theta-choice`). Assuming the axiom of choice, `Θ = c⁺`, where `c` is the
cardinality of `ω^ω`. -/
theorem text1_7_theta_choice : Tht V = cardSucc (crd (Rl V)) := by
  have hθ := isTheta_Tht (V := V)
  obtain ⟨-, h2⟩ := cardSucc_spec (omega_leC_Rl.trans (leC_crd (Rl V)))
  refine ext fun α => (hθ.2 α).trans (Iff.trans (and_congr_right fun _ => ?_) (h2 α).symm)
  constructor
  · rintro (rfl | ⟨g, -, hg⟩)
    · exact leC_of_subset fun z hz => (notMem_empty z hz).elim
    · exact (leC_of_surj (F := app g) hg).trans (leC_crd _)
  · intro h
    refine or_iff_not_imp_left.2 fun h0 => ?_
    exact exists_surj (h.trans (crd_leC _)) (nonempty_iff.1 h0)

end ZFC

end Woodin2019
