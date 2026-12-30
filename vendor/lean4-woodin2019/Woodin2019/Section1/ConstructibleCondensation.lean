module

public import Woodin2019.Section1.Constructible
public import SetModel.SetTheory.LevyLevels
public import SetModel.SetTheory.LeastLevel
public import Woodin2019.Basic.ElementaryHulls
public import SetModel.SetTheory.ConstructibleCodes
public import SetModel.OrdinalDefinability.Defs
public import SetModel.Determinacy.ContinuouslyIllfounded
public import SetModel.Suslin.TreeTypes
public import Woodin2019.Section1.DeterminacyGames

/-!
# Countable transitive models and condensation

* `ld_countable_transitive`: a countable subset of a transitive set `M` is contained, up to collapse, in a
  countable transitive set with the same truths as `M`.
* `exists_condensing`: there is a sentence that is true in every model of ZF in which all sets are
  constructible, and such that every nonempty transitive set in which it is true is a level `L_γ` with `γ` a
  limit ordinal.
* `ld_condense`: if `V = L`, then a formula that is true in `V` at subsets of `V_ω` is true at these sets in
  a level `L_γ` with `γ` a countable limit ordinal.

References: T. Jech, *Set Theory*, third millennium edition, Chapter 13; K. J. Devlin, *Constructibility*,
Chapter II.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Truth in a set -/

theorem ld_rIn_renameF {N : V} {m : ℕ} (g : Fin n → Fin m) (φ : L.BoundedFormula Empty n)
    {c : Fin m → V} (hc : ∀ i, c i ∈ N) : RIn N (renameF g φ) c ↔ RIn N φ (c ∘ g) :=
  (rIn_iff _ fun i => ⟨c i, hc i⟩).trans ((realize_renameF ..).trans
    (rIn_iff φ fun i => (⟨c (g i), hc (g i)⟩ : setSub N)).symm)

section ZF

variable [IsZF V]

/-- The set of the values of a finite tuple. -/
theorem ld_exists_range : ∀ {n : ℕ} (c : Fin n → V), ∃ F : V, (∀ x, x ∈ F ↔ ∃ i, x = c i) ∧ F ≼ᶜ omega
  | 0, _ => ⟨∅, fun x => ⟨fun h => (notMem_empty x h).elim, fun ⟨i, _⟩ => i.elim0⟩,
      leC_of_subset fun x h => (notMem_empty x h).elim⟩
  | n + 1, c => by
      obtain ⟨F, hF, h1⟩ := ld_exists_range fun i : Fin n => c i.castSucc
      refine ⟨F ∪ upair (c (Fin.last n)) (c (Fin.last n)), fun x => ?_, ?_⟩
      · rw [mem_union, hF, mem_upair, or_self]
        constructor
        · rintro (⟨i, h⟩ | h)
          · exact ⟨_, h⟩
          · exact ⟨_, h⟩
        · rintro ⟨i, h⟩
          revert h
          refine Fin.lastCases (fun h => .inr h) (fun i h => .inl ⟨i, h⟩) i
      · exact union_leC_omega h1 (singleton_leC_omega _)

end ZF

/-! ### Countable elementary submodels -/

section ZFC

variable [IsZFC V]

theorem ld_smallCard_omega1 : SmallCard (cardSucc (omega : V)) :=
  smallCard_hartogs (.refl _) omega_prod_leC isOmega1_cardSucc.1 isOmega1_cardSucc.2

theorem ld_leC_omega_iff {x : V} : SizeLt x (cardSucc (omega : V)) ↔ x ≼ᶜ omega :=
  ⟨fun ⟨_, hα, h⟩ => h.trans ((isOmega1_cardSucc.2 _).1 hα).2, fun h =>
    ⟨omega, (isOmega1_cardSucc.2 _).2 ⟨isOrd_omega, .refl _⟩, h⟩⟩

/-- A countable subset `S` of a transitive set `M` is contained, up to collapse, in a countable transitive
set `N` with the same truths as `M`. The elements of `S` that are subsets of a transitive set `T ⊆ S` belong
to `N`, and the formulas have the same truth values at these elements in `N` as in `M`. -/
theorem ld_countable_transitive {M S T : V} (hM : IsTrans M) (hT : IsTrans T) (hTS : T ⊆ S) (hS : S ⊆ M)
    (hS0 : ∃ x, x ∈ S) (hSc : S ≼ᶜ omega) : ∃ N, IsTrans N ∧ N ≼ᶜ omega ∧
      (∀ x, x ∈ S → x ⊆ T → x ∈ N) ∧ ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V),
        (∀ i, c i ∈ S ∧ c i ⊆ T) → (RIn N φ c ↔ RIn M φ c) := by
  obtain ⟨N, h1, h2, h3, h4⟩ :=
    exists_transitive_hull ld_smallCard_omega1 hM hT hTS hS hS0 (ld_leC_omega_iff.2 hSc)
  exact ⟨N, h1, ld_leC_omega_iff.1 h2, h3, h4⟩

/-- A formula that is true at subsets of `V_ω` in a transitive set is true at these sets in a countable
transitive set that contains the elements of `V_ω`. -/
theorem ld_countable_of_Vs_omega {M : V} (hM : IsTrans M) (hω : Vs omega ⊆ M) (c : Fin n → V)
    (hc : ∀ i, c i ∈ M ∧ c i ⊆ Vs omega) : ∃ N, IsTrans N ∧ N ≼ᶜ omega ∧ Vs omega ⊆ N ∧ (∀ i, c i ∈ N) ∧
      ∀ φ : L.BoundedFormula Empty n, RIn N φ c ↔ RIn M φ c := by
  obtain ⟨F, hF, hFc⟩ := ld_exists_range c
  have hT := isTrans_Vs (isOrd_omega (V := V))
  obtain ⟨N, h1, h2, h3, h4⟩ := ld_countable_transitive (S := Vs omega ∪ F) hM hT
    (fun _ h => mem_union.2 (.inl h)) (fun x hx => (mem_union.1 hx).elim (hω x) fun hx => by
      obtain ⟨i, rfl⟩ := (hF x).1 hx; exact (hc i).1)
    ⟨∅, mem_union.2 (.inl (ord_mem_Vs isLim_omega empty_mem_omega))⟩ (union_leC_omega Vs_omega_leC hFc)
  have h5 : ∀ i, c i ∈ Vs omega ∪ F := fun i => mem_union.2 (.inr ((hF _).2 ⟨i, rfl⟩))
  exact ⟨N, h1, h2, fun x hx => h3 x (mem_union.2 (.inl hx)) (hT x hx), fun i => h3 _ (h5 i) (hc i).2,
    fun φ => h4 φ c fun i => ⟨h5 i, (hc i).2⟩⟩

end ZFC

/-! ### Condensation -/

/-- **The condensation lemma.** There is a sentence `σ` that is true in every model of ZF in which every set
is constructible, and such that every nonempty transitive set `N` with `(N, ∈) ⊨ σ` is a level `L_γ` of the
constructible hierarchy, for a limit ordinal `γ`. -/
theorem exists_condensing : ∃ σ : L.BoundedFormula Empty 0,
    (∀ A : ZModel.{u}, (∀ x : A, InL ∅ x) → σ.Realize Empty.elim (![] : Fin 0 → A)) ∧
      ∀ (A : ZModel.{u}) (N : A), IsTrans N → (∃ x, x ∈ N) → RIn N σ ![] →
        ∃ γ, IsLim γ ∧ N = Lv ∅ γ := by
  have h1 : S1 fun A (c : Fin 3 → A) => (IsOrd (c 1) ∧ c 2 = Lv ∅ (c 1)) ∧ c 0 ∈ c 2 :=
    ((D1.isOrd (.var 1)).and (D1.eq (.var 2) (.Lv .empty (.var 1)))).and (D1.mem (.var 0) (.var 2)) |>.pos
  obtain ⟨ψ, -, h2, h3, -⟩ := h1.exists_rIn
  have h0 : ∀ {A : Type u} (x a z : A), (Fin.snoc (Fin.snoc (Fin.snoc (![] : Fin 0 → A) x) a) z : Fin 3 → A) =
      ![x, a, z] := fun x a z => by funext i; fin_cases i <;> rfl
  refine ⟨∀' ∃' ∃' ψ, fun A h => ?_, fun A N hN hne h => ?_⟩
  · simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, h0]
    intro x
    obtain ⟨α, hα, hx⟩ := h x
    exact ⟨α, Lv ∅ α, (h2 A _).1 ⟨⟨hα, rfl⟩, hx⟩⟩
  · have h4 : ∀ x, x ∈ N → ∃ α, α ∈ N ∧ IsOrd α ∧ Lv ∅ α ∈ N ∧ x ∈ Lv ∅ α := fun x hx => by
      have h5 := h x hx
      rw [rIn_ex] at h5
      obtain ⟨a, ha, h5⟩ := h5
      rw [rIn_ex] at h5
      obtain ⟨z, hz, h5⟩ := h5
      rw [h0] at h5
      obtain ⟨⟨h6, h7⟩, h8⟩ := h3 A N _ hN (fun i => by fin_cases i <;> assumption) h5
      change z = Lv ∅ a at h7
      change x ∈ z at h8
      exact ⟨a, ha, h6, h7 ▸ hz, h7 ▸ h8⟩
    let B : A := sep N fun α => IsOrd α ∧ Lv ∅ α ∈ N
    have hB : ∀ α, α ∈ B ↔ α ∈ N ∧ IsOrd α ∧ Lv ∅ α ∈ N := fun α => mem_sep
    have hγ : IsOrd (sUnion B) := isOrd_sUnion fun α hα => ((hB α).1 hα).2.1
    -- the ordinals in `B` have no largest element
    have h5 : ∀ α, α ∈ B → ∃ β, β ∈ B ∧ α ∈ β := fun α hα => by
      obtain ⟨-, h6, h7⟩ := (hB α).1 hα
      obtain ⟨β, hβ, h8, h9, h10⟩ := h4 _ h7
      refine ⟨β, (hB β).2 ⟨hβ, h8, h9⟩, (h6.mem_or_subset h8).resolve_right fun h11 => ?_⟩
      exact mem_irrefl _ (Lv_mono h11 _ h10)
    have hlim : IsLim (sUnion B) := by
      refine ⟨hγ, ?_, fun δ hδ => ?_⟩
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨α, h6, h7, h8, -⟩ := h4 x hx
        obtain ⟨β, hβ, h9⟩ := h5 α ((hB α).2 ⟨h6, h7, h8⟩)
        exact ⟨α, mem_sUnion.2 ⟨β, hβ, h9⟩⟩
      · obtain ⟨α, hα, hδ⟩ := mem_sUnion.1 hδ
        obtain ⟨β, hβ, h9⟩ := h5 α hα
        have hα' := ((hB α).1 hα).2.1
        have hβ' := ((hB β).1 hβ).2.1
        refine mem_sUnion.2 ⟨β, hβ, (hα'.mem hδ).succ.mem_of_subset_of_mem hβ' (fun z hz => ?_) h9⟩
        rcases mem_succ.1 hz with hz | rfl
        · exact hα'.1 _ hδ _ hz
        · exact hδ
    refine ⟨_, hlim, ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨α, h6, h7, h8, h9⟩ := h4 x hx
      exact Lv_mono (fun δ hδ => mem_sUnion.2 ⟨α, (hB α).2 ⟨h6, h7, h8⟩, hδ⟩) x h9
    · rw [Lv_lim hlim, mem_bigU] at hx
      obtain ⟨δ, hδ, hx⟩ := hx
      obtain ⟨α, hα, hδ⟩ := mem_sUnion.1 hδ
      obtain ⟨-, h6, h7⟩ := (hB α).1 hα
      exact hN _ h7 _ (Lv_mono (h6.1 _ hδ) x hx)

/-- **Condensation, for truth in `V`.** Assume that every set is constructible. A formula that is true in
`V` at finitely many subsets of `V_ω` is true at these sets in a level `L_γ`, where `γ` is a countable limit
ordinal and `L_γ` is countable. -/
theorem ld_condense [IsZFC V] (h : ∀ x : V, InL ∅ x) (φ : L.BoundedFormula Empty n) (c : Fin n → V)
    (hc : ∀ i, c i ⊆ Vs omega) (hφ : φ.Realize Empty.elim c) :
    ∃ γ, IsLim γ ∧ Lv ∅ γ ≼ᶜ omega ∧ (∀ i, c i ∈ Lv ∅ γ) ∧ RIn (Lv ∅ γ) φ c := by
  obtain ⟨σ, h1, h2⟩ := exists_condensing.{u}
  obtain ⟨α₀, hα₀, h3⟩ := exists_Vs_bound (Fin.snoc c (Vs omega) : Fin (n + 1) → V)
  obtain ⟨Θ, hΘ, h4, -, h5⟩ := exists_reflects isReg_omega hα₀ [⟨n, φ⟩, ⟨0, σ⟩]
  have h6 := Vs_mono hα₀ hΘ.1 (hΘ.1.1 _ h4)
  have hT := isTrans_Vs hΘ.1
  have h7 : Vs omega ∈ Vs Θ := by simpa using h6 _ (h3 (Fin.last n))
  have h8 : ∀ i, c i ∈ Vs Θ := fun i => by simpa using h6 _ (h3 i.castSucc)
  obtain ⟨N, hN, hNc, hωN, hcN, h9⟩ := ld_countable_of_Vs_omega hT (hT _ h7) c fun i => ⟨h8 i, hc i⟩
  have h10 : ∀ g : Fin 0 → Fin n, (![] : Fin 0 → V) = c ∘ g := fun g => funext fun i => i.elim0
  have h11 : RIn N σ ![] := by
    let g : Fin 0 → Fin n := fun i => i.elim0
    rw [h10 g, ← ld_rIn_renameF g σ hcN, h9, ld_rIn_renameF g σ h8, ← h10 g,
      h5 ⟨0, σ⟩ (by simp) _ fun i => i.elim0]
    exact h1 ⟨V⟩ h
  obtain ⟨γ, hγ, rfl⟩ := h2 ⟨V⟩ N hN ⟨∅, hωN _ (ord_mem_Vs isLim_omega empty_mem_omega)⟩ h11
  exact ⟨γ, hγ, hNc, hcN, (h9 φ).2 ((h5 ⟨n, φ⟩ (by simp) _ h8).2 hφ)⟩

end Woodin2019
