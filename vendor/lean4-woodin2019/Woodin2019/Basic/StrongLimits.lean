module

public import Woodin2019.Basic.Cardinals

/-!
# Strong limit cardinals of large cofinality

* `exists_isStrongLimit`: for every ordinal `α` and every regular cardinal `δ > ω` there is a strong limit
  cardinal `γ > α` with `cof(γ) ≥ δ`. Moreover, `|V_α| < γ` for all `α < γ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The cardinal successor of `|P(V_y ∪ ω)|`. -/
noncomputable def powSucc (y : V) : V := cardSucc (power (Vs y ∪ omega))

omit [IsZFC V] in
@[defn] protected theorem DT.powSucc [IsZFC V] {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => powSucc (f c) := by unfold Woodin2019.powSucc; prove_def

theorem leC_power (y : V) : y ≼ᶜ power y :=
  leC_of (F := fun x => upair x x) (fun x hx => mem_power.2 fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hx) fun x z _ _ h => by
      have h1 : x ∈ upair z z := h ▸ mem_upair.2 (.inl rfl)
      rwa [mem_upair, or_self] at h1

theorem ord_subset_Vs {α : V} (hα : IsOrd α) : α ⊆ Vs α := fun β hβ =>
  (mem_Vs hα).2 (by rwa [rk_ord (hα.mem hβ)])

theorem mem_powSucc {y α : V} : α ∈ powSucc y ↔ IsOrd α ∧ α ≼ᶜ power (Vs y ∪ omega) :=
  (cardSucc_spec ((leC_of_subset fun _ h => mem_union.2 (.inr h)).trans (leC_power _))).2 α

theorem isOrd_powSucc (y : V) : IsOrd (powSucc y) :=
  (cardSucc_spec ((leC_of_subset fun _ h => mem_union.2 (.inr h)).trans (leC_power _))).1.isOrd

theorem self_mem_powSucc {y : V} (hy : IsOrd y) : y ∈ powSucc y :=
  mem_powSucc.2 ⟨hy, (leC_of_subset fun _ h => mem_union.2 (.inl (ord_subset_Vs hy _ h))).trans (leC_power _)⟩

/-- For every ordinal `α` and every regular cardinal `δ > ω` there is a strong limit cardinal `γ > α`
with `cof(γ) ≥ δ`, such that `|V_α| < γ` for all `α < γ`. -/
theorem exists_isStrongLimit {α δ : V} (hα : IsOrd α) (hδ : IsReg δ) :
    ∃ γ : V, IsStrongLimit γ ∧ α ∈ γ ∧ δ ⊆ cof γ ∧
    ∀ β, β ∈ γ → SizeLt (Vs β) γ := by
  let H : V → V → V := fun ξ r => α ∪ bigU ξ fun η => powSucc (app r η)
  have hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by
    change DT fun c : Fin 2 → V => α ∪ bigU (c 0) fun η => powSucc (app (c 1) η)
    prove_def
  let B : V → V := recV H
  have hBd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => B (f c) := fun {m f} hf =>
    DT.recV (H := fun _ => H) (hH.subst (t := ![fun c => c (Fin.castSucc (Fin.last m)),
      fun c => c (Fin.last (m + 1))]) fun i => by fin_cases i <;> exact .var _) hf
  have hB : ∀ ξ z, z ∈ B ξ ↔ z ∈ α ∨ ∃ η, η ∈ ξ ∧ z ∈ powSucc (B η) := fun ξ z => by
    have h1 : B ξ = α ∪ bigU ξ fun η => powSucc (app (lam ξ B) η) := recV_eq ξ hH
    rw [h1, mem_union, mem_bigU]
    refine or_congr_right (exists_congr fun η => and_congr_right fun hη => ?_)
    rw [app_lam hη (hBd (.var 0))]
  have hBO : ∀ ξ, IsOrd (B ξ) := fun ξ => by
    refine mem_induction (P := fun ξ => IsOrd (B ξ)) (by prove_def) (fun ξ ih => ?_) ξ
    refine ⟨fun z hz y hy => ?_, fun z hz => ?_⟩
    · rcases (hB ξ z).1 hz with h1 | ⟨η, hη, h1⟩
      · exact (hB ξ y).2 (.inl (hα.trans hy h1))
      · exact (hB ξ y).2 (.inr ⟨η, hη, (isOrd_powSucc _).trans hy h1⟩)
    · rcases (hB ξ z).1 hz with h1 | ⟨η, hη, h1⟩
      · exact (hα.mem h1).1
      · exact ((isOrd_powSucc _).mem h1).1
  have hlt : ∀ ξ η, η ∈ ξ → B η ∈ B ξ := fun ξ η hη =>
    (hB ξ _).2 (.inr ⟨η, hη, self_mem_powSucc (hBO η)⟩)
  obtain ⟨o, ho⟩ := hδ.1.2.1
  have hex : ∀ x, x ∈ B δ → ∃ η, η ∈ δ ∧ x ∈ B η := fun x hx => by
    rcases (hB δ x).1 hx with h1 | ⟨η, hη, h1⟩
    · exact ⟨o, ho, (hB o x).2 (.inl h1)⟩
    · exact ⟨succ η, hδ.1.2.2 η hη, (hB _ x).2 (.inr ⟨η, mem_succ.2 (.inr rfl), h1⟩)⟩
  have hαB : α ∈ B δ := hα.mem_of_subset_of_mem (hBO δ) (fun z hz => (hB o z).2 (.inl hz)) (hlt δ o ho)
  have hpow : ∀ x, x ∈ B δ → SizeLt (power x) (B δ) := fun x hx => by
    obtain ⟨η, hη, h1⟩ := hex x hx
    refine ⟨crd (power (Vs (B η) ∪ omega)), (hB δ _).2 (.inr ⟨η, hη, mem_powSucc.2
      ⟨(isCard_crd _).1, crd_leC _⟩⟩), (power_leC (leC_of_subset fun z hz =>
        mem_union.2 (.inl (ord_subset_Vs (hBO η) _ ((hBO η).trans hz h1))))).trans (leC_crd _)⟩
  have hωB : omega ⊆ B δ := fun n hn => (hB δ n).2 (.inr ⟨o, ho, mem_powSucc.2 ⟨isOrd_omega.mem hn,
    (leC_of_subset fun z hz => mem_union.2 (.inr (isOrd_omega.trans hz hn))).trans (leC_power _)⟩⟩)
  have hC : IsCard (B δ) := ⟨hBO δ, fun β hβ h1 => by
    obtain ⟨μ, hμ, h2⟩ := hpow β hβ
    exact not_power_leC β (h2.trans ((leC_of_subset ((hBO δ).1 μ hμ)).trans h1))⟩
  refine ⟨B δ, ⟨hC, hωB, hpow⟩, hαB, ?_, fun β hβ => ?_⟩
  swap
  · obtain ⟨η, hη, h1⟩ := hex β hβ
    refine ⟨crd (power (Vs (B η) ∪ omega)), (hB δ _).2 (.inr ⟨η, hη, mem_powSucc.2
      ⟨(isCard_crd _).1, crd_leC _⟩⟩), (((leC_of_subset ?_).trans (leC_power _))).trans (leC_crd _)⟩
    exact fun z hz => mem_union.2 (.inl (Vs_mono ((hBO η).mem h1) (hBO η) ((hBO η).1 _ h1) z hz))
  refine ((isOrd_cof _).mem_or_subset hδ.1.1).resolve_left fun h1 => ?_
  obtain ⟨f, hf, h2⟩ := exists_isCofFn (hBO δ)
  obtain ⟨g, hg, h3⟩ := exists_fn (R := fun ξ η => η ∈ δ ∧ app f ξ ∈ B η) (cof (B δ))
    fun ξ hξ => hex _ (hf.app_mem hξ)
  obtain ⟨β, hβ, h4⟩ := hδ.2 _ h1 g (hg.isFunc fun ξ hξ => (h3 ξ hξ).1)
  obtain ⟨ξ, hξ, h5⟩ := h2 _ (hlt δ β hβ)
  have h6 := (hBO β).1 _ (hlt β _ (h4 ξ hξ)) _ (h3 ξ hξ).2
  exact mem_irrefl _ (h5 _ h6)

end Woodin2019
