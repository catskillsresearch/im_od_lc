module

public import Woodin2019.Section1.LargeCardinals
public import SetModel.SetTheory.ConstructibleChoice
public import SetModel.Embeddings.Cofinality
public import SetModel.Embeddings.Relativization

/-!
# The constructible universe (Section 1.1)

Definition 1.1 is `Vs`, with the equations of `definition1_1`. The definable power set `P_Def(X)` is
`PDef X`.

* `Lc α` (Definition 1.2): the level `L_α`, with the equations of `definition1_2`.
* `IsL x` (Definition 1.3): `x ∈ L`. `isL_iff`: `L` is the class `InL ∅`.
* `VeqL V` (Definition 1.4): the axiom `V = L`.
* `PDefRel M W`: the binary relation `W` on `M` is definable with parameters in `(M, ∈)`.
* `theorem1_5_1`: the axiom of choice, from `V = L`.
* `theorem1_6`: `L` satisfies ZFC and `V = L`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The hierarchies -/

/-- **Definition 1.1** (`def:1.1`). The levels of the cumulative hierarchy satisfy `V_0 = ∅`,
`V_{α+1} = P(V_α)`, and `V_α = ⋃ {V_β | β < α}` for limit ordinals `α`. -/
theorem definition1_1 : Vs (∅ : V) = ∅ ∧ (∀ α : V, IsOrd α → Vs (succ α) = power (Vs α)) ∧
    ∀ α : V, IsLim α → Vs α = bigU α Vs := by
  refine ⟨ext fun x => ?_, fun α => Vs_succ, fun α hα => ext fun x => ?_⟩
  · rw [mem_Vs']; simp
  · rw [mem_Vs', mem_bigU]
    constructor
    · rintro ⟨β, hβ, hx⟩
      exact ⟨succ β, hα.2.2 β hβ, mem_Vs'.2 ⟨β, mem_succ.2 (.inr rfl), hx⟩⟩
    · rintro ⟨β, hβ, hx⟩
      obtain ⟨γ, hγ, hx⟩ := mem_Vs'.1 hx
      exact ⟨γ, hα.1.1 β hβ γ hγ, hx⟩

/-- **Definition 1.2** (`def:1.2`). The level `L_α` of the effective cumulative hierarchy, by
recursion on `α`. The recursion takes the union of the sets `P_Def(L_β)` for `β < α`; the equations of
the notes are `definition1_2`. -/
noncomputable def Lc (α : V) : V := recV (fun α g => bigU α fun β => PDef (app g β)) α

@[defn] protected theorem DT.Lc {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Lc (f c) := by
  unfold Woodin2019.Lc; prove_def

theorem Lc_eq (α : V) : Lc α = bigU α fun β => PDef (Lc β) := by
  rw [Lc, recV_eq]
  exact bigU_congr fun β hβ => by rw [app_lam hβ]; rfl

theorem mem_Lc {α x : V} : x ∈ Lc α ↔ ∃ β, β ∈ α ∧ x ∈ PDef (Lc β) := by rw [Lc_eq, mem_bigU]

theorem isTrans_Lc (α : V) : IsTrans (Lc α) := by
  refine mem_induction (P := fun α => IsTrans (Lc α)) (by prove_def) (fun α ih y hy z hz => ?_) α
  obtain ⟨β, hβ, h⟩ := mem_Lc.1 hy
  exact mem_Lc.2 ⟨β, hβ, subset_PDef (ih β hβ) z ((mem_PDef.1 h).1 z hz)⟩

theorem Lc_mono {α β : V} (h : α ⊆ β) : Lc α ⊆ Lc β := fun _ hx =>
  let ⟨γ, hγ, hx⟩ := mem_Lc.1 hx; mem_Lc.2 ⟨γ, h γ hγ, hx⟩

theorem Lc_succ (α : V) : Lc (succ α) = PDef (Lc α) := ext fun x => by
  rw [mem_Lc]
  refine ⟨?_, fun h => ⟨α, mem_succ.2 (.inr rfl), h⟩⟩
  rintro ⟨β, hβ, h⟩
  rcases mem_succ.1 hβ with h1 | rfl
  · exact subset_PDef (isTrans_Lc α) x (mem_Lc.2 ⟨β, h1, h⟩)
  · exact h

/-- **Definition 1.2** (`def:1.2`), the equations: `L_0 = ∅`, `L_{α+1} = P_Def(L_α)`, and
`L_α = ⋃ {L_β | β < α}` for limit ordinals `α`. -/
theorem definition1_2 : Lc (∅ : V) = ∅ ∧ (∀ α : V, IsOrd α → Lc (succ α) = PDef (Lc α)) ∧
    ∀ α : V, IsLim α → Lc α = bigU α Lc := by
  refine ⟨ext fun x => ?_, fun α _ => Lc_succ α, fun α hα => ext fun x => ?_⟩
  · rw [mem_Lc]; simp
  · rw [mem_bigU]
    refine ⟨fun h => ?_, fun ⟨β, hβ, h⟩ => Lc_mono (hα.1.1 β hβ) x h⟩
    obtain ⟨β, hβ, h⟩ := mem_Lc.1 h
    exact ⟨succ β, hα.2.2 β hβ, by rwa [Lc_succ]⟩

/-- **Definition 1.3** (`def:1.3`). The class `L` of the sets `x` with `x ∈ L_α` for some ordinal
`α`. -/
def IsL (x : V) : Prop := ∃ α : V, IsOrd α ∧ x ∈ Lc α

@[defn] protected theorem DP.isL {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsL (f c) := by
  unfold Woodin2019.IsL; prove_def

variable (V) in
/-- **Definition 1.4** (`def:1.4`). The axiom `V = L`: every set belongs to `L`. -/
def VeqL : Prop := ∀ x : V, IsL x

theorem PDef_empty {x : V} : x ∈ PDef (∅ : V) ↔ x = ∅ := by
  constructor
  · exact fun h => ext fun y => ⟨(mem_PDef.1 h).1 y, fun h => (notMem_empty y h).elim⟩
  · rintro rfl
    exact mem_PDef_of_formula (fun _ h => h) (⊥ : L.BoundedFormula Empty 1) (c := ![])
      (fun i => i.elim0) fun x hx => (notMem_empty x hx).elim

/-- The hierarchy `Lv ∅`, which begins with `{∅} = L_1`, is one step ahead of the hierarchy `L_α` at the
finite levels, and the two agree at the infinite levels. -/
theorem Lv_empty_eq {α : V} (hα : IsOrd α) :
    (α ∈ (omega : V) → Lv ∅ α = Lc (succ α)) ∧ ((omega : V) ⊆ α → Lv ∅ α = Lc α) := by
  have h0 : ∀ x : V, x ∈ tc (upair ∅ ∅) ↔ x ∈ PDef (Lc (∅ : V)) := fun x => by
    rw [definition1_2.1, PDef_empty, mem_tc]
    simp only [mem_upair, or_self]
    refine ⟨?_, .inl⟩
    rintro (h | ⟨y, rfl, h⟩)
    · exact h
    · rcases mem_tc.1 h with h | ⟨y, h, -⟩ <;> exact (notMem_empty _ h).elim
  refine mem_induction (P := fun α => IsOrd α → (α ∈ (omega : V) → Lv ∅ α = Lc (succ α)) ∧
    ((omega : V) ⊆ α → Lv ∅ α = Lc α)) (by prove_def) (fun α ih hα => ⟨fun h => ?_, fun h => ?_⟩) α hα
  · refine ext fun x => ?_
    rw [mem_Lv, mem_Lc, h0]
    constructor
    · rintro (hx | ⟨β, hβ, hx⟩)
      · exact ⟨∅, empty_mem_succ h, hx⟩
      · rw [(ih β hβ (hα.mem hβ)).1 (isOrd_omega.1 α h β hβ)] at hx
        exact ⟨succ β, succ_mem_succ_of_mem_nat h hβ, hx⟩
    · rintro ⟨β, hβ, hx⟩
      rcases omega_cases (isOrd_omega.1 _ (succ_mem_omega h) β hβ) with rfl | ⟨γ, hγ, rfl⟩
      · exact .inl hx
      · have h1 : γ ∈ α := (mem_succ.1 hβ).elim (fun h1 => hα.1 _ h1 _ (mem_succ.2 (.inr rfl)))
          fun h1 => h1 ▸ mem_succ.2 (.inr rfl)
        exact .inr ⟨γ, h1, by rwa [(ih γ h1 (hα.mem h1)).1 hγ]⟩
  · refine ext fun x => ?_
    rw [mem_Lv, mem_Lc, h0]
    constructor
    · rintro (hx | ⟨β, hβ, hx⟩)
      · exact ⟨∅, h _ empty_mem_omega, hx⟩
      · rcases (hα.mem hβ).mem_or_subset isOrd_omega with h1 | h1
        · rw [(ih β hβ (hα.mem hβ)).1 h1] at hx
          exact ⟨succ β, h _ (succ_mem_omega h1), hx⟩
        · rw [(ih β hβ (hα.mem hβ)).2 h1] at hx
          exact ⟨β, hβ, hx⟩
    · rintro ⟨β, hβ, hx⟩
      rcases (hα.mem hβ).mem_or_subset isOrd_omega with h1 | h1
      · rcases omega_cases h1 with rfl | ⟨γ, hγ, rfl⟩
        · exact .inl hx
        · exact .inr ⟨γ, h _ hγ, by rwa [(ih γ (h _ hγ) (hα.mem (h _ hγ))).1 hγ]⟩
      · exact .inr ⟨β, hβ, by rwa [(ih β hβ (hα.mem hβ)).2 h1]⟩

/-- The class `L` is the class `L(∅)`. -/
theorem isL_iff {x : V} : IsL x ↔ InL ∅ x := by
  constructor
  · rintro ⟨α, hα, hx⟩
    rcases hα.mem_or_subset isOrd_omega with h | h
    · refine ⟨α, hα, ?_⟩
      rw [(Lv_empty_eq hα).1 h]
      exact Lc_mono (fun _ => mem_succ.2 ∘ .inl) x hx
    · exact ⟨α, hα, by rwa [(Lv_empty_eq hα).2 h]⟩
  · rintro ⟨α, hα, hx⟩
    rcases hα.mem_or_subset isOrd_omega with h | h
    · exact ⟨succ α, hα.succ, by rwa [← (Lv_empty_eq hα).1 h]⟩
    · exact ⟨α, hα, by rwa [← (Lv_empty_eq hα).2 h]⟩

theorem isL_eq : IsL (V := V) = InL ∅ := funext fun _ => propext isL_iff

theorem VeqL.inL (h : VeqL V) (x : V) : InL ∅ x := isL_iff.1 (h x)

/-! ### Theorem 1.5 -/

/-- The binary relation `W` on `M` is definable with parameters in the structure `(M, ∈)`: there are a
formula `c` and a finite sequence `s` of parameters in `M` such that `(a, b) ∈ W` exactly if `c` is
true in `(M, ∈)` at `s⌢a⌢b`, for all `a, b ∈ M`. -/
def PDefRel (M W : V) : Prop := W ⊆ prod M M ∧ ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq M ∧
  ∀ a, a ∈ M → ∀ b, b ∈ M → (opair a b ∈ W ↔ snoc (snoc s a) b ∈ Sat M c)

@[defn] protected theorem DP.pDefRel {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => PDefRel (f c) (g c) := by unfold Woodin2019.PDefRel; prove_def

/-- **Theorem 1.5(1)** (Gödel; `thm:1.5(1)`). Assume `V = L`. Then the axiom of choice holds. -/
theorem theorem1_5_1 (h : VeqL V) : IsZFC V :=
  isZFC_of_forall_HD (P := ∅) (HD.of_forall_inL h.inL .empty)

/-! ### Theorem 1.6 -/

/-- **Theorem 1.6** (Gödel; `thm:1.6`). Let `(M, E)` be a model of ZF, which is here the structure
`V`, and let `L^M` be the class of all `X ∈ M` with `(M, E) ⊨ "X ∈ L"`. Then `(L^M, E ↾ L^M)` satisfies
ZFC, and it satisfies `V = L`. -/
theorem theorem1_6 : classSub (IsL (V := V)) ⊨ ZFC ∧
    ∀ _ : IsZF (classSub (IsL (V := V))), VeqL (classSub (IsL (V := V))) := by
  rw [isL_eq]
  have h1 : InL.base (∅ : V) = ∅ := (InL.emb (∅ : V)).inj (by rw [EndEmb.map_empty]; rfl)
  have h2 : ∀ x : classSub (InL (∅ : V)), InL ∅ x := fun x => h1 ▸ InL.forall_base ∅ x
  have : IsZFC (classSub (InL (∅ : V))) := isZFC_of_forall_HD (P := ∅) (HD.of_forall_inL h2 .empty)
  exact ⟨models_ZFC, fun _ x => isL_iff.2 (h2 x)⟩

end Woodin2019
