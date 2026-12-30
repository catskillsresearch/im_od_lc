module

public import Woodin2019.Section1.InnerModels
public import Woodin2019.Section1.Constructible
public import SetModel.OrdinalDefinability.HOD

/-!
# The hereditarily ordinal definable sets (Section 1.1)

* `TCl x`: the transitive closure `TC(x)` of the notes, the least transitive set that contains `x` as
  an element.
* `IsHOD x` (Definition 1.9): `x ∈ HOD`.
* `IsOrdDef z`: the element `z` of the structure is definable with ordinal parameters, by a formula of
  the metatheory.
* `theorem1_10`: in a model of ZF, the class HOD is the class of the elements all of whose transitive
  closure consists of elements with this property, and it satisfies ZFC.
* `remark1_32`: `L` and HOD are inner models of ZFC.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The transitive closure `TC(x)` of the notes: the least transitive set `Y` with `x ∈ Y`. -/
noncomputable def TCl (x : V) : V := tc (upair x x)

@[defn] protected theorem DT.TCl {f : (Fin n → V) → V} (hf : DT f) : DT fun c => TCl (f c) := by
  unfold Woodin2019.TCl; prove_def

/-- **Section 1.1** (`txt:1.1-tc`). The set `TC(x)` is the smallest transitive set `Y` with `x ∈ Y`. -/
theorem TCl_spec (x : V) : IsTrans (TCl x) ∧ x ∈ TCl x ∧ ∀ Y, IsTrans Y → x ∈ Y → TCl x ⊆ Y :=
  ⟨isTrans_tc _, subset_tc _ x (by simp), fun Y hY hx =>
    tc_subset hY fun y hy => by simp only [mem_upair, or_self] at hy; exact hy ▸ hx⟩

/-- **Definition 1.9** (`def:1.9`). The set `x` belongs to **HOD** if there is an ordinal `α` such that
`TC(x) ∈ V_α` and every `A ∈ TC(x)` is definable in the structure `(V_α, ∈)` from ordinal
parameters. -/
def IsHOD (x : V) : Prop := ∃ α, IsOrd α ∧ TCl x ∈ Vs α ∧ ∀ A, A ∈ TCl x →
  ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq α ∧ ∀ y, y ∈ Vs α → (snoc s y ∈ Sat (Vs α) c ↔ y = A)

@[defn] protected theorem DP.isHOD {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsHOD (f c) := by unfold Woodin2019.IsHOD; prove_def

/-- A finite sequence of ordinals is hereditarily ordinal definable. -/
theorem ld_hD_of_FinSeq {P α s : V} (hα : IsOrd α) (hs : s ∈ FinSeq α) : HD P s := by
  refine (FinSeq_induction (Q := fun s => s ∈ FinSeq α ∧ HD P s) ⟨empty_mem_FinSeq α, .empty⟩
    (fun s x hx h => ⟨snoc_mem_FinSeq h.1 hx, ?_⟩) hs).2
  obtain ⟨k, hk, h1⟩ := mem_FinSeq.1 h.1
  have h1 : HD P (opair (dom s) x) :=
    .opair (.ord (h1.dom_eq ▸ isOrd_omega.mem hk)) (.ord (hα.mem hx))
  exact h.2.union (h1.upair h1)

/-- The class HOD is the class of the sets that are hereditarily ordinal definable without a further
parameter. -/
theorem isHOD_iff {x : V} : IsHOD x ↔ HD ∅ x := by
  constructor
  · rintro ⟨α, hα, hx, h⟩ u hu
    obtain ⟨c, hc, s, hs, h1⟩ := h u hu
    refine IsOD.of_UP (k := 3) (Φ := fun A d y => y ∈ Vs (d 0) ∧ snoc (d 1) y ∈ Sat (Vs (d 0)) (d 2))
      (c := ![α, s, c]) (by prove_up) (fun i => ?_) fun y => ⟨fun h2 => (h1 y h2.1).1 h2.2, ?_⟩
    · fin_cases i
      · exact (HD.ord hα).isOD
      · exact (ld_hD_of_FinSeq hα hs).isOD
      · exact (HD.of_mem_Vs_omega hc).isOD
    · rintro rfl
      have h3 := isTrans_Vs hα _ hx _ hu
      exact ⟨h3, (h1 y h3).2 rfl⟩
  · intro h
    have hO : DP fun c : Fin 2 → V => IsOrd (c 1) ∧ ∃ α β n, α ∈ c 1 ∧ β ∈ c 1 ∧ n ∈ (omega : V) ∧
      IsOrd α ∧ IsOrd β ∧ IsDefAt α β n ∅ (c 0) := by prove_def
    obtain ⟨b, hb⟩ := exists_collection (F := fun u γ => IsOrd γ ∧ ∃ α β n, α ∈ γ ∧ β ∈ γ ∧
      n ∈ (omega : V) ∧ IsOrd α ∧ IsOrd β ∧ IsDefAt α β n ∅ u) (TCl x) (fun u hu => by
        obtain ⟨α, β, n, hα, hβ, hn, h1⟩ := h u hu
        rcases hα.mem_or_subset hβ with h2 | h2
        · exact ⟨succ β, hβ.succ, α, β, n, mem_succ.2 (.inl h2), mem_succ.2 (.inr rfl), hn, hα, hβ, h1⟩
        · exact ⟨succ α, hα.succ, α, β, n, mem_succ.2 (.inr rfl),
            hβ.mem_of_subset_of_mem hα.succ h2 (mem_succ.2 (.inr rfl)), hn, hα, hβ, h1⟩) hO
    obtain ⟨α₀, hα₀, hc⟩ := exists_Vs_bound ![TCl x, b, omega]
    obtain ⟨ψ, hψ⟩ : UP fun A (c : Fin 4 → A) => IsDefAt (c 0) (c 1) (c 2) ∅ (c 3) := by prove_up
    obtain ⟨Θ, hΘ, h1, -, h2⟩ := exists_reflects isReg_omega hα₀ [⟨4, ψ⟩]
    have h3 := Vs_mono hα₀ hΘ.1 (hΘ.1.1 _ h1)
    have h4 : ∀ {β}, IsOrd β → β ∈ Vs Θ → β ∈ Θ := fun hβ h5 => by
      rwa [mem_Vs hΘ.1, rk_ord hβ] at h5
    refine ⟨Θ, hΘ.1, h3 _ (hc 0), fun u hu => ?_⟩
    obtain ⟨γ, hγb, hγ, α, β, n, hα, hβ, hn, hαo, hβo, h5⟩ := hb u hu
    have hγΘ := h4 hγ (isTrans_Vs hΘ.1 _ (h3 _ (hc 1)) _ hγb)
    have hα' := hΘ.1.1 _ hγΘ _ hα
    have hβ' := hΘ.1.1 _ hγΘ _ hβ
    have hn' := hΘ.1.1 _ (h4 isOrd_omega (h3 _ (hc 2))) _ hn
    have hu' := isTrans_Vs hΘ.1 _ (h3 _ (hc 0)) _ hu
    refine ⟨code ψ, code_mem_Vs ψ, sq ![α, β, n], sq_mem_FinSeq fun i => ?_, fun y hy => ?_⟩
    · fin_cases i <;> assumption
    · have h6 : ∀ i, (![α, β, n, y] : Fin 4 → V) i ∈ Vs Θ := fun i => by
        fin_cases i
        · exact ord_mem_Vs hΘ hα'
        · exact ord_mem_Vs hΘ hβ'
        · exact ord_mem_Vs hΘ hn'
        · exact hy
      have h7 : snoc (sq ![α, β, n]) y = sq ![α, β, n, y] := by
        change _ = snoc (sq fun i : Fin 3 => ![α, β, n, y] i.castSucc) y
        congr 2; funext i; fin_cases i <;> rfl
      rw [h7, sq_mem_Sat ψ h6, h2 ⟨4, ψ⟩ (by simp) _ h6, ← hψ ⟨V⟩]
      exact ⟨fun h8 => h8.unique h5, fun h8 => h8 ▸ h5⟩

/-- The element `z` is definable in the structure `(V, ∈)` from ordinal parameters: a formula of the
language of set theory defines the singleton of `z`. -/
def IsOrdDef (z : V) : Prop := ∃ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (c : Fin n → V),
  (∀ i, IsOrd (c i)) ∧ ∀ y, φ.Realize Empty.elim (Fin.snoc c y) ↔ y = z

/-- The external definability from ordinals agrees with the internal one. -/
theorem isOrdDef_iff {z : V} : IsOrdDef z ↔ IsOD ∅ z := by
  constructor
  · rintro ⟨n, φ, c, hc, h⟩
    exact IsOD.of_UP (Φ := fun A c y => φ.Realize Empty.elim (Fin.snoc c y))
      ⟨φ, fun A c => by simp only [Fin.snoc_init_self]⟩ (fun i => (HD.ord (hc i)).isOD) h
  · rintro ⟨α, β, n, hα, hβ, hn, h⟩
    obtain ⟨ψ, hψ⟩ : UP fun A (c : Fin 4 → A) => IsDefAt (c 0) (c 1) (c 2) ∅ (c 3) := by prove_up
    refine ⟨3, ψ, ![α, β, n], fun i => ?_, fun y => ?_⟩
    · fin_cases i
      · exact hα
      · exact hβ
      · exact isOrd_of_mem_omega hn
    · rw [← hψ ⟨V⟩]
      exact ⟨fun h1 => IsDefAt.unique h1 h, fun h1 => h1 ▸ h⟩

/-- **Theorem 1.10** (`thm:1.10`). Let `(M, E)` be a model of ZF, which is here the structure `V`. Let
`H` be the set of all `X ∈ M` such that every `Z` in the transitive closure of `X`, in the sense of
`(M, E)`, is definable in `(M, E)` from parameters that are ordinals of `(M, E)`. Then:

1. `H` is the set of all `A ∈ M` such that `(M, E) ⊨ "A ∈ HOD"`;
2. `(H, E ↾ H)` satisfies ZFC. -/
theorem theorem1_10 :
    (∀ X : V, (∀ Z, Z ∈ TCl X → IsOrdDef Z) ↔ IsHOD X) ∧
      classSub (fun X : V => ∀ Z, Z ∈ TCl X → IsOrdDef Z) ⊨ ZFC := by
  have h : (fun X : V => ∀ Z, Z ∈ TCl X → IsOrdDef Z) = HD ∅ := funext fun X =>
    propext (forall_congr' fun Z => imp_congr_right fun _ => isOrdDef_iff)
  exact ⟨fun X => (iff_of_eq (congrFun h X)).trans isHOD_iff.symm, h ▸ (models_ZFC : HM (∅ : V) ⊨ ZFC)⟩

/-- **Remark 1.32** (`rem:1.32`). The classes `L` and HOD are inner models of ZFC. The universe needs
only to satisfy ZF. -/
theorem remark1_32 : IsInnerModel (IsL (V := V)) ∧ IsInnerModel (IsHOD (V := V)) := by
  rw [isL_eq, show IsHOD (V := V) = HD ∅ from funext fun _ => propext isHOD_iff]
  refine ⟨⟨by prove_def, fun _ _ h hy => h.mem hy, fun _ h => InL.ord _ h, ?_⟩,
    ⟨by prove_def, fun _ _ h hy => h.mem hy, fun _ h => .ord h, isZFC_HM ∅⟩⟩
  exact isZFC_inL_of_HD (HD.of_subset (.self _) fun u hu =>
    absurd (SetModel.coe_mem_coe.2 hu) (notMem_empty _))

end Woodin2019
