module

public import Woodin2019.Section6.BukovskyLogic

/-!
# The Lindenbaum algebra of an infinitary theory

Let `S` be a set of formulas that is closed under negations and under conjunctions of size less than `θ` (`IsLang S θ`),
and let `J` be a set of theories `T ⊆ S` with the closure properties of the inconsistent theories (`IsIncon S J`). The
elements of `J` are called inconsistent. This file has the part of the proof of the claim (1.1) of Theorem 6.5 that uses
only these properties and the fact that the formulas of an inconsistent theory are not all true.

* `thP S J T`, `thR S J T`: the forcing notion `P_T` of the formulas `φ ∈ S` that are consistent with `T`,
  where `φ ≤ ψ` if `T ∪ {φ, ¬ψ}` is inconsistent. This is the set of the nonzero elements of the
  Lindenbaum algebra of `T`, as a preorder.
* `incon_of_incompat`, `not_incon_of_le`: two formulas are incompatible in `P_T` if and only if they are
  inconsistent with each other over `T`.
* `exists_tru_of_dense`: if `P_T` is `δ`-cc in the inner model `N` and all formulas of `T` are true, then every dense
  subset of `P_T` in `N` has an element that is true.
* `thI S J`: the set `I` of the closed consistent theories.
* `exists_maximal_antichain`: if `T ∈ I` and `P_T` is not `δ`-cc, then `P_T` has a maximal antichain of size `δ`.
* `exists_theory`: if `N` has the uniform `δ`-cover property, then there is a theory `T ∈ N` whose
  formulas are true and such that `P_T` is `δ`-cc in `N`.
* `exists_generic_theory`: the set of the true formulas in `S` is an `N`-generic filter on `P_T`, for this theory `T`.
* `GenData.extCls_of_app_mem`: a set of ordinals that is read off from the generic filter belongs to the extension.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Poset

variable {V : Type u} [L.Structure V] {n : ℕ} [IsZF V]

/-- The conditions of the forcing notion `P_T`: the formulas in `S` that are consistent with `T`. -/
noncomputable def thP (S J T : V) : V := sep S fun φ => ins T φ ∉ J

@[defn] protected theorem DT.thP {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => thP (f c) (g c) (h c) := by unfold thP; prove_def

/-- The order of the forcing notion `P_T`: `φ ≤ ψ` if `T ∪ {φ, ¬ψ}` is inconsistent. -/
noncomputable def thR (S J T : V) : V :=
  sep (prod (thP S J T) (thP S J T)) fun w => ins (ins T (pfst w)) (fNeg (psnd w)) ∈ J

@[defn] protected theorem DT.thR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => thR (f c) (g c) (h c) := by unfold thR; prove_def

variable {S J T φ ψ χ θ : V}

theorem mem_thP : φ ∈ thP S J T ↔ φ ∈ S ∧ ins T φ ∉ J := mem_sep

theorem le_thR : Le (thP S J T) (thR S J T) φ ψ ↔
    φ ∈ thP S J T ∧ ψ ∈ thP S J T ∧ ins (ins T φ) (fNeg ψ) ∈ J := by
  unfold Le thR
  rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  tauto

theorem isPoset_th (hS : IsLang S θ) (hJ : IsIncon S J) (hT : T ⊆ S) (hcon : T ∉ J) :
    IsPoset (thP S J T) (thR S J T) := by
  refine ⟨?_, fun φ hφ => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := hS.nonempty
    by_contra hn
    push Not at hn
    have h1 : ∀ ψ, ψ ∈ S → ins T ψ ∈ J := fun ψ hψ => by
      by_contra h; exact hn ψ (mem_thP.2 ⟨hψ, h⟩)
    exact hcon (hJ.cut_one hT (h1 _ (hS.neg _ hφ)) (h1 _ hφ))
  · have h := mem_thP.1 hφ
    exact (le_thR.2 ⟨hφ, hφ, hJ.ax (ins_subset (ins_subset hT h.1) (hS.neg _ h.1))
      (mem_ins.2 (.inl (self_mem_ins _ _))) (self_mem_ins _ _)⟩)
  · intro φ ψ χ h1 h2
    obtain ⟨hφ, hψ, h1⟩ := le_thR.1 h1
    obtain ⟨-, hχ, h2⟩ := le_thR.1 h2
    have h3 := mem_thP.1 hφ
    have h4 := mem_thP.1 hψ
    have h5 := mem_thP.1 hχ
    have h6 : ins (ins T φ) (fNeg χ) ⊆ S := ins_subset (ins_subset hT h3.1) (hS.neg _ h5.1)
    refine (le_thR.2 ⟨hφ, hχ, hJ.cut_one (φ := ψ) h6 (hJ.mono h1 (fun x hx => ?_)
      (ins_subset h6 (hS.neg _ h4.1))) (hJ.mono h2 (fun x hx => ?_) (ins_subset h6 h4.1))⟩)
    · simp only [mem_ins] at hx ⊢; tauto
    · simp only [mem_ins] at hx ⊢; tauto

/-- Two conditions of `P_T` that have no common extension are inconsistent with each other. -/
theorem incon_of_incompat (hθ : SmallCard θ) (hS : IsLang S θ) (hJ : IsIncon S J) (hT : T ⊆ S) (hφ : φ ∈ thP S J T)
    (hψ : ψ ∈ thP S J T) (h : ¬ ∃ χ, Le (thP S J T) (thR S J T) χ φ ∧ Le (thP S J T) (thR S J T) χ ψ) :
    ins (ins T φ) ψ ∈ J := by
  by_contra hc
  have h1 := (mem_thP.1 hφ).1
  have h2 := (mem_thP.1 hψ).1
  have hr : fConj (upair φ ψ) ∈ S := hS.conj_pair hθ h1 h2
  have hU : ins (ins T φ) ψ ⊆ S := ins_subset (ins_subset hT h1) h2
  have hrP : fConj (upair φ ψ) ∈ thP S J T := by
    refine mem_thP.2 ⟨hr, fun h3 => hc (hJ.cut_one (φ := fConj (upair φ ψ)) hU ?_ ?_)⟩
    · have h4 := ins_subset hU (hS.neg _ hr)
      refine hJ.nconj (Φ := upair φ ψ) h4 (self_mem_ins _ _) fun χ hχ => ?_
      have h5 : χ ∈ S := by rcases mem_upair.1 hχ with rfl | rfl <;> assumption
      refine hJ.ax (φ := χ) (ins_subset h4 (hS.neg _ h5)) ?_ (self_mem_ins _ _)
      rcases mem_upair.1 hχ with rfl | rfl <;> simp [mem_ins]
    · exact hJ.mono h3 (fun x hx => by simp only [mem_ins] at hx ⊢; tauto) (ins_subset hU hr)
  have key : ∀ χ, χ ∈ S → χ ∈ upair φ ψ →
      ins (ins T (fConj (upair φ ψ))) (fNeg χ) ∈ J := fun χ hχS hχ => by
    have h4 := ins_subset (ins_subset hT hr) (hS.neg _ hχS)
    exact hJ.conj (Φ := upair φ ψ) h4 (by simp [mem_ins]) (hJ.ax (φ := χ) (union_subset h4 fun x hx => by
      rcases mem_upair.1 hx with rfl | rfl <;> assumption) (mem_union.2 (.inr hχ))
      (mem_union.2 (.inl (self_mem_ins _ _))))
  exact h ⟨_, le_thR.2 ⟨hrP, hφ, key φ h1 (mem_upair.2 (.inl rfl))⟩,
    le_thR.2 ⟨hrP, hψ, key ψ h2 (mem_upair.2 (.inr rfl))⟩⟩

/-- A theory that has a common extension in `P_T` with every formula of `Φ` as an upper bound is
consistent with `Φ`. -/
theorem not_incon_of_le (hJ : IsIncon S J) (hT : T ⊆ S) {Φ : V} (hχ : χ ∈ thP S J T)
    (h : ∀ φ, φ ∈ Φ → φ ∈ thP S J T ∧ ins (ins T χ) (fNeg φ) ∈ J) :
    ins T χ ∪ Φ ∉ J := fun hc =>
  (mem_thP.1 hχ).2 (hJ.cut (ins_subset hT (mem_thP.1 hχ).1) (fun φ hφ => (h φ hφ).2) hc)

/-- The set `I` in the proof of Theorem 6.5: the consistent theories `T ⊆ S` that contain `¬φ` whenever
`T ∪ {φ}` is inconsistent. -/
noncomputable def thI (S J : V) : V :=
  sep (power S) fun T => T ∉ J ∧ ∀ φ, φ ∈ S → ins T φ ∈ J → fNeg φ ∈ T

@[defn] protected theorem DT.thI {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => thI (f c) (g c) := by
  unfold thI; prove_def

theorem mem_thI : T ∈ thI S J ↔ T ⊆ S ∧ T ∉ J ∧ ∀ φ, φ ∈ S → ins T φ ∈ J → fNeg φ ∈ T := by
  unfold thI; rw [mem_sep, mem_power]

/-- Let `T'` be a consistent theory. The set of the formulas `φ` such that `T' ∪ {¬φ}` is inconsistent belongs to
`I`, if it is consistent. -/
theorem closure_mem_thI (hS : IsLang S θ) (hJ : IsIncon S J) (hT : T ⊆ S)
    (hcon : sep S (fun φ => ins T (fNeg φ) ∈ J) ∉ J) :
    sep S (fun φ => ins T (fNeg φ) ∈ J) ∈ thI S J := by
  refine mem_thI.2 ⟨fun φ hφ => ((mem_sep).1 hφ).1, hcon, fun φ hφ h => (mem_sep).2 ⟨hS.neg _ hφ, ?_⟩⟩
  set T' := sep S fun φ => ins T (fNeg φ) ∈ J with hT'
  have hU : ins T (fNeg (fNeg φ)) ⊆ S := ins_subset hT (hS.neg _ (hS.neg _ hφ))
  refine hJ.cut (Φ := ins T' φ) hU (fun ψ hψ => ?_) (hJ.mono h (fun x hx => mem_union.2 (.inr hx))
    (union_subset hU (hJ.subset h)))
  rcases mem_ins.1 hψ with h1 | rfl
  · obtain ⟨h2, h3⟩ := (mem_sep).1 (hT' ▸ h1)
    exact hJ.mono h3 (fun x hx => by simp only [mem_ins] at hx ⊢; tauto) (ins_subset hU (hS.neg _ h2))
  · exact hJ.ax (φ := fNeg ψ) (ins_subset hU (hS.neg _ hφ)) (self_mem_ins _ _)
      (subset_ins _ _ _ (self_mem_ins _ _))

end Poset

/-- The negations of the formulas in a set `x ⊆ S` belong to `S`. -/
theorem repl_fNeg_subset {V : Type u} [L.Structure V] [IsZF V] {S θ x : V} (hS : IsLang S θ) (hx : x ⊆ S) :
    repl x fNeg ⊆ S := fun y hy => by
  obtain ⟨φ, hφ, rfl⟩ := (mem_repl).1 hy
  exact hS.neg _ (hx _ hφ)

theorem repl_fNeg_sizeLt {V : Type u} [L.Structure V] [IsZFC V] {θ x : V} (_hθ : SmallCard θ) (h : SizeLt x θ) :
    SizeLt (repl x fNeg) θ := SmallCard.repl (by prove_def) h

section InnerModel

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} (hN : IsInnerModel N)
  [IsZFC (classSub N)] {δ θ S J T : classSub N}

include hN

/-- Let `P_T` be `δ`-cc in `N`, and let all formulas of `T` be true. Then every dense subset of `P_T` in `N` has an
element that is true. -/
theorem exists_tru_of_dense (hθ : SmallCard θ) (hδθ : δ ∈ θ) (hS : IsLang S θ) (hJ : IsIncon S J) (hT : T ⊆ S)
    {Tr : V → Prop} (hTr : IsTruth Tr) (hsound : ∀ {T : classSub N}, T ∈ J → ¬ ∀ φ, φ ∈ T → Tr (hN.emb φ))
    (htr : ∀ φ : classSub N, φ ∈ T → Tr φ) (hcc : IsCC (thP S J T) (thR S J T) δ)
    {D : classSub N} (hD : D ⊆ thP S J T)
    (hdense : ∀ φ, φ ∈ thP S J T → ∃ ψ, ψ ∈ D ∧ Le (thP S J T) (thR S J T) ψ φ) :
    ∃ φ : classSub N, φ ∈ D ∧ Tr φ := by
  have hP := isPoset_th hS hJ hT fun h => hsound h htr
  obtain ⟨B, hB, hAC, hmax⟩ := exists_maximal_ac hP hD
  have hBS : B ⊆ S := fun φ hφ => (mem_thP.1 (hD _ (hB φ hφ))).1
  -- the formula `ν` says that all elements of the antichain `B` are false
  let ν := fConj (repl B fNeg)
  have hBδ : SizeLt B θ := let ⟨α, hα, h⟩ := hcc B hAC; ⟨α, hθ.isOrd.trans hα hδθ, h⟩
  have hν : ν ∈ S := hS.conj _ (repl_fNeg_subset hS hBS) (repl_fNeg_sizeLt hθ hBδ)
  have hνK : ins T ν ∈ J := by
    by_contra hc
    have hνP : ν ∈ thP S J T := mem_thP.2 ⟨hν, hc⟩
    obtain ⟨d, hd, hdν⟩ := hdense ν hνP
    obtain ⟨a, ha, r, hra, hrd⟩ := hmax d hd
    have hrν := (le_thR.1 (hP.trans hrd hdν)).2.2
    have hra' := (le_thR.1 hra).2.2
    have hrP := hra.1
    have hr := (mem_thP.1 hrP).1
    refine not_incon_of_le hJ hT (Φ := upair ν a) hrP (fun φ hφ => ?_) ?_
    · rcases mem_upair.1 hφ with rfl | rfl
      · exact ⟨hνP, hrν⟩
      · exact ⟨hra.2.1, hra'⟩
    · have h1 : ins T r ∪ upair ν a ⊆ S := union_subset (ins_subset hT hr) fun x hx => by
        rcases mem_upair.1 hx with rfl | rfl
        · exact hν
        · exact hBS _ ha
      refine hJ.conj (Φ := repl B fNeg) h1 (by simp [ν]) (hJ.ax (φ := a)
        (union_subset h1 (repl_fNeg_subset hS hBS)) (by simp) ?_)
      exact mem_union.2 (.inr (mem_repl_of_mem ha (by prove_def)))
  by_contra hn
  push Not at hn
  refine hsound hνK fun φ hφ => ?_
  rcases mem_ins.1 hφ with h | rfl
  · exact htr φ h
  · rw [hN.emb.map_fConj, hTr.conj, hN.emb.forall_mem]
    intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := (mem_repl).1 hψ
    rw [hN.emb.map_fNeg, hTr.neg]
    exact hn φ (hB φ hφ)

omit hN [IsZFC V] in
/-- **Maximal antichains of size `δ`**, the set `e(T)` of the clause (3.2) in the proof of Theorem 6.5. Let `T ∈ I`,
and suppose that `P_T` is not `δ`-cc. Then there is a set `e` of formulas of size `δ` that is an antichain of `P_T`
and has `⋁ e ∈ T`, so it is a maximal antichain.

Let `B` be an antichain of size `δ`, and let `ν` be the formula that says that all elements of `B` are false. If `ν` is
consistent with `T`, then `e = B ∪ {ν}`, and otherwise `e = B`. -/
theorem exists_maximal_antichain (hθ : SmallCard θ) (hS : IsLang S θ) (hJ : IsIncon S J) (hδθ : δ ∈ θ)
    (hδ : IsCard δ) (hω : omega ⊆ δ)
    (hT : T ∈ thI S J) (h : ¬ IsCC (thP S J T) (thR S J T) δ) :
    ∃ e, e ⊆ S ∧ e ≼ᶜ δ ∧ IsAC (thP S J T) (thR S J T) e ∧ ¬ SizeLt e δ ∧ fDisj e ∈ T := by
  obtain ⟨hTS, -, hcl⟩ := mem_thI.1 hT
  unfold IsCC at h
  push Not at h
  obtain ⟨B, hB, hBδ⟩ := h
  have hBδ' : δ ≼ᶜ B := by
    by_contra h; exact hBδ (hδ.sizeLt_iff.2 h)
  obtain ⟨f, hf, hinj⟩ := hBδ'
  have hfd : DT fun c : Fin 1 → classSub N => app f (c 0) := by prove_def
  obtain ⟨E, hE⟩ : ∃ E, E = repl δ (app f) := ⟨_, rfl⟩
  have hEB : E ⊆ B := fun x hx => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hfd).1 (hE ▸ hx); exact hf.app_mem hξ
  have hEδ : E ≼ᶜ δ := hE ▸ repl_leC _ hfd
  have hδE : δ ≼ᶜ E := leC_of (F := app f) (fun ξ hξ => hE ▸ mem_repl_of_mem hξ hfd) hinj hfd
  have hEP : ∀ x, x ∈ E → x ∈ thP S J T := fun x hx => hB.1 _ (hEB x hx)
  have hES : E ⊆ S := fun x hx => (mem_thP.1 (hEP x hx)).1
  have hEsmall : SizeLt E θ := ⟨δ, hδθ, hEδ⟩
  have hnS := repl_fNeg_subset hS hES
  obtain ⟨ν, hν⟩ : ∃ ν, ν = fConj (repl E fNeg) := ⟨_, rfl⟩
  have hνS : ν ∈ S := hν ▸ hS.conj _ hnS (repl_fNeg_sizeLt hθ hEsmall)
  -- a theory that contains `ν` and an element of `E` is inconsistent
  have key : ∀ {U x : classSub N}, U ⊆ S → ν ∈ U → x ∈ E → x ∈ U → U ∈ J := fun hU h1 h2 h3 =>
    hJ.conj (Φ := repl E fNeg) hU (hν ▸ h1) (hJ.ax (union_subset hU hnS)
      (mem_union.2 (.inl h3)) (mem_union.2 (.inr (mem_repl_of_mem h2 (by prove_def)))))
  by_cases hc : ins T ν ∈ J
  · exact ⟨E, hES, hEδ, ⟨hEP, fun p q hp hq => hB.2 p q (hEB p hp) (hEB q hq)⟩,
      fun h => hδ.sizeLt_iff.1 h hδE, by have := hcl ν hνS hc; rwa [hν] at this⟩
  have hνP : ν ∈ thP S J T := mem_thP.2 ⟨hνS, hc⟩
  have hEν : ∀ x, x ∈ E → ¬ ∃ r, Le (thP S J T) (thR S J T) r x ∧
      Le (thP S J T) (thR S J T) r ν := by
    rintro x hx ⟨r, h1, h2⟩
    refine not_incon_of_le hJ hTS (Φ := upair ν x) h1.1 (fun φ hφ => ?_) (key ?_ (by simp) hx (by simp))
    · rcases mem_upair.1 hφ with rfl | rfl
      · exact ⟨hνP, (le_thR.1 h2).2.2⟩
      · exact ⟨h1.2.1, (le_thR.1 h1).2.2⟩
    · refine union_subset (ins_subset hTS (mem_thP.1 h1.1).1) fun y hy => ?_
      rcases mem_upair.1 hy with rfl | rfl
      · exact hνS
      · exact hES _ hx
  have heS : ins E ν ⊆ S := ins_subset hES hνS
  have heδ : ins E ν ≼ᶜ δ := union_leC_card (leC_of_subset hω) hEδ
    (leC_of (F := fun _ => ∅) (fun _ _ => hω _ empty_mem_omega) fun x y hx hy _ => by
      rw [mem_upair, or_self] at hx hy
      rw [hx, hy])
  refine ⟨ins E ν, heS, heδ, ⟨fun x hx => ?_, fun p q hp hq hpq => ?_⟩, fun h => ?_, ?_⟩
  · rcases mem_ins.1 hx with h1 | rfl
    · exact hEP x h1
    · exact hνP
  · obtain ⟨r, h1, h2⟩ := hpq
    rcases mem_ins.1 hp with h3 | rfl <;> rcases mem_ins.1 hq with h4 | rfl
    · exact hB.2 p q (hEB p h3) (hEB q h4) ⟨r, h1, h2⟩
    · exact (hEν p h3 ⟨r, h1, h2⟩).elim
    · exact (hEν q h4 ⟨r, h2, h1⟩).elim
    · rfl
  · exact hδ.sizeLt_iff.1 h (hδE.trans (leC_of_subset (subset_ins _ _)))
  · -- the disjunction of `e` is derivable
    have hn' := repl_fNeg_subset hS heS
    have hφ := hS.conj _ hn' (repl_fNeg_sizeLt hθ ⟨δ, hδθ, heδ⟩)
    refine hcl _ hφ (hJ.conj (Φ := repl (ins E ν) fNeg) (ins_subset hTS hφ) (self_mem_ins _ _) ?_)
    have hU := union_subset (ins_subset hTS hφ) hn'
    refine hJ.nconj (Φ := repl E fNeg) hU ?_ fun ψ hψ => ?_
    · rw [← hν]
      exact mem_union.2 (.inr (mem_repl_of_mem (self_mem_ins _ _) (by prove_def)))
    · have hψS : ψ ∈ S := hnS ψ hψ
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hψ
      exact hJ.ax (φ := fNeg x) (ins_subset hU (hS.neg _ hψS)) (subset_ins _ _ _ (mem_union.2 (.inr
        (mem_repl_of_mem (subset_ins _ _ _ hx) (by prove_def))))) (self_mem_ins _ _)

/-- **The choice of the theory.** Let `N` have the uniform `δ`-cover property, and let `Tr` be a truth predicate such
that the formulas of an inconsistent theory are not all true. Then there is a theory `T ∈ N` whose formulas are true and
such that the forcing notion `P_T` is `δ`-cc in `N`.

This is the argument (3.1) to (6.1) of the notes, for the set `I` of closed consistent theories (`thI`) and the
maximal antichains `e(T)` of size `δ` (`exists_maximal_antichain`). -/
theorem exists_theory (hθ : SmallCard θ) (hS : IsLang S θ) (hJ : IsIncon S J) (hδθ : δ ∈ θ) (hδ : IsReg (δ : V))
    (hω : omega ∈ (δ : V)) (hc : HasUniformCover N δ) {Tr : V → Prop} (hTr : IsTruth Tr)
    (hsound : ∀ {T : classSub N}, T ∈ J → ¬ ∀ φ, φ ∈ T → Tr (hN.emb φ)) :
    ∃ T : classSub N, T ⊆ S ∧ (∀ φ : classSub N, φ ∈ T → Tr φ) ∧
      IsCC (thP S J T) (thR S J T) δ := by
  have hTrd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => Tr (f c) := fun hf =>
    hTr.definable.subst (t := fun _ => _) fun _ => hf
  by_contra hno
  push Not at hno
  have hδcard := hδ.isCard
  have hδc : IsCard δ := (isCardIn_iff hN.trans δ).1 hδcard.isCardIn
  have hsize : ∀ x : classSub N, SizeLt x δ ↔ SizeLt (x : V) δ := fun x => by
    rw [← sizeLtIn_iff hN.trans, hN.sizeLtIn_iff_sizeLt x.property hδcard]
  have hδo : IsOrd δ := hN.emb.isOrd_iff.1 hδ.1.1
  have hωδ : omega ⊆ δ := hδo.1 _ (hN.emb.mem_iff.1 (by rw [hN.emb.map_omega]; exact hω))
  -- the set `I`, enumerated by an ordinal of `N`
  obtain ⟨ζ, t, hζ, ht, hran, -⟩ := exists_ordinal_enum (thI S J)
  have htI : ∀ ξ, ξ ∈ ζ → app t ξ ∈ thI S J := fun ξ hξ => by
    rw [← hran]; exact mem_ran.2 ⟨ξ, ht.opair_app_mem hξ⟩
  have htS : ∀ ξ, ξ ∈ ζ → app t ξ ⊆ S := fun ξ hξ => (mem_thI.1 (htI ξ hξ)).1
  -- the maximal antichains `e(T)`, for the `T ∈ I` such that `P_T` is not `δ`-cc
  obtain ⟨E, hE, hE'⟩ := exists_fn (R := fun T E => E ⊆ S ∧
      (¬ IsCC (thP S J T) (thR S J T) δ →
        IsAC (thP S J T) (thR S J T) E ∧ ¬ SizeLt E δ ∧ fDisj E ∈ T)) (thI S J) (fun T hT => by
    by_cases h : IsCC (thP S J T) (thR S J T) δ
    · exact ⟨∅, fun x hx => (notMem_empty x hx).elim, fun h' => (h' h).elim⟩
    · obtain ⟨e, h1, -, h2, h3, h4⟩ := exists_maximal_antichain hθ hS hJ hδθ hδc hωδ hT h
      exact ⟨e, h1, fun _ => ⟨h2, h3, h4⟩⟩) (by prove_def)
  let g : classSub N → classSub N := fun ξ => app E (app t ξ)
  have hgd : DT fun c : Fin 1 → classSub N => g (c 0) := by prove_def
  have hgS : ∀ ξ, ξ ∈ ζ → g ξ ⊆ S := fun ξ hξ => (hE' _ (htI ξ hξ)).1
  let C := lam ζ g
  -- the choice in `V` of a formula that is false and belongs to `T`, or is true and belongs to `e(T)`
  obtain ⟨F, hF, hF'⟩ := exists_fn (R := fun ξ x => (x ∈ app (t : V) ξ ∧ ¬ Tr x) ∨
      ((∀ φ, φ ∈ app (t : V) ξ → Tr φ) ∧ x ∈ app (C : V) ξ ∧ Tr x)) (ζ : V) (fun ξ hξ => by
    obtain ⟨ξ, hξ', rfl⟩ := hN.emb.mem_map.1 hξ
    have h1 : app (t : V) (hN.emb ξ) = hN.emb (app t ξ) := (hN.emb.map_app _ _).symm
    have h2 : app (C : V) (hN.emb ξ) = hN.emb (g ξ) := by
      rw [← app_lam hξ' hgd]; exact (hN.emb.map_app _ _).symm
    rw [h1, h2]
    by_cases h3 : ∀ φ, φ ∈ hN.emb (app t ξ) → Tr φ
    · -- `⋁ e(T) ∈ T` is true, so an element of `e(T)` is true
      have h4 := (hE' _ (htI ξ hξ')).2 (hno _ (htS ξ hξ') fun φ hφ => h3 _ (hN.emb.mem_iff.2 hφ))
      have h5 := h3 _ (hN.emb.mem_iff.2 h4.2.2)
      rw [hN.emb.map_fDisj, hTr.disj] at h5
      obtain ⟨x, h5, h6⟩ := h5
      exact ⟨x, .inr ⟨h3, h5, h6⟩⟩
    · push Not at h3
      obtain ⟨φ, h3, h4⟩ := h3
      exact ⟨φ, .inl ⟨h3, h4⟩⟩) (by prove_def)
  -- the cover of the choice in `N`
  have hsd : DT fun c : Fin 1 → V => upair (app F (c 0)) (app F (c 0)) := by prove_def
  obtain ⟨H, hHN, -, hH'⟩ := hc ζ (lam (ζ : V) fun ξ => upair (app F ξ) (app F ξ))
    (hN.emb.isOrd_iff.2 hζ) (isFn_lam _ hsd) fun ξ hξ => by
      rw [app_lam hξ hsd]
      refine ⟨fun x hx => ?_, (hδ.smallCard hω).singleton _⟩
      have hx' : x = app F ξ := by simpa using hx
      rw [hx']
      rcases hF' ξ hξ with h | h
      · exact hN.trans _ _ (hN.app t.property (hN.trans _ _ ζ.property hξ)) h.1
      · exact hN.trans _ _ (hN.app C.property (hN.trans _ _ ζ.property hξ)) h.2.1
  let H : classSub N := ⟨H, hHN⟩
  have hHF : ∀ ξ, ξ ∈ ζ → SizeLt (app H ξ) δ ∧ app F (hN.emb ξ) ∈ hN.emb (app H ξ) := fun ξ hξ => by
    have hξ' : hN.emb ξ ∈ (ζ : V) := hN.emb.mem_iff.2 hξ
    have h1 := hH' (hN.emb ξ) hξ'
    rw [app_lam hξ' hsd] at h1
    have h2 : hN.emb (app H ξ) = app (H : V) (hN.emb ξ) := hN.emb.map_app _ _
    exact ⟨(hsize _).2 (by rw [← hN.emb_apply, h2]; exact h1.2),
      by rw [h2]; exact h1.1 _ (mem_upair.2 (.inl rfl))⟩
  -- the formula `φ_ξ`
  let Ψ : classSub N → classSub N := fun ξ =>
    (app H ξ ∩ app t ξ) ∪ repl (app H ξ ∩ g ξ) fNeg
  let φ : classSub N → classSub N := fun ξ => fNeg (fConj (Ψ ξ))
  have hΨd : DT fun c : Fin 1 → classSub N => Ψ (c 0) := by prove_def
  have hφd : DT fun c : Fin 1 → classSub N => φ (c 0) := by prove_def
  have hφS : ∀ ξ, ξ ∈ ζ → φ ξ ∈ S := fun ξ hξ => by
    have h1 : SizeLt (app H ξ) θ :=
      let ⟨α, hα, h⟩ := (hHF ξ hξ).1; ⟨α, hθ.isOrd.trans hα hδθ, h⟩
    have h2 : ∀ x, SizeLt (app H ξ ∩ x) θ := fun x => SmallCard.subset (fun x hx => (mem_inter.1 hx).1) h1
    exact hS.neg _ (hS.conj _ (union_subset (fun x hx => htS ξ hξ x (mem_inter.1 hx).2)
      (repl_fNeg_subset hS fun x hx => hgS ξ hξ x (mem_inter.1 hx).2)) (hθ.union (h2 _) (repl_fNeg_sizeLt hθ (h2 _))))
  have hφtr : ∀ ξ, ξ ∈ ζ → Tr (hN.emb (φ ξ)) := fun ξ hξ => by
    have h1 : app (t : V) (hN.emb ξ) = hN.emb (app t ξ) := (hN.emb.map_app _ _).symm
    have h2 : app (C : V) (hN.emb ξ) = hN.emb (g ξ) := by
      rw [← app_lam hξ hgd]; exact (hN.emb.map_app _ _).symm
    have h3 := hF' (hN.emb ξ) (hN.emb.mem_iff.2 hξ)
    rw [h1, h2] at h3
    obtain ⟨x, hx, hx'⟩ := hN.emb.mem_map.1 (hHF ξ hξ).2
    rw [hx', hN.emb.mem_iff, hN.emb.mem_iff] at h3
    rw [hN.emb.map_fNeg, hN.emb.map_fConj, hTr.neg, hTr.conj, hN.emb.forall_mem]
    intro h4
    rcases h3 with ⟨h3, h5⟩ | ⟨-, h3, h5⟩
    · exact h5 (h4 x (mem_union.2 (.inl (mem_inter.2 ⟨hx, h3⟩))))
    · have h6 := h4 (fNeg x) (mem_union.2 (.inr (mem_repl_of_mem (mem_inter.2 ⟨hx, h3⟩)
        (by prove_def))))
      rw [hN.emb.map_fNeg, hTr.neg] at h6
      exact h6 h5
  -- the theory `T*` of the formulas `φ_ξ` and its closure `T'`
  let Ts := repl ζ φ
  have hTsS : Ts ⊆ S := fun x hx => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hφd).1 hx; exact hφS ξ hξ
  have hTstr : ∀ x, x ∈ Ts → Tr (hN.emb x) := fun x hx => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hφd).1 hx; exact hφtr ξ hξ
  let T' := sep S fun x => ins Ts (fNeg x) ∈ J
  have hT' : ∀ x, x ∈ T' ↔ x ∈ S ∧ ins Ts (fNeg x) ∈ J := fun x => mem_sep
  have hT'S : T' ⊆ S := fun x hx => ((hT' x).1 hx).1
  have hT'tr : ∀ x : classSub N, x ∈ T' → Tr (hN.emb x) := fun x hx => by
    by_contra h
    refine hsound ((hT' x).1 hx).2 fun y hy => ?_
    rcases mem_ins.1 hy with h1 | rfl
    · exact hTstr y h1
    · rw [hN.emb.map_fNeg, hTr.neg]; exact h
  have hT'I : T' ∈ thI S J := closure_mem_thI hS hJ hTsS fun h => hsound h hT'tr
  obtain ⟨ξ, hξ⟩ : ∃ ξ, opair ξ T' ∈ t := mem_ran.1 (hran ▸ hT'I)
  have hξζ : ξ ∈ ζ := (opair_mem_prod.1 (ht.1 _ hξ)).1
  have hξT : app t ξ = T' := ((ht.opair_mem_iff hξζ).1 hξ).symm
  have hφT' : φ ξ ∈ T' := (hT' _).2 ⟨hφS ξ hξζ, hJ.ax (φ := φ ξ)
    (ins_subset hTsS (hS.neg _ (hφS ξ hξζ))) (subset_ins _ _ _ (mem_repl_of_mem hξζ hφd))
    (self_mem_ins _ _)⟩
  -- an element `φ₀` of the antichain `e(T')` that is not in the cover
  obtain ⟨hAC, hbig, -⟩ := (hE' T' hT'I).2 (hno T' hT'S hT'tr)
  obtain ⟨φ₀, hφ₀, hφ₀H⟩ : ∃ φ₀, φ₀ ∈ app E T' ∧ φ₀ ∉ app H ξ := by
    by_contra h
    push Not at h
    exact hbig (SmallCard.subset h (hHF ξ hξζ).1)
  have hP₀ := hAC.1 _ hφ₀
  have hS₀ := (mem_thP.1 hP₀).1
  have hU : ins T' φ₀ ⊆ S := ins_subset hT'S hS₀
  refine (mem_thP.1 hP₀).2 (hJ.nconj (Φ := Ψ ξ) hU (subset_ins _ _ _ hφT') fun ψ hψ => ?_)
  rcases mem_union.1 hψ with h1 | h1
  · obtain ⟨-, h1⟩ := mem_inter.1 h1
    rw [hξT] at h1
    exact hJ.ax (φ := ψ) (ins_subset hU (hS.neg _ (hT'S _ h1)))
      (subset_ins _ _ _ (subset_ins _ _ _ h1)) (self_mem_ins _ _)
  · obtain ⟨χ, h2, rfl⟩ := (mem_repl).1 h1
    obtain ⟨hχH, hχ⟩ := mem_inter.1 h2
    have hχS := hgS ξ hξζ _ hχ
    have hU' := ins_subset hU (hS.neg _ (hS.neg _ hχS))
    refine hJ.cut_one (φ := χ) hU' (hJ.ax (φ := fNeg χ) (ins_subset hU' (hS.neg _ hχS))
      (self_mem_ins _ _) (subset_ins _ _ _ (self_mem_ins _ _))) ?_
    have hχ' : χ ∈ app E T' := by have h3 := hχ; simp only [g, hξT] at h3; exact h3
    refine hJ.mono (incon_of_incompat hθ hS hJ hT'S hP₀ (hAC.1 _ hχ') fun hc => hφ₀H ?_)
      (fun x hx => ?_) (ins_subset hU' hχS)
    · rw [hAC.2 φ₀ χ hφ₀ hχ' hc]; exact hχH
    · simp only [mem_ins] at hx ⊢; tauto

/-- **The generic filter of the true sentences.** Let `N` have the uniform `δ`-cover property. There is a theory
`T ∈ N` whose formulas are true, such that the forcing notion `P_T` is `δ`-cc in `N` and the set of the true formulas in
`S` is an `N`-generic filter on it. -/
theorem exists_generic_theory (hθ : SmallCard θ) (hS : IsLang S θ) (hJ : IsIncon S J) (hδθ : δ ∈ θ)
    (hδ : IsReg (δ : V)) (hω : omega ∈ (δ : V)) (hc : HasUniformCover N δ) {Tr : V → Prop} (hTr : IsTruth Tr)
    (hsound : ∀ {T : classSub N}, T ∈ J → ¬ ∀ φ, φ ∈ T → Tr (hN.emb φ)) :
    ∃ T P R : classSub N, T ⊆ S ∧ P = thP S J T ∧ R = thR S J T ∧ GenData N P R (sep (P : V) Tr) ∧ IsCCIn N P R δ ∧
      ∀ φ : classSub N, (φ : V) ∈ sep (P : V) Tr ↔ φ ∈ S ∧ Tr φ := by
  obtain ⟨T, hT, htr, hcc⟩ := exists_theory hN hθ hS hJ hδθ hδ hω hc hTr hsound
  have hTrd := hTr.definable
  have hPo := isPoset_th hS hJ hT fun h => hsound h htr
  let P := thP S J T
  let R := thR S J T
  let G := sep (P : V) Tr
  have hG₀ : ∀ x, x ∈ G ↔ x ∈ (P : V) ∧ Tr x := fun x => mem_sep hTrd
  -- a formula that is true is a condition
  have hcon : ∀ φ, φ ∈ S → Tr φ → φ ∈ P := fun φ hφ h => by
    refine mem_thP.2 ⟨hφ, fun h1 => hsound h1 fun ψ hψ => ?_⟩
    rcases mem_ins.1 hψ with h2 | rfl
    · exact htr ψ h2
    · exact h
  have hG : ∀ φ : classSub N, (φ : V) ∈ G ↔ φ ∈ P ∧ Tr φ := fun φ => by rw [hG₀, SetModel.coe_mem_coe]
  have hG' : ∀ φ : classSub N, (φ : V) ∈ G ↔ φ ∈ S ∧ Tr φ := fun φ => by
    rw [hG]; exact ⟨fun h => ⟨(mem_thP.1 h.1).1, h.2⟩, fun h => ⟨hcon φ h.1 h.2, h.2⟩⟩
  have hPV : IsPoset (P : V) (R : V) := hN.emb.isPoset_iff.2 hPo
  have hle : ∀ φ ψ : classSub N, Le (P : V) (R : V) φ ψ ↔ Le P R φ ψ := fun φ ψ => hN.emb.le_iff
  have hval : ∀ {x}, x ∈ (P : V) → ∃ φ : classSub N, φ ∈ P ∧ x = φ := fun hx => hN.emb.mem_map.1 hx
  have hgen : IsGenericOver N P R G := by
    refine ⟨fun x hx => ((hG₀ x).1 hx).1, fun p q hp hpq => ?_, fun p q hp hq => ?_, fun D hD hDP hdense => ?_⟩
    · obtain ⟨p, hp', rfl⟩ := hval hpq.1
      obtain ⟨q, hq', rfl⟩ := hval hpq.2.1
      have h1 := ((hG p).1 hp).2
      refine (hG q).2 ⟨hq', ?_⟩
      by_contra h2
      refine hsound (le_thR.1 ((hle p q).1 hpq)).2.2 fun ψ hψ => ?_
      rcases mem_ins.1 hψ with h3 | rfl
      · rcases mem_ins.1 h3 with h4 | rfl
        · exact htr ψ h4
        · exact h1
      · rw [hN.emb.map_fNeg, hTr.neg]; exact h2
    · obtain ⟨p, hp', rfl⟩ := hval ((hG₀ p).1 hp).1
      obtain ⟨q, hq', rfl⟩ := hval ((hG₀ q).1 hq).1
      have hpS := (mem_thP.1 hp').1
      have hqS := (mem_thP.1 hq').1
      have hpq : upair p q ⊆ S := fun x hx => by rcases mem_upair.1 hx with rfl | rfl <;> assumption
      have hr : fConj (upair p q) ∈ S := hS.conj_pair hθ hpS hqS
      have hrt : Tr (fConj (upair p q) : classSub N) := by
        have h1 := hN.emb.map_fConj (upair p q)
        rw [hN.emb_apply] at h1
        rw [h1, hTr.conj, hN.emb.forall_mem]
        intro ψ hψ
        rcases mem_upair.1 hψ with rfl | rfl
        · exact ((hG _).1 hp).2
        · exact ((hG _).1 hq).2
      have hrP := hcon _ hr hrt
      have key : ∀ ψ, ψ ∈ S → ψ ∈ upair p q → ins (ins T (fConj (upair p q))) (fNeg ψ) ∈ J := fun ψ hψS hψ => by
        have h4 := ins_subset (ins_subset hT hr) (hS.neg _ hψS)
        exact hJ.conj (Φ := upair p q) h4 (subset_ins _ _ _ (self_mem_ins _ _))
          (hJ.ax (φ := ψ) (union_subset h4 hpq) (mem_union.2 (.inr hψ)) (mem_union.2 (.inl (self_mem_ins _ _))))
      exact ⟨_, (hG _).2 ⟨hrP, hrt⟩,
        (hle _ _).2 (le_thR.2 ⟨hrP, hp', key p hpS (mem_upair.2 (.inl rfl))⟩),
        (hle _ _).2 (le_thR.2 ⟨hrP, hq', key q hqS (mem_upair.2 (.inr rfl))⟩)⟩
    · let D' : classSub N := ⟨D, hD⟩
      have hD' : D' ⊆ P := hN.emb.subset_iff.1 hDP
      obtain ⟨φ, hφ, h1⟩ := exists_tru_of_dense hN hθ hδθ hS hJ hT hTr hsound htr hcc hD' fun φ hφ => by
        obtain ⟨q, hq, hqφ⟩ := hdense φ (hN.emb.mem_iff.2 hφ)
        obtain ⟨q, -, rfl⟩ := hval hqφ.1
        exact ⟨q, hN.emb.mem_iff.1 hq, (hle _ _).1 hqφ⟩
      exact ⟨φ, (hG φ).2 ⟨hD' φ hφ, h1⟩, hN.emb.mem_iff.2 hφ⟩
  exact ⟨T, P, R, hT, rfl, rfl, ⟨hN, P.property, R.property, hPV, hgen⟩, (isCCIn_iff hN.trans P R δ).2 hcc, hG'⟩

omit hN in
/-- Let `f ∈ N` be a function on an ordinal `γ` such that `f(α)` belongs to the generic filter `G` if and only if
`α ∈ A`. Then the set `A ⊆ γ` belongs to `N[G]`. -/
theorem GenData.extCls_of_app_mem {P R G f γ A : V} (hD : GenData N P R G) (hf : N f) (hγ : IsOrd γ) (hA : A ⊆ γ)
    (h : ∀ α, α ∈ γ → (app f α ∈ G ↔ α ∈ A)) : extCls N G A := by
  have hI := hD.isInnerModel
  have := hI.zfc
  have hA' : A = sep γ fun α => app f α ∈ G := ext fun α => by
    have h1 : α ∈ sep γ (fun α => app f α ∈ G) ↔ α ∈ γ ∧ app f α ∈ G := mem_sep
    rw [h1]
    exact ⟨fun hα => ⟨hA α hα, (h α (hA α hα)).2 hα⟩, fun hα => (h α hα.1).1 hα.2⟩
  rw [hA']
  let g : classSub (extCls N G) := ⟨G, hD.extCls_filter⟩
  let f' : classSub (extCls N G) := ⟨f, hD.extCls_of_mem hf⟩
  have h1 : DP fun c : Fin 1 → classSub (extCls N G) => app f' (c 0) ∈ g := by prove_def
  refine hI.sep_mem (hI.ord _ hγ) (P := fun α => app f α ∈ G) (h1.congr fun c => ?_) (by prove_def)
  rw [← hI.emb.mem_iff, hI.emb.map_app]; rfl

end InnerModel

end Woodin2019
