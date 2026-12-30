module

public import Woodin2019.Section3.HODHypothesis

/-!
# Stationary sets in HOD and measurable cardinals of HOD (Section 3)

Let `κ` be an uncountable regular cardinal and `S = {α < κ | cof(α) = ω}`.

* `IsHODSplit κ S`: `S` is the disjoint union of two stationary sets that belong to HOD.
* `clubOnHOD κ S`: the family of the `A ⊆ S` in HOD such that `S \ A` is not stationary, that is, the
  trace of the club filter on `S`, in HOD.
* `text3_club`, `text3_ultrafilter`: the claims of the proof of Lemma 3.2.
* `lemma3_2`: if `S` has no splitting in HOD, then `κ` is a measurable cardinal in HOD.
* `IsHODAtom κ B`: the set `B` is an atom of the Boolean algebra of the subsets in HOD modulo the
  nonstationary ideal.
* `IsHODAtom.isNormalUF`, `IsHODAtom.isMeasurable`: the club filter restricted to an atom gives a
  normal ultrafilter on `κ` in HOD.
* `IsNormalUF.lc_notMem_of_cof`: a normal ultrafilter on `κ > δ` does not contain a set of ordinals of
  cofinality at most `δ`.
* `lc_many_of_no_atom`: many disjoint stationary subsets of a set without atoms.
* `remark3_4`: the Boolean algebra for a cardinal that is `ω`-strongly measurable in HOD.
* `remark3_4_one`: the bound of the notes for the number of atoms fails for `λ = 1`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-- The set `S` is the disjoint union of two stationary subsets of `κ` that belong to HOD. -/
def IsHODSplit (κ S : V) : Prop :=
  ∃ A B, HD ∅ A ∧ HD ∅ B ∧ A ∪ B = S ∧ A ∩ B = ∅ ∧ IsStationary A κ ∧ IsStationary B κ

@[defn] protected theorem DP.isHODSplit {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsHODSplit (f c) (g c) := by unfold IsHODSplit; prove_def

/-- The family of the sets `A ⊆ S` in HOD such that `S \ A` is not a stationary subset of `κ`. -/
noncomputable def clubOnHOD (κ S : V) : V :=
  sep (power S) fun A => HD ∅ A ∧ ¬ IsStationary (S \ A) κ

@[defnu] protected theorem UT.clubOnHOD {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => clubOnHOD (f A c) (g A c) := by
  unfold Woodin2019.clubOnHOD; prove_up

/-- The stationary set `B` in HOD is an **atom** of the Boolean algebra `(P(κ) ∩ HOD)/I`, where `I` is
the nonstationary ideal at `κ`: for every subset `A ∈ HOD` of `B`, one of the sets `A` and `B \ A` is
not stationary. -/
def IsHODAtom (κ B : V) : Prop :=
  HD ∅ B ∧ IsStationary B κ ∧
    ∀ A, HD ∅ A → A ⊆ B → ¬ IsStationary A κ ∨ ¬ IsStationary (B \ A) κ

@[defn] protected theorem DP.isHODAtom {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsHODAtom (f c) (g c) := by unfold IsHODAtom; prove_def

@[defnu] protected theorem UP.isHODAtom {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UP fun A c => IsHODAtom (f A c) (g A c) := by unfold IsHODAtom; prove_up

/-- The first set `A ⊆ B` in HOD, in the canonical well-order of HOD, such that `A` and `B \ A` are
stationary. -/
noncomputable def lcHalf (κ B : V) : V :=
  pick ∅ fun A => HD ∅ A ∧ A ⊆ B ∧ IsStationary A κ ∧ IsStationary (B \ A) κ

@[defn] protected theorem DT.lcHalf {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => lcHalf (f c) (g c) := by unfold Woodin2019.lcHalf; prove_def

@[defnu] protected theorem UT.lcHalf {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => lcHalf (f A c) (g A c) := by unfold Woodin2019.lcHalf; prove_up

/-- The set number `α` of the branch of `x` in the tree of the successive halves of `A`: the set of the
`y ∈ A` that belong to the same half as `x` at all steps `β < α`. -/
noncomputable def lcBranch (κ A x α : V) : V := recV (fun α f => sep A fun y =>
  ∀ β, β ∈ α → (y ∈ lcHalf κ (app f β) ↔ x ∈ lcHalf κ (app f β))) α

@[defn] protected theorem DT.lcBranch {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DT fun c => lcBranch (f c) (g c) (h c) (k c) := by
  unfold Woodin2019.lcBranch; prove_def

@[defnu] protected theorem UT.lcBranch {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) (hk : UT k) :
    UT fun A c => lcBranch (f A c) (g A c) (h A c) (k A c) := by
  unfold Woodin2019.lcBranch; prove_up

theorem lc_mem_branch {κ A x α y : V} : y ∈ lcBranch κ A x α ↔ y ∈ A ∧
    ∀ β, β ∈ α → (y ∈ lcHalf κ (lcBranch κ A x β) ↔ x ∈ lcHalf κ (lcBranch κ A x β)) := by
  rw [lcBranch, recV_eq, mem_sep]
  refine and_congr_right fun _ => forall₂_congr fun β hβ => ?_
  rw [app_lam hβ]
  rfl

/-- Atom number `α` of a sequence of disjoint atoms contained in `S`: the first atom in HOD that is
contained in `S` and disjoint from the atoms with smaller numbers. -/
noncomputable def lcAtoms (κ S α : V) : V := recV (fun α f =>
  pick ∅ fun B => IsHODAtom κ B ∧ B ⊆ S ∧ ∀ β, β ∈ α → B ∩ app f β = ∅) α

@[defn] protected theorem DT.lcAtoms {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => lcAtoms (f c) (g c) (h c) := by unfold Woodin2019.lcAtoms; prove_def

@[defnu] protected theorem UT.lcAtoms {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) : UT fun A c => lcAtoms (f A c) (g A c) (h A c) := by
  unfold Woodin2019.lcAtoms; prove_up

theorem lc_atoms_spec {κ S α : V}
    (h : ∃ B, IsHODAtom κ B ∧ B ⊆ S ∧ ∀ β, β ∈ α → B ∩ lcAtoms κ S β = ∅) :
    IsHODAtom κ (lcAtoms κ S α) ∧ lcAtoms κ S α ⊆ S ∧
      ∀ β, β ∈ α → lcAtoms κ S α ∩ lcAtoms κ S β = ∅ := by
  have h1 : ∀ B β, β ∈ α → B ∩ app (lam α (lcAtoms κ S)) β = B ∩ lcAtoms κ S β := fun B β hβ => by
    rw [app_lam hβ]
  obtain ⟨B, hB, hBS, h2⟩ := h
  have h3 := (pick_spec (P := (∅ : V)) (𝒜 := fun B => IsHODAtom κ B ∧ B ⊆ S ∧
    ∀ β, β ∈ α → B ∩ app (lam α (lcAtoms κ S)) β = ∅)
    ⟨B, hB.1.isOD, hB, hBS, fun β hβ => (h1 B β hβ).trans (h2 β hβ)⟩).1
  have h4 : lcAtoms κ S α = pick ∅ fun B => IsHODAtom κ B ∧ B ⊆ S ∧
      ∀ β, β ∈ α → B ∩ app (lam α (lcAtoms κ S)) β = ∅ := by
    conv_lhs => rw [lcAtoms, recV_eq]
    rfl
  rw [← h4] at h3
  exact ⟨h3.1, h3.2.1, fun β hβ => (h1 _ β hβ).symm.trans (h3.2.2 β hβ)⟩

end Defs

variable [IsZFC V]

/-! ### An atom gives a measure -/

/-- If a stationary set is covered by two sets, then one of them is stationary. -/
theorem lc_isStationary_union {κ A B C : V} (hκ : SmallCard κ) (h : IsStationary A κ)
    (hA : ∀ x, x ∈ A → x ∈ B ∨ x ∈ C) : IsStationary B κ ∨ IsStationary C κ := by
  have h1 : succ (succ (∅ : V)) ∈ κ :=
    hκ.1.1.1.trans (succ_mem_omega (succ_mem_omega empty_mem_omega)) hκ.2.1
  obtain ⟨i, -, h2⟩ := h.lc_split hκ ⟨_, h1, .refl _⟩
    (R := fun i x => (i = ∅ ∧ x ∈ B) ∨ (i = succ ∅ ∧ x ∈ C)) fun x hx => by
      rcases hA x hx with h3 | h3
      · exact ⟨∅, mem_succ.2 (.inl (mem_succ.2 (.inr rfl))), .inl ⟨rfl, h3⟩⟩
      · exact ⟨succ ∅, mem_succ.2 (.inr rfl), .inr ⟨rfl, h3⟩⟩
  have hm : ∀ x, x ∈ sep A (fun x => (i = ∅ ∧ x ∈ B) ∨ (i = succ ∅ ∧ x ∈ C)) ↔
      x ∈ A ∧ ((i = ∅ ∧ x ∈ B) ∨ (i = succ ∅ ∧ x ∈ C)) := fun x => mem_sep
  by_cases h3 : i = ∅
  · refine .inl (h2.mono fun x hx => ?_)
    rcases ((hm x).1 hx).2 with h4 | ⟨h4, -⟩
    · exact h4.2
    · have h5 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
      rw [← h4, h3] at h5
      exact (notMem_empty _ h5).elim
  · refine .inr (h2.mono fun x hx => ?_)
    rcases ((hm x).1 hx).2 with h4 | h4
    · exact (h3 h4.1).elim
    · exact h4.2

omit [IsZFC V] in
theorem HM.lc_mem_iff [IsZF V] {P : V} {A : V} (hA : HD P A) {x : HM P} :
    x ∈ (⟨A, hA⟩ : HM P) ↔ (x : V) ∈ A := coe_mem_coe.symm

omit [IsZFC V] in
theorem HM.lc_coe_interIn [IsZF V] {P : V} (X Z : HM P) :
    ((interIn X Z : HM P) : V) = interIn (X : V) Z := by
  refine (HM.emb P).eq_of fun x => ?_
  rw [mem_interIn]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, X.property.mem h1⟩, mem_interIn.2 ⟨coe_mem_coe.1 h1, fun A hA =>
      coe_mem_coe.1 (h2 A (coe_mem_coe.2 hA))⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := mem_interIn.1 hx
    exact ⟨coe_mem_coe.2 h1, fun A hA => coe_mem_coe.2 (h2 ⟨A, Z.property.mem hA⟩
      (coe_mem_coe.1 hA))⟩

omit [IsZFC V] in
theorem HM.lc_sizeLt [IsZF V] {P : V} {Z κ : HM P} (h : SizeLt Z κ) : SizeLt (Z : V) κ := by
  obtain ⟨α, hα, f, -, hf⟩ := (sizeLtIn_iff (fun _ _ h hy => h.mem hy) Z κ).2 h
  exact ⟨α, hα, f, hf⟩

/-- Let `B` be an atom and let `Y ⊇ B` be a set in HOD. The sets `X ⊆ Y` in HOD such that `B \ X` is
not stationary form an ultrafilter on `Y` in HOD. -/
theorem IsHODAtom.isUF {κ B Y : V} (hs : SmallCard κ) (h : IsHODAtom κ B) (hY : HD ∅ Y)
    (hBY : B ⊆ Y) : ∃ hU : HD ∅ (sep (power Y) fun X => HD ∅ X ∧ ¬ IsStationary (B \ X) κ),
      IsUF (⟨_, hU⟩ : HM (∅ : V)) ⟨Y, hY⟩ := by
  let e := HM.emb (∅ : V)
  have hUm : ∀ X, X ∈ sep (power Y) (fun X => HD ∅ X ∧ ¬ IsStationary (B \ X) κ) ↔
      X ⊆ Y ∧ HD ∅ X ∧ ¬ IsStationary (B \ X) κ := fun X => by rw [mem_sep, mem_power]
  have hU : HD ∅ (sep (power Y) fun X => HD ∅ X ∧ ¬ IsStationary (B \ X) κ) :=
    .of_subset (IsOD.op₃ (F := fun _ κ B Y => sep (power Y) fun X =>
      HD ∅ X ∧ ¬ IsStationary (B \ X) κ) (by prove_up) (.ord hs.1.1.1) h.1.isOD hY.isOD)
      fun X hX => ((hUm X).1 hX).2.1
  have hm : ∀ X : HM (∅ : V), X ∈ (⟨_, hU⟩ : HM (∅ : V)) ↔
      (X : V) ⊆ Y ∧ ¬ IsStationary (B \ (X : V)) κ := fun X =>
    (HM.lc_mem_iff hU).trans ((hUm X).trans (and_congr_right fun _ => and_iff_right X.property))
  have hsub : ∀ X Z : HM (∅ : V), X ⊆ Z ↔ (X : V) ⊆ (Z : V) := fun X Z => e.subset_iff.symm
  refine ⟨hU, fun X hX => (hsub X _).2 ((hm X).1 hX).1, fun h0 => ?_, fun X Z hX hZ => ?_,
    fun X Z hX hXZ hZ => ?_, fun X hX => ?_⟩
  · refine ((hm _).1 h0).2 (h.2.1.mono fun x hx => mem_sdiff.2 ⟨hx, fun h1 => ?_⟩)
    exact notMem_empty x ((e.map_empty : ((∅ : HM (∅ : V)) : V) = ∅) ▸ h1)
  · have h1 : ((X ∩ Z : HM (∅ : V)) : V) = (X : V) ∩ Z := e.map_inter X Z
    refine (hm _).2 ⟨fun x hx => ((hm X).1 hX).1 x (mem_inter.1 (h1 ▸ hx)).1, fun h2 => ?_⟩
    rcases lc_isStationary_union hs h2 (B := B \ (X : V)) (C := B \ (Z : V)) (fun x hx => by
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hx
      rw [h1, mem_inter] at h4
      by_cases h5 : x ∈ (X : V)
      · exact .inr (mem_sdiff.2 ⟨h3, fun h6 => h4 ⟨h5, h6⟩⟩)
      · exact .inl (mem_sdiff.2 ⟨h3, h5⟩)) with h3 | h3
    · exact ((hm X).1 hX).2 h3
    · exact ((hm Z).1 hZ).2 h3
  · refine (hm Z).2 ⟨(hsub _ _).1 hZ, fun h1 => ((hm X).1 hX).2 (h1.mono fun x hx => ?_)⟩
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hx
    exact mem_sdiff.2 ⟨h3, fun h5 => h4 ((hsub _ _).1 hXZ x h5)⟩
  · have h1 : (((⟨Y, hY⟩ : HM (∅ : V)) \ X : HM (∅ : V)) : V) = Y \ (X : V) := e.map_sdiff _ X
    rcases h.2.2 (B ∩ (X : V)) (HD.of_subset (IsOD.op₂ (F := fun _ x y => x ∩ y) (by prove_up)
      h.1.isOD X.property.isOD) fun u hu =>
      h.1.mem (mem_inter.1 hu).1) (fun x hx => (mem_inter.1 hx).1) with h2 | h2
    · refine .inr ((hm _).2 ⟨fun x hx => (mem_sdiff.1 (h1 ▸ hx)).1, fun h3 => h2 (h3.mono
        fun x hx => ?_)⟩)
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hx
      rw [h1, mem_sdiff] at h4
      exact mem_inter.2 ⟨h3, by_contra fun h5 => h4 ⟨hBY x h3, h5⟩⟩
    · refine .inl ((hm X).2 ⟨(hsub _ _).1 hX, fun h3 => h2 (h3.mono fun x hx => ?_)⟩)
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hx
      exact mem_sdiff.2 ⟨h3, fun h5 => h4 (mem_inter.1 h5).2⟩

omit [IsZFC V] in
theorem HM.lc_coe_sep [IsZF V] {R : V} (X : HM R) {P : HM R → Prop} {Q : V → Prop}
    (h : ∀ x : HM R, P x ↔ Q x) (hP : DP fun c : Fin 1 → HM R => P (c 0))
    (hQ : DP fun c : Fin 1 → V => Q (c 0)) : ((sep X P : HM R) : V) = sep (X : V) Q := by
  refine (HM.emb R).eq_of fun x => ?_
  rw [mem_sep hQ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, X.property.mem h1⟩, (mem_sep hP).2 ⟨coe_mem_coe.1 h1, (h _).2 h2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_sep hP).1 hx
    exact ⟨coe_mem_coe.2 h1, (h x).1 h2⟩

/-- **Fodor's theorem for an atom.** Let `B ⊆ κ` be an atom, and let `f ∈ HOD` be regressive on `B` up
to a nonstationary set. Then `f` is constant on `B` up to a nonstationary set: by Fodor's theorem `f`
is constant on a stationary set `A ⊆ B`, and `A ∈ HOD`, so `B \ A` is not stationary. -/
theorem IsHODAtom.lc_fodor {κ B f : V} (hs : SmallCard κ) (hω : omega ∈ κ) (hBκ : B ⊆ κ)
    (h : IsHODAtom κ B) (hf : HD ∅ f)
    (hr : ¬ IsStationary (B \ sep κ fun α => app f α ∈ α) κ) :
    ∃ β, β ∈ κ ∧ ¬ IsStationary (B \ sep κ fun α => app f α = β) κ := by
  have hO := hs.1.1.1
  have hDm : ∀ α, α ∈ sep B (fun α => app f α ∈ α) ↔ α ∈ B ∧ app f α ∈ α :=
    fun α => mem_sep (by prove_def)
  have hD : IsStationary (sep B fun α => app f α ∈ α) κ := by
    refine (lc_isStationary_union hs h.2.1 fun x hx => ?_).resolve_right hr
    by_cases h1 : app f x ∈ x
    · exact .inl ((hDm x).2 ⟨hx, h1⟩)
    · exact .inr (mem_sdiff.2 ⟨hx, fun h2 => h1 ((mem_sep (by prove_def)).1 h2).2⟩)
  obtain ⟨β, hβ, h1⟩ := hD.fodor hs hω (h := fun α => app f α) fun α hα => .inl ((hDm α).1 hα).2
  have hAm : ∀ α, α ∈ sep (sep B fun α => app f α ∈ α) (fun α => app f α = β) →
      α ∈ B ∧ app f α = β := fun α hα => by
    obtain ⟨h2, h3⟩ := (mem_sep (by prove_def)).1 hα
    exact ⟨((hDm α).1 h2).1, h3⟩
  have hA := HD.lc_of_ord hO (fun α hα => hBκ α (hAm α hα).1) (IsOD.op₃
    (F := fun _ x y z => sep (sep x fun α => app y α ∈ α) fun α => app y α = z) (by prove_up)
      h.1.isOD hf.isOD (.ord (hO.mem hβ)))
  refine ⟨β, hβ, fun h3 => (h.2.2 _ hA fun α hα => (hAm α hα).1).elim (fun h4 => h4 h1)
    fun h4 => h4 (h3.mono fun α hα => ?_)⟩
  obtain ⟨h5, h6⟩ := mem_sdiff.1 hα
  exact mem_sdiff.2 ⟨h5, fun h7 => h6 ((mem_sep (by prove_def)).2 ⟨hBκ α h5, (hAm α h7).2⟩)⟩

/-- **The club filter restricted to an atom.** Let `F` be the club filter at the uncountable regular
cardinal `κ`, and let `B ⊆ κ` be an atom. The trace on HOD of the filter that `F` and `B` generate is
the family of the `X ⊆ κ` in HOD such that `B \ X` is not stationary. It belongs to HOD, and in HOD it
is a normal ultrafilter on `κ`, which is uniform and `κ`-complete and contains `B`.

It is normal by Fodor's theorem in the universe (`IsHODAtom.lc_fodor`). -/
theorem IsHODAtom.isNormalUF {κ B : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hBκ : B ⊆ κ)
    (h : IsHODAtom κ B) : ∃ hU : HD ∅ (sep (power κ) fun X => HD ∅ X ∧ ¬ IsStationary (B \ X) κ),
      IsNormalUF (⟨_, hU⟩ : HM (∅ : V)) ⟨κ, .ord hκ.1.1⟩ ∧
        IsCompl (⟨_, hU⟩ : HM (∅ : V)) ⟨κ, .ord hκ.1.1⟩ ⟨κ, .ord hκ.1.1⟩ ∧
          (⟨B, h.1⟩ : HM (∅ : V)) ∈ (⟨_, hU⟩ : HM (∅ : V)) := by
  have hs := hκ.smallCard hω
  have hO := hκ.1.1
  let e := HM.emb (∅ : V)
  let κ' : HM (∅ : V) := ⟨κ, .ord hO⟩
  obtain ⟨hU, hUF⟩ := h.isUF hs κ'.property hBκ
  have hm : ∀ X : HM (∅ : V), X ∈ (⟨_, hU⟩ : HM (∅ : V)) ↔
      X ⊆ κ' ∧ ¬ IsStationary (B \ (X : V)) κ := fun X => by
    rw [HM.lc_mem_iff hU, mem_sep, mem_power]
    exact and_congr (e.subset_iff (x := X) (y := κ')) (and_iff_right X.property)
  -- a set in HOD given by a property of ordinals below `κ`
  have hsep : ∀ {P : HM (∅ : V) → Prop}, (DP fun c : Fin 1 → HM (∅ : V) => P (c 0)) →
      (∀ A, A ⊆ B → IsStationary A κ → ∃ x : HM (∅ : V), (x : V) ∈ A ∧ P x) → sep κ' P ∈
        (⟨_, hU⟩ : HM (∅ : V)) := fun {P} hP h1 => by
    refine (hm _).2 ⟨fun x hx => ((mem_sep hP).1 hx).1, fun h2 => ?_⟩
    obtain ⟨x, hx, hPx⟩ := h1 _ (fun x hx => (mem_sdiff.1 hx).1) h2
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hx
    exact h4 (coe_mem_coe.2 ((mem_sep hP).2 ⟨coe_mem_coe.1 (hBκ _ h3), hPx⟩))
  refine ⟨hU, ⟨hUF, fun a ha => ?_, fun f hf hfU => ?_⟩, fun Z hZ hZs => ?_, (hm _).2
    ⟨e.subset_iff.1 hBκ, fun h1 => ?_⟩⟩
  · refine hsep (by prove_def) fun A _ hA => ?_
    obtain ⟨x, hx, hxκ, hax⟩ := hA.exists_mem hs (coe_mem_coe.2 ha)
    exact ⟨⟨x, .ord (hO.mem hxκ)⟩, hx, coe_mem_coe.1 hax⟩
  · have happ : ∀ α : HM (∅ : V), ((app f α : HM (∅ : V)) : V) = app (f : V) α := e.map_app f
    have h1 := HM.lc_coe_sep κ' (P := fun α => app f α ∈ α) (Q := fun α => app (f : V) α ∈ α)
      (fun α => by rw [← happ]; exact coe_mem_coe.symm) (by prove_def) (by prove_def)
    have h2 := ((hm _).1 hfU).2
    rw [h1] at h2
    obtain ⟨β, hβ, h3⟩ := h.lc_fodor hs hω hBκ f.property h2
    let β' : HM (∅ : V) := ⟨β, .ord (hO.mem hβ)⟩
    have h4 := HM.lc_coe_sep κ' (P := fun α => app f α = β') (Q := fun α => app (f : V) α = β)
      (fun α => by rw [← happ]; exact Subtype.ext_iff) (by prove_def) (by prove_def)
    refine ⟨β', coe_mem_coe.1 hβ, (hm _).2 ⟨fun α hα => ((mem_sep (by prove_def)).1 hα).1, ?_⟩⟩
    rw [h4]
    exact h3
  · have hZ' : ((interIn κ' Z : HM (∅ : V)) : V) = interIn κ Z := HM.lc_coe_interIn κ' Z
    refine (hm _).2 ⟨fun x hx => (mem_interIn.1 hx).1, fun h1 => ?_⟩
    obtain ⟨A, hA, h3⟩ := h1.lc_split hs (HM.lc_sizeLt hZs) (R := fun A x => x ∉ A) fun x hx => by
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hx
      by_contra h6
      push Not at h6
      exact h5 (hZ' ▸ mem_interIn.2 ⟨hBκ x h4, h6⟩)
    have h4 := (hm ⟨A, Z.property.mem hA⟩).1 (hZ _ (coe_mem_coe.1 hA))
    refine h4.2 (h3.mono fun x hx => ?_)
    obtain ⟨h5, h6⟩ := (mem_sep (P := fun x => x ∉ A)).1 hx
    exact mem_sdiff.2 ⟨(mem_sdiff.1 h5).1, h6⟩
  · obtain ⟨x, hx, -⟩ := h1.exists_mem hs hω
    exact (mem_sdiff.1 hx).2 (mem_sdiff.1 hx).1

/-- Let `B ⊆ κ` be an atom. Then `κ` is a measurable cardinal in HOD, by the ultrafilter of
`IsHODAtom.isNormalUF`. -/
theorem IsHODAtom.isMeasurable {κ B : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hBκ : B ⊆ κ)
    (h : IsHODAtom κ B) : IsMeasurable (⟨κ, .ord hκ.1.1⟩ : HM (∅ : V)) := by
  obtain ⟨hU, h1, h2, -⟩ := h.isNormalUF hκ hω hBκ
  generalize (⟨_, hU⟩ : HM (∅ : V)) = U at h1 h2
  let e := HM.emb (∅ : V)
  refine ⟨(isRegIn_iff (fun _ _ h hy => h.mem hy) _).1 ⟨hκ.1, fun α hα f _ hf => hκ.2 α hα f hf⟩,
    e.mem_iff.1 (by rw [e.map_omega]; exact hω), U, h1.1, fun a ha haU => ?_, h2⟩
  have h3 := h1.1.inter _ _ haU (h1.2.1 a ha)
  have h4 : upair a a ∩ sep (⟨κ, .ord hκ.1.1⟩ : HM (∅ : V)) (fun β => a ∈ β) = ∅ :=
    eq_empty_iff.2 fun x hx => by
      obtain ⟨h4, h5⟩ := mem_inter.1 hx
      rw [mem_upair, or_self] at h4
      have h6 := ((mem_sep (P := fun β => a ∈ β)).1 h5).2
      rw [h4] at h6
      exact mem_irrefl a h6
  exact h1.1.empty_notMem (h4 ▸ h3)

/-- Let `U` be a `κ`-complete normal ultrafilter on the uncountable regular cardinal `κ`, and let `δ < κ`.
Then `U` does not contain a set `S` of ordinals of cofinality at most `δ`.

For `α ∈ S` let `g_α : δ → α` have a cofinal range. For each `ξ < δ` the function `α ↦ g_α(ξ)` is
regressive, so it is constant on a set in `U`. Since `U` is `κ`-complete, there are `α < α'` in `S`
with `g_α = g_α'`, which is impossible, because the range of `g_α'` is not bounded by `α`. -/
theorem IsNormalUF.lc_notMem_of_cof {U κ δ S : V} (hκ : IsReg κ) (hω : omega ∈ κ)
    (hU : IsNormalUF U κ) (hc : IsCompl U κ κ) (hδ : δ ∈ κ)
    (hS : ∀ α, α ∈ S → ∃ a, a ⊆ α ∧ (∀ β, β ∈ α → ∃ x, x ∈ a ∧ β ∈ x) ∧ a ≼ᶜ δ) : S ∉ U := by
  intro hSU
  have hO := hκ.1.1
  have h0 := hO.lc_empty_mem hω
  have hUF := hU.1
  have hSκ := hUF.subset S hSU
  have hTU := hUF.inter _ _ hSU (hU.2.1 ∅ h0)
  generalize hT : S ∩ sep κ (fun β => ∅ ∈ β) = T at hTU
  have hTm : ∀ α, α ∈ T → α ∈ S ∧ α ∈ κ ∧ ∅ ∈ α := fun α hα => by
    obtain ⟨h1, h2⟩ := mem_inter.1 (hT ▸ hα)
    exact ⟨h1, (mem_sep (P := fun β => ∅ ∈ β)).1 h2⟩
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun α g => IsFunc g δ α ∧
      ∀ β, β ∈ α → ∃ ξ, ξ ∈ δ ∧ β ∈ app g ξ) T fun α hα => by
    obtain ⟨h1, h2, h3⟩ := hTm α hα
    obtain ⟨a, haα, h4, h5⟩ := hS α h1
    obtain ⟨x, hx, -⟩ := h4 ∅ h3
    obtain ⟨g, hg, hga⟩ := exists_surj h5 ⟨x, hx⟩
    refine ⟨g, hg.isFn.isFunc fun ξ hξ => haα _ (hg.app_mem hξ), fun β hβ => ?_⟩
    obtain ⟨y, hy, hβy⟩ := h4 β hβ
    obtain ⟨ξ, hξ, rfl⟩ := hga y hy
    exact ⟨ξ, hξ, hβy⟩
  -- the functions `α ↦ g_α(ξ)` are constant on sets in `U`
  have h1 : ∀ ξ, ξ ∈ δ → ∃ β, β ∈ κ ∧ (sep κ fun α => α ∈ T ∧ app (app g α) ξ = β) ∈ U :=
      fun ξ hξ => by
    let f := lam κ fun α => sep (app (app g α) ξ) fun _ => α ∈ T
    have hf : ∀ α, α ∈ T → app f α = app (app g α) ξ := fun α hα => by
      rw [app_lam (hTm α hα).2.1]
      exact SetModel.ext fun z => (mem_sep (by prove_def)).trans (and_iff_left hα)
    have hf0 : ∀ α, α ∈ κ → α ∉ T → app f α = ∅ := fun α hα hαT => by
      rw [app_lam hα]
      exact eq_empty_iff.2 fun z hz => hαT ((mem_sep (by prove_def)).1 hz).2
    have hfκ : IsFunc f κ κ := (isFn_lam _).isFunc fun α hα => by
      by_cases hαT : α ∈ T
      · rw [hf α hαT]
        exact hO.trans ((hg α hαT).1.app_mem hξ) hα
      · rw [hf0 α hα hαT]
        exact h0
    obtain ⟨β, hβ, h2⟩ := hU.2.2 f hfκ (hUF.mono _ _ hTU (fun α hα => (mem_sep (by prove_def)).2
      ⟨(hTm α hα).2.1, by rw [hf α hα]; exact (hg α hα).1.app_mem hξ⟩)
        fun α hα => ((mem_sep (by prove_def)).1 hα).1)
    refine ⟨β, hβ, hUF.mono _ _ (hUF.inter _ _ hTU h2) (fun α hα => ?_)
      fun α hα => ((mem_sep (by prove_def)).1 hα).1⟩
    obtain ⟨h3, h4⟩ := mem_inter.1 hα
    obtain ⟨h5, h6⟩ := (mem_sep (by prove_def)).1 h4
    exact (mem_sep (by prove_def)).2 ⟨h5, h3, (hf α h3).symm.trans h6⟩
  obtain ⟨b, -, hb⟩ := exists_fn (R := fun ξ β => β ∈ κ ∧
    (sep κ fun α => α ∈ T ∧ app (app g α) ξ = β) ∈ U) δ h1
  let Z := repl δ fun ξ => sep κ fun α => α ∈ T ∧ app (app g α) ξ = app b ξ
  have hZ : interIn κ Z ∈ U := hc Z (fun A hA => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hA
    exact (hb ξ hξ).2) ⟨δ, hδ, repl_leC δ⟩
  have hZT := hUF.inter _ _ hTU hZ
  have hne : ∀ A, A ∈ U → ∃ x, x ∈ A := fun A hA => by
    by_contra h2
    push Not at h2
    exact hUF.empty_notMem (eq_empty_iff.2 h2 ▸ hA)
  have hZm : ∀ α, α ∈ T ∩ interIn κ Z → α ∈ T ∧ ∀ ξ, ξ ∈ δ → app (app g α) ξ = app b ξ :=
      fun α hα => by
    obtain ⟨h2, h3⟩ := mem_inter.1 hα
    exact ⟨h2, fun ξ hξ => ((mem_sep (by prove_def)).1 ((mem_interIn.1 h3).2 _
      ((mem_repl).2 ⟨ξ, hξ, rfl⟩))).2.2⟩
  obtain ⟨α, hα⟩ := hne _ hZT
  obtain ⟨h2, h3⟩ := hZm α hα
  obtain ⟨α', hα'⟩ := hne _ (hUF.inter _ _ hZT (hU.2.1 α (hTm α h2).2.1))
  obtain ⟨h4, h5⟩ := mem_inter.1 hα'
  obtain ⟨h6, h7⟩ := hZm α' h4
  obtain ⟨ξ, hξ, h8⟩ := (hg α' h6).2 α ((mem_sep (P := fun β => α ∈ β)).1 h5).2
  rw [h7 ξ hξ, ← h3 ξ hξ] at h8
  exact mem_irrefl _ ((hO.mem (hTm α h2).2.1).trans h8 ((hg α h2).1.app_mem hξ))

/-- If the stationary set `S` in HOD is not the disjoint union of two stationary sets in HOD, then it
is an atom. -/
theorem lc_isHODAtom_of_not_split {κ S : V} (hS : HD ∅ S) (hSs : IsStationary S κ)
    (h : ¬ IsHODSplit κ S) : IsHODAtom κ S := by
  refine ⟨hS, hSs, fun A hA hAS => ?_⟩
  by_contra h1
  push Not at h1
  refine h ⟨A, S \ A, hA, .of_subset (IsOD.op₂ (F := fun _ x y => x \ y) (by prove_up)
    hS.isOD hA.isOD) fun x hx => hS.mem (mem_sdiff.1 hx).1, SetModel.ext fun x => ?_,
    eq_empty_iff.2 fun x hx => ?_, h1.1, h1.2⟩
  · rw [mem_union, mem_sdiff]
    refine ⟨fun h2 => h2.elim (hAS x) And.left, fun h2 => ?_⟩
    by_cases h3 : x ∈ A
    · exact .inl h3
    · exact .inr ⟨h2, h3⟩
  · obtain ⟨h2, h3⟩ := mem_inter.1 hx
    exact (mem_sdiff.1 h3).2 h2

/-- **The club filter in HOD** (`txt:3-club`). Let `F` be the club filter at the uncountable regular
cardinal `κ`. Then `F ∩ HOD ∈ HOD`, the set `S = {α < κ | cof(α) = ω}` belongs to HOD, and in HOD the
family `F ∩ HOD` is `κ`-complete. -/
theorem text3_club {κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) :
    HD ∅ (cofOmega κ) ∧ ∃ h : HD ∅ (sep (clubFilter κ) (HD ∅)),
      IsCompl (⟨_, h⟩ : HM (∅ : V)) ⟨κ, .ord hκ.1.1⟩ ⟨κ, .ord hκ.1.1⟩ := by
  have hU : HD ∅ (sep (clubFilter κ) (HD ∅)) := .of_subset (IsOD.op₁
    (F := fun _ x => sep (clubFilter x) (HD ∅)) (by
      unfold Woodin2019.clubFilter Woodin2019.interIn; prove_up) (.ord hκ.1.1)) fun A hA =>
        ((mem_sep (by prove_def)).1 hA).2
  refine ⟨HD.lc_cofOmega hκ.1.1, hU, fun Z hZ hZs => (HM.lc_mem_iff hU).2 ?_⟩
  refine (mem_sep (by prove_def)).2 ⟨?_, Subtype.property _⟩
  rw [HM.lc_coe_interIn]
  exact (text1_5_club hκ hω).1 _ (fun A hA => ((mem_sep (by prove_def)).1 ((HM.lc_mem_iff hU).1
    (hZ ⟨A, Z.property.mem hA⟩ (coe_mem_coe.1 hA)))).1) (HM.lc_sizeLt hZs)

/-- **The trace of the club filter** (`txt:3-ultrafilter`). Let `κ` be an uncountable regular cardinal
and `S = {α < κ | cof(α) = ω}`. The trace on `S` of the club filter is an ultrafilter on `S` in HOD if
and only if there is no partition of `S` into two stationary sets each of which is in HOD. The trace is
the family of the sets `A ⊆ S` in HOD that contain `C ∩ S` for some closed cofinal set `C ⊆ κ`.

The notes write `F ∩ P(S) ∩ HOD` for the trace, where `F` is the club filter. This family is empty for
`κ > ω₁`: no subset of `S` contains a closed cofinal subset of `κ`. -/
theorem text3_ultrafilter {κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) :
    (∀ A, A ∈ clubOnHOD κ (cofOmega κ) ↔ HD ∅ A ∧ A ⊆ cofOmega κ ∧
      ∃ C, C ∈ clubFilter κ ∧ C ∩ cofOmega κ ⊆ A) ∧
    ∃ (h : HD ∅ (clubOnHOD κ (cofOmega κ))) (hS : HD ∅ (cofOmega κ)),
      (IsUF (⟨_, h⟩ : HM (∅ : V)) ⟨_, hS⟩ ↔ ¬ IsHODSplit κ (cofOmega κ)) := by
  have hs := hκ.smallCard hω
  have hS := HD.lc_cofOmega hκ.1.1
  have hm : ∀ A, A ∈ clubOnHOD κ (cofOmega κ) ↔ A ⊆ cofOmega κ ∧ HD ∅ A ∧
      ¬ IsStationary (cofOmega κ \ A) κ := fun A => by rw [clubOnHOD, mem_sep, mem_power]
  refine ⟨fun A => ?_, ?_⟩
  · rw [hm, and_left_comm]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [IsStationary, not_forall, not_exists, not_and]
    constructor
    · rintro ⟨C, hC, h1⟩
      refine ⟨C, (mem_clubFilter_iff hs).2 ⟨hC.1, C, hC, fun x hx => hx⟩, fun x hx => ?_⟩
      obtain ⟨h2, h3⟩ := mem_inter.1 hx
      by_contra h4
      exact h1 x (mem_sdiff.2 ⟨h3, h4⟩) h2
    · rintro ⟨C, hC, h1⟩
      obtain ⟨-, D, hD, h2⟩ := (mem_clubFilter_iff hs).1 hC
      refine ⟨D, hD, fun x hx hxD => ?_⟩
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hx
      exact h4 (h1 x (mem_inter.2 ⟨h2 x hxD, h3⟩))
  · have hU : HD ∅ (clubOnHOD κ (cofOmega κ)) := .of_subset (IsOD.op₂
      (F := fun _ κ S => clubOnHOD κ S) (by prove_up) (.ord hκ.1.1) hS.isOD) fun A hA =>
        ((hm A).1 hA).2.1
    refine ⟨hU, hS, fun h => ?_, fun h => ?_⟩
    · rintro ⟨A, B, hA, hB, hAB, h0, h1, h2⟩
      have hAS : A ⊆ cofOmega κ := fun x hx => hAB ▸ mem_union.2 (.inl hx)
      rcases h.ultra ⟨A, hA⟩ ((HM.emb (∅ : V)).subset_iff.1 hAS) with h3 | h3
      · refine ((hm A).1 ((HM.lc_mem_iff hU).1 h3)).2.2 (h2.mono fun x hx => mem_sdiff.2
          ⟨hAB ▸ mem_union.2 (.inr hx), fun h4 => eq_empty_iff.1 h0 x (mem_inter.2 ⟨h4, hx⟩)⟩)
      · have h4 : (((⟨_, hS⟩ : HM (∅ : V)) \ ⟨A, hA⟩ : HM (∅ : V)) : V) = cofOmega κ \ A :=
          (HM.emb (∅ : V)).map_sdiff _ _
        have h5 := (HM.lc_mem_iff hU).1 h3
        rw [h4] at h5
        exact ((hm _).1 h5).2.2 (h1.mono fun x hx => mem_sdiff.2 ⟨hAS x hx, fun h6 =>
          (mem_sdiff.1 h6).2 hx⟩)
    · exact ((lc_isHODAtom_of_not_split hS (isStationary_cofOmega hs) h).isUF hs hS
        fun x hx => hx).choose_spec

/-- **Lemma 3.2** (`lem:3.2`). Let `κ` be an uncountable regular cardinal and
`S = {η < κ | cof(η) = ω}`. Suppose that there is no splitting of `S` into two stationary sets each of
which is in HOD. Then `κ` is a measurable cardinal in HOD. -/
theorem lemma3_2 {κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (h : ¬ IsHODSplit κ (cofOmega κ)) :
    IsMeasurable (⟨κ, .ord hκ.1.1⟩ : HM (∅ : V)) := by
  exact IsHODAtom.isMeasurable hκ hω (fun _ h => (mem_cofOmega.1 h).1) (lc_isHODAtom_of_not_split
    (HD.lc_cofOmega hκ.1.1) (isStationary_cofOmega (hκ.smallCard hω)) h)

/-! ### Splitting below a set without atoms -/

/-- Let `A ⊆ κ` be a stationary set in HOD that contains no atom, and suppose that `P(λ) ∩ HOD` has size
less than `κ`. Then there is an ordinal definable family of `λ` many disjoint stationary subsets of `A`.

Split `A` successively into halves, `λ` many times, with intersections at limits. A branch of this tree
is given by a subset of `λ` in HOD, and so stationarily many elements of `A` have the same branch
`⟨A_α | α ≤ λ⟩`. All `A_α` are stationary, and the sets `A_α \ A_{α+1}` are the family. -/
theorem lc_many_of_no_atom {κ A lam : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hA : HD ∅ A)
    (hAκ : A ⊆ κ) (hAs : IsStationary A κ) (hl : lam ∈ κ)
    (hP : SizeLtIn (HD ∅) (sep (power lam) (HD ∅)) κ) (hno : ¬ ∃ B, B ⊆ A ∧ IsHODAtom κ B) :
    ∃ T, IsOD ∅ T ∧ (∀ α, α ∈ lam → app T α ⊆ A) ∧ (∀ α, α ∈ lam → IsStationary (app T α) κ) ∧
      ∀ α β, α ∈ lam → β ∈ lam → α ≠ β → app T α ∩ app T β = ∅ := by
  have hs := hκ.smallCard hω
  have hO := hκ.1.1
  have hlO := hO.mem hl
  let F := fun x α => lcBranch κ A x α
  have hFm : ∀ {x α y}, y ∈ F x α ↔ y ∈ A ∧ ∀ β, β ∈ α → (y ∈ lcHalf κ (F x β) ↔
      x ∈ lcHalf κ (F x β)) :=
    lc_mem_branch
  have hFA : ∀ x α, F x α ⊆ A := fun x α y hy => (hFm.1 hy).1
  have hFD : ∀ x α, x ∈ A → α ∈ lam → HD ∅ (F x α) := fun x α hx hα =>
    HD.lc_of_ord hO (fun y hy => hAκ y (hFA x α y hy)) (IsOD.of_UT
      (f := fun _ (c : Fin 4 → _) => lcBranch (c 0) (c 1) (c 2) (c 3)) (by prove_up)
      (c := ![κ, A, x, α]) fun i => by
        fin_cases i
        exacts [.ord hO, hA.isOD, .ord (hO.mem (hAκ x hx)), .ord (hlO.mem hα)])
  -- stationarily many elements have the same branch
  have hbm : ∀ x β, β ∈ sep lam (fun β => x ∈ lcHalf κ (F x β)) ↔ β ∈ lam ∧ x ∈ lcHalf κ (F x β) :=
    fun x β => mem_sep
  obtain ⟨b, -, hD⟩ := hAs.lc_split hs (let ⟨α, hα, f, _, hf⟩ := hP; ⟨α, hα, f, hf⟩)
    (R := fun b x => b = sep lam fun β => x ∈ lcHalf κ (F x β)) fun x hx => ⟨_, (mem_sep).2
      ⟨mem_power.2 fun β hβ => ((hbm x β).1 hβ).1, HD.lc_of_ord hlO (fun β hβ => ((hbm x β).1 hβ).1)
        (IsOD.of_UT (f := fun _ (c : Fin 4 → _) => sep (c 3) fun β => c 2 ∈
          lcHalf (c 0) (lcBranch (c 0) (c 1) (c 2) β)) (by prove_up)
              (c := ![κ, A, x, lam]) fun i => by
            fin_cases i
            exacts [.ord hO, hA.isOD, .ord (hO.mem (hAκ x hx)), .ord hlO])⟩, rfl⟩
  set D := sep A fun x => b = sep lam fun β => x ∈ lcHalf κ (F x β)
  have hDm : ∀ {x}, x ∈ D → x ∈ A ∧ ∀ β, β ∈ lam → (β ∈ b ↔ x ∈ lcHalf κ (F x β)) := fun {x} hx => by
    obtain ⟨h1, h2⟩ := (mem_sep (by prove_def)).1 hx
    exact ⟨h1, fun β hβ => by rw [h2, hbm]; exact and_iff_right hβ⟩
  obtain ⟨x₀, hx₀, -⟩ := hD.exists_mem hs hω
  have hsub : ∀ {α}, α ∈ lam → α ⊆ lam := fun hα => hlO.1 _ hα
  have h1 : ∀ y, y ∈ D → ∀ α, α ⊆ lam → F y α = F x₀ α := fun y hy α => by
    refine mem_induction (P := fun α => α ⊆ lam → F y α = F x₀ α) (by prove_def) (fun α ih hα => ?_) α
    refine SetModel.ext fun z => ?_
    rw [hFm, hFm]
    refine and_congr_right fun _ => forall₂_congr fun β hβ => ?_
    have h2 := ih β hβ (hsub (hα β hβ))
    rw [← (hDm hy).2 β (hα β hβ), ← (hDm hx₀).2 β (hα β hβ), h2]
  have h2 : ∀ α, α ∈ lam → IsStationary (F x₀ α) κ := fun α hα => hD.mono fun y hy => by
    refine hFm.2 ⟨(hDm hy).1, fun β hβ => ?_⟩
    have hβ' := hsub hα β hβ
    rw [← (hDm hx₀).2 β hβ', (hDm hy).2 β hβ', h1 y hy β (hsub hβ')]
  have h3 : ∀ α, α ∈ lam → lcHalf κ (F x₀ α) ⊆ F x₀ α ∧ IsStationary (lcHalf κ (F x₀ α)) κ ∧
      IsStationary (F x₀ α \ lcHalf κ (F x₀ α)) κ := fun α hα => by
    have h4 : ∃ B, HD ∅ B ∧ B ⊆ F x₀ α ∧ IsStationary B κ ∧ IsStationary (F x₀ α \ B) κ := by
      by_contra h5
      refine hno ⟨_, hFA x₀ α, hFD x₀ α (hDm hx₀).1 hα, h2 α hα, fun B hB hBF => ?_⟩
      by_contra h6
      push Not at h6
      exact h5 ⟨B, hB, hBF, h6⟩
    obtain ⟨B, hB, h5⟩ := h4
    exact (pick_spec (P := ∅) (𝒜 := fun B => HD ∅ B ∧ B ⊆ F x₀ α ∧ IsStationary B κ ∧
      IsStationary (F x₀ α \ B) κ) ⟨B, hB.isOD, hB, h5⟩).1.2
  have hTm : ∀ α, α ∈ lam → ∀ z, z ∈ app (SetModel.lam lam fun α => sep (F x₀ α) fun z =>
      ¬ (z ∈ lcHalf κ (F x₀ α) ↔ x₀ ∈ lcHalf κ (F x₀ α))) α ↔ z ∈ F x₀ α ∧
        ¬ (z ∈ lcHalf κ (F x₀ α) ↔ x₀ ∈ lcHalf κ (F x₀ α)) := fun α hα z => by
    rw [app_lam hα (by prove_def), mem_sep (by prove_def)]
  have h4 : ∀ α β z, α ∈ lam → β ∈ lam → α ∈ β → z ∈ F x₀ β →
      (z ∈ lcHalf κ (F x₀ α) ↔ x₀ ∈ lcHalf κ (F x₀ α)) := fun α β z _ _ hαβ hz => (hFm.1 hz).2 α hαβ
  refine ⟨_, IsOD.of_UT (f := fun _ (c : Fin 4 → _) => SetModel.lam (c 3) fun α =>
    sep (lcBranch (c 0) (c 1) (c 2) α) fun z => ¬ (z ∈ lcHalf (c 0) (lcBranch (c 0) (c 1) (c 2) α) ↔
      c 2 ∈ lcHalf (c 0) (lcBranch (c 0) (c 1) (c 2) α))) (by prove_up) (c := ![κ, A, x₀, lam])
      fun i => by
        fin_cases i
        exacts [.ord hO, hA.isOD, .ord (hO.mem (hAκ x₀ (hDm hx₀).1)), .ord hlO],
    fun α hα z hz => hFA _ _ z ((hTm α hα z).1 hz).1, fun α hα => ?_, fun α β hα hβ hne => ?_⟩
  · obtain ⟨h5, h6, h7⟩ := h3 α hα
    by_cases h8 : x₀ ∈ lcHalf κ (F x₀ α)
    · refine h7.mono fun z hz => (hTm α hα z).2 ?_
      obtain ⟨h9, h10⟩ := mem_sdiff.1 hz
      exact ⟨h9, fun h => h10 (h.2 h8)⟩
    · exact h6.mono fun z hz => (hTm α hα z).2 ⟨h5 z hz, fun h => h8 (h.1 hz)⟩
  · refine eq_empty_iff.2 fun z hz => ?_
    obtain ⟨h5, h6⟩ := mem_inter.1 hz
    have h5 := (hTm α hα z).1 h5
    have h6 := (hTm β hβ z).1 h6
    rcases (hlO.mem hα).trichotomy (hlO.mem hβ) with h7 | h7 | h7
    · exact h5.2 (h4 α β z hα hβ h7 h6.1)
    · exact hne h7
    · exact h6.2 (h4 β α z hβ hα h7 h5.1)

/-- A set in HOD that differs from an atom contained in it by a nonstationary set is an atom. -/
theorem IsHODAtom.lc_of_subset {κ B C : V} (hs : SmallCard κ) (h : IsHODAtom κ B) (hC : HD ∅ C)
    (hBC : B ⊆ C) (h' : ¬ IsStationary (C \ B) κ) : IsHODAtom κ C := by
  refine ⟨hC, h.2.1.mono hBC, fun A hA hAC => ?_⟩
  rcases h.2.2 (B ∩ A) (HD.of_subset (IsOD.op₂ (F := fun _ x y => x ∩ y) (by prove_up)
      h.1.isOD hA.isOD) fun u hu => hA.mem (mem_inter.1 hu).2) (fun x hx => (mem_inter.1 hx).1)
    with h1 | h1
  · refine .inl fun h2 => ?_
    refine (lc_isStationary_union hs h2 (B := B ∩ A) (C := C \ B) fun x hx => ?_).elim h1 h'
    by_cases h4 : x ∈ B
    · exact .inl (mem_inter.2 ⟨h4, hx⟩)
    · exact .inr (mem_sdiff.2 ⟨hAC x hx, h4⟩)
  · refine .inr fun h2 => ?_
    refine (lc_isStationary_union hs h2 (B := B \ (B ∩ A)) (C := C \ B) fun x hx => ?_).elim h1 h'
    obtain ⟨h5, h6⟩ := mem_sdiff.1 hx
    by_cases h4 : x ∈ B
    · exact .inl (mem_sdiff.2 ⟨h4, fun h7 => h6 (mem_inter.1 h7).2⟩)
    · exact .inr (mem_sdiff.2 ⟨h5, h4⟩)

/-- **Remark 3.4** (`rem:3.4`). Let `κ` be `ω`-strongly measurable in HOD, let
`S = {α < κ | cof(α) = ω}`, and let `I` be the nonstationary ideal at `κ`.

1. `S ∈ HOD` and `I ∩ HOD ∈ HOD`;
2. the Boolean algebra `(P(S) ∩ HOD)/I` is atomic: every stationary subset of `S` in HOD contains an
   atom;
3. for every `λ` as in Definition 3.3 the Boolean algebra has fewer than `λ` atoms: there are `ζ < λ`
   and a partition `⟨T_α | α < ζ⟩ ∈ HOD` of `S` into atoms, and every atom is equal to some `T_α` modulo
   `I`;
4. `κ` is a measurable cardinal in HOD.

The notes state part 3 for each `λ` with `(2^λ)^HOD < κ`, which fails for `λ = 1`, since the algebra has
an atom (`remark3_4_one`).

The notes do not give a proof. Part 2 is the usual argument with a tree of splittings
(`lc_many_of_no_atom`): below a set without atoms there are `λ` many disjoint stationary sets in HOD,
because the ideal is `κ`-complete and `(2^λ)^HOD < κ`. For part 3 choose disjoint atoms by recursion
until the rest of `S` is not stationary; this happens before step `λ`. -/
theorem remark3_4 {κ : V} (h : IsOmegaStronglyMeasurable κ) :
    (HD ∅ (cofOmega κ) ∧ HD ∅ (sep (power κ) fun A => HD ∅ A ∧ ¬ IsStationary A κ)) ∧
    (∀ A, HD ∅ A → A ⊆ cofOmega κ → IsStationary A κ → ∃ B, B ⊆ A ∧ IsHODAtom κ B) ∧
    (∀ lam, lam ∈ κ → ∅ ∈ lam → SizeLtIn (HD ∅) (sep (power lam) (HD ∅)) κ →
      (¬ ∃ T, HD ∅ T ∧ IsStatPart T lam κ (cofOmega κ)) →
      ∃ ζ T, ζ ∈ lam ∧ HD ∅ T ∧ IsStatPart T ζ κ (cofOmega κ) ∧
        (∀ α, α ∈ ζ → IsHODAtom κ (app T α)) ∧
        ∀ B, B ⊆ cofOmega κ → IsHODAtom κ B → ∃ α, α ∈ ζ ∧
          ¬ IsStationary (B \ app T α) κ ∧ ¬ IsStationary (app T α \ B) κ) ∧
    IsMeasurable (⟨κ, .ord h.1.1.1⟩ : HM (∅ : V)) := by
  obtain ⟨hκ, hω, hl⟩ := h
  have hs := hκ.smallCard hω
  have hO := hκ.1.1
  have hS := HD.lc_cofOmega hO
  have hSκ : cofOmega κ ⊆ κ := fun x hx => (mem_cofOmega.1 hx).1
  have hSs := isStationary_cofOmega hs
  -- a family of `λ` many disjoint stationary sets gives a partition
  have hpart : ∀ {lam T}, lam ∈ κ → ∅ ∈ lam → (¬ ∃ T, HD ∅ T ∧ IsStatPart T lam κ (cofOmega κ)) →
      IsOD ∅ T → (∀ α, α ∈ lam → app T α ⊆ cofOmega κ) →
      (∀ α, α ∈ lam → IsStationary (app T α) κ) →
      ¬ ∀ α β, α ∈ lam → β ∈ lam → α ≠ β → app T α ∩ app T β = ∅ :=
    fun {lam T} hl h0 hn hT h1 h2 h3 =>
      hn ⟨_, HD.lc_merge hO (hO.mem hl) hSκ hS.isOD hT, lc_isStatPart_merge h0 h1 h2 h3⟩
  have hat : ∀ A, HD ∅ A → A ⊆ cofOmega κ → IsStationary A κ → ∃ B, B ⊆ A ∧ IsHODAtom κ B := by
    intro A hA hAS hAs
    by_contra hno
    obtain ⟨lam, hl, h0, hP, hn⟩ := hl
    obtain ⟨T, hT, h1, h2, h3⟩ := lc_many_of_no_atom hκ hω hA (fun x hx => hSκ x (hAS x hx)) hAs hl
      hP hno
    exact hpart hl h0 hn hT (fun α hα x hx => hAS x (h1 α hα x hx)) h2 h3
  refine ⟨⟨hS, .of_subset (IsOD.op₁ (F := fun _ κ => sep (power κ) fun A => HD ∅ A ∧
      ¬ IsStationary A κ) (by prove_up) (.ord hO)) fun A hA => ((mem_sep (by prove_def)).1 hA).2.1⟩,
    hat, fun lam hl h0 _ hn => ?_, ?_⟩
  · have hlO := hO.mem hl
    let T : V → V := lcAtoms κ (cofOmega κ)
    let R : V → V := fun α => sep (cofOmega κ) fun x => ∀ β, β ∈ α → x ∉ T β
    have hRm : ∀ α x, x ∈ R α ↔ x ∈ cofOmega κ ∧ ∀ β, β ∈ α → x ∉ T β := fun α x =>
      mem_sep (by prove_def)
    have hT : ∀ α, α ∈ κ → IsStationary (R α) κ → IsHODAtom κ (T α) ∧ T α ⊆ cofOmega κ ∧
        ∀ β, β ∈ α → T α ∩ T β = ∅ := fun α hα h1 => by
      obtain ⟨B, hB, hBa⟩ := hat (R α) (HD.lc_of_ord hO (fun x hx => hSκ x ((hRm α x).1 hx).1)
        (IsOD.op₂ (F := fun _ κ α => sep (cofOmega κ) fun x => ∀ β, β ∈ α →
          x ∉ lcAtoms κ (cofOmega κ) β) (by prove_up) (.ord hO) (.ord (hO.mem hα))))
        (fun x hx => ((hRm α x).1 hx).1) h1
      refine lc_atoms_spec ⟨B, hBa, fun x hx => ((hRm α x).1 (hB x hx)).1, fun β hβ =>
        eq_empty_iff.2 fun x hx => ?_⟩
      obtain ⟨h2, h3⟩ := mem_inter.1 hx
      exact ((hRm α x).1 (hB x h2)).2 β hβ h3
    have hdis : ∀ ζ, IsOrd ζ → ζ ⊆ κ → (∀ α, α ∈ ζ → IsStationary (R α) κ) → ∀ α β, α ∈ ζ → β ∈ ζ →
        α ≠ β → T α ∩ T β = ∅ := fun ζ hζ hζκ h1 α β hα hβ hne => by
      rcases (hζ.mem hα).trichotomy (hζ.mem hβ) with h2 | h2 | h2
      · refine eq_empty_iff.2 fun x hx => ?_
        obtain ⟨h3, h4⟩ := mem_inter.1 hx
        exact eq_empty_iff.1 ((hT β (hζκ β hβ) (h1 β hβ)).2.2 α h2) x (mem_inter.2 ⟨h4, h3⟩)
      · exact (hne h2).elim
      · exact (hT α (hζκ α hα) (h1 α hα)).2.2 β h2
    have hOD : ∀ ζ, IsOrd ζ → IsOD ∅ (SetModel.lam ζ T) := fun ζ hζ => IsOD.op₂
      (F := fun _ κ ζ => SetModel.lam ζ (lcAtoms κ (cofOmega κ))) (by prove_up) (.ord hO) (.ord hζ)
    have happ : ∀ {ζ α}, α ∈ ζ → app (SetModel.lam ζ T) α = T α := fun hα => app_lam hα
    have hsub : ∀ {ζ}, ζ ∈ κ → ζ ⊆ κ := fun hζ => hO.1 _ hζ
    -- the sequence of atoms exhausts `S` before `λ`
    obtain ⟨α₀, hα₀, h1⟩ : ∃ α, α ∈ lam ∧ ¬ IsStationary (R α) κ := by
      by_contra h1
      push Not at h1
      refine hpart hl h0 hn (hOD lam hlO) (fun α hα => ?_) (fun α hα => ?_) fun α β hα hβ hne => ?_
      · rw [happ hα]; exact (hT α (hsub hl α hα) (h1 α hα)).2.1
      · rw [happ hα]; exact (hT α (hsub hl α hα) (h1 α hα)).1.2.1
      · rw [happ hα, happ hβ]; exact hdis lam hlO (hsub hl) h1 α β hα hβ hne
    obtain ⟨ζ, hζ, h2, h3⟩ := (hlO.mem hα₀).exists_least (P := fun α => ¬ IsStationary (R α) κ) h1
      (by prove_def)
    have h3' : ∀ α, α ∈ ζ → IsStationary (R α) κ := fun α hα => not_not.1 (h3 α hα)
    have hζl : ζ ∈ lam := (hζ.mem_or_subset hlO).resolve_right fun h4 => h3 α₀ (h4 α₀ hα₀) h1
    have hζκ := hO.1 _ hl ζ hζl
    have hζ0 : ∅ ∈ ζ := by
      refine (isOrd_empty.mem_or_subset hζ).resolve_right fun h4 => h2 (hSs.mono fun x hx =>
        (hRm ζ x).2 ⟨hx, fun β hβ => (notMem_empty β (h4 β hβ)).elim⟩)
    have hTs : ∀ α, α ∈ ζ → app (SetModel.lam ζ T) α ⊆ cofOmega κ := fun α hα => by
      rw [happ hα]; exact (hT α (hsub hζκ α hα) (h3' α hα)).2.1
    have hM := lc_isStatPart_merge (T := SetModel.lam ζ T) (κ := κ) (S := cofOmega κ) hζ0 hTs
      (fun α hα => by rw [happ hα]; exact (hT α (hsub hζκ α hα) (h3' α hα)).1.2.1)
      fun α β hα hβ hne => by
        rw [happ hα, happ hβ]; exact hdis ζ hζ (hsub hζκ) h3' α β hα hβ hne
    have hMD := HD.lc_merge hO hζ hSκ hS.isOD (hOD ζ hζ)
    have hMa : ∀ α, α ∈ ζ → IsHODAtom κ (app (lcMerge (SetModel.lam ζ T) ζ (cofOmega κ)) α) := by
      intro α hα
      refine (hT α (hsub hζκ α hα) (h3' α hα)).1.lc_of_subset hs (HD.lc_of_ord hO
        (fun x hx => hSκ x (hM.subset α hα x hx)) (IsOD.op₂ (F := fun _ f x => app f x) (by prove_up)
          hMD.isOD (.ord (hζ.mem hα)))) (fun x hx => (lc_app_merge hα).2
            ⟨hTs α hα x (happ hα ▸ hx), .inl (happ hα ▸ hx)⟩) fun h4 => h2 (h4.mono fun x hx => ?_)
      obtain ⟨h5, h6⟩ := mem_sdiff.1 hx
      obtain ⟨h7, h8⟩ := (lc_app_merge hα).1 h5
      refine (hRm ζ x).2 ⟨h7, fun β hβ => ?_⟩
      rcases h8 with h8 | ⟨-, h8⟩
      · exact (h6 (happ hα ▸ h8)).elim
      · exact happ hβ ▸ h8 β hβ
    refine ⟨ζ, _, hζl, hMD, hM, hMa, fun B hBS hB => ?_⟩
    obtain ⟨α, hα, h4⟩ := hB.2.1.lc_split hs ⟨ζ, hζκ, .refl _⟩
      (R := fun α x => x ∈ app (lcMerge (SetModel.lam ζ T) ζ (cofOmega κ)) α)
      fun x hx => hM.cover x (hBS x hx)
    have h5 : sep B (fun x => x ∈ app (lcMerge (SetModel.lam ζ T) ζ (cofOmega κ)) α) =
        B ∩ app (lcMerge (SetModel.lam ζ T) ζ (cofOmega κ)) α := SetModel.ext fun x => by
      rw [mem_sep (by prove_def), mem_inter]
    rw [h5] at h4
    have h6 : HD ∅ (B ∩ app (lcMerge (SetModel.lam ζ T) ζ (cofOmega κ)) α) := .of_subset
      (IsOD.op₂ (F := fun _ x y => x ∩ y) (by prove_up) hB.1.isOD (hMa α hα).1.isOD) fun u hu =>
        hB.1.mem (mem_inter.1 hu).1
    refine ⟨α, hα, fun h7 => ?_, fun h7 => ?_⟩
    · refine (hB.2.2 _ h6 fun x hx => (mem_inter.1 hx).1).elim (fun h => h h4) fun h => h (h7.mono
        fun x hx => ?_)
      exact mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, fun h8 => (mem_sdiff.1 hx).2 (mem_inter.1 h8).2⟩
    · refine ((hMa α hα).2.2 _ h6 fun x hx => (mem_inter.1 hx).2).elim (fun h => h h4) fun h => h
        (h7.mono fun x hx => ?_)
      exact mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, fun h8 => (mem_sdiff.1 hx).2 (mem_inter.1 h8).1⟩
  · obtain ⟨B, hBS, hB⟩ := hat _ hS (fun x hx => hx) hSs
    exact hB.isMeasurable hκ hω fun x hx => hSκ x (hBS x hx)

/-- **Remark 3.4 for `λ = 1`** (`rem:3.4-one`). Let `κ` be `ω`-strongly measurable in HOD. Then
`(2^λ)^HOD < κ` for `λ = 1`, and the Boolean algebra of Remark 3.4 has at least one atom, so that it does
not have fewer than `λ` atoms. -/
theorem remark3_4_one {κ : V} (h : IsOmegaStronglyMeasurable κ) :
    SizeLtIn (HD ∅) (sep (power (succ ∅)) (HD ∅)) κ ∧ ∃ B, B ⊆ cofOmega κ ∧ IsHODAtom κ B := by
  have hO := h.1.1.1
  refine ⟨?_, (remark3_4 h).2.1 _ (HD.lc_cofOmega hO) (fun x hx => hx)
    (isStationary_cofOmega (h.1.smallCard h.2.1))⟩
  have h2 : IsOrd (succ (succ (∅ : V))) := isOrd_empty.succ.succ
  have h1 : succ (succ (∅ : V)) ∈ κ :=
    hO.trans (succ_mem_omega (succ_mem_omega empty_mem_omega)) h.2.1
  have hsub : ∀ x, x ∈ sep (power (succ (∅ : V))) (HD ∅) → x ∈ succ (succ (∅ : V)) := fun x hx => by
    have h3 := mem_power.1 ((mem_sep (by prove_def)).1 hx).1
    by_cases h4 : (∅ : V) ∈ x
    · refine mem_succ.2 (.inr (SetModel.ext fun z => ⟨fun hz => h3 z hz, fun hz => ?_⟩))
      rcases mem_succ.1 hz with h5 | rfl
      · exact (notMem_empty z h5).elim
      · exact h4
    · refine mem_succ.2 (.inl (mem_succ.2 (.inr (eq_empty_iff.2 fun z hz => ?_))))
      rcases mem_succ.1 (h3 z hz) with h5 | rfl
      · exact notMem_empty z h5
      · exact h4 hz
  have hd : HD ∅ (sep (power (succ (∅ : V))) (HD ∅)) := .of_subset (IsOD.op₁
    (F := fun _ x => sep (power x) (HD ∅)) (by prove_up) (.ord isOrd_empty.succ)) fun x hx =>
      ((mem_sep (by prove_def)).1 hx).2
  refine ⟨_, h1, lam (sep (power (succ ∅)) (HD ∅)) fun x => x, HD.lc_of_fn (IsOD.op₁
    (F := fun _ x => lam x fun y => y) (by prove_up) hd.isOD) (isFn_lam _) hd fun x hx => ?_,
    (isFn_lam _).isFunc fun x hx => ?_, fun x y hx hy h3 => ?_⟩
  · rw [app_lam hx]; exact hd.mem hx
  · rw [app_lam hx]; exact hsub x hx
  · rwa [app_lam hx, app_lam hy] at h3

end Woodin2019
