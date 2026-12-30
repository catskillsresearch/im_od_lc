module

public import Woodin2019.Defs
public import Woodin2019.Basic.InnerModels
public import SetModel.OrdinalDefinability.HODL
public import SetModel.SetTheory.RankAlgebra
public import SetModel.UniversallyBaire.MissedSets

/-!
# `∞`-Borel codes (Section 1.6)

The class of codes and their interpretation are defined for any set `T` of atoms, so that the codes
for subsets of `ω^ω` and of its finite powers are cases of one notion.

* `cAt s`, `cUn f`, `cNg w`: the pairs `(0, s)`, `(1, f)` and `(2, w)`.
* `IsCodeOn T w`: `w` belongs to the smallest class that contains `(0, s)` for `s ∈ T`, contains
  `(1, ⟨w_α : α < η⟩)` for every sequence of elements of the class of length `η > 0`, and contains
  `(2, w)` for its elements `w` (`isCodeOn_iff`, `IsCodeOn.induction`).
* `TrC E w`: the code `w` is true, if `E` is the set of the true atoms.
* `IsBC w` (Definition 1.43): `w` is an `∞`-Borel code, with atoms from `ω^{<ω}`.
* `bSet w` (Definition 1.44): the set `A_w ⊆ ω^ω`.
* `IsInftyBorel A` (Definition 1.45): the set `A ⊆ ω^ω` is `∞`-Borel.
* `SimB w v` (Definition 1.47): the relation `w ∼_∞ v`.
* `IsSimClosed N` (Definition 1.49): `N` is `(∼_∞)`-closed.
* `RlPow k`, `IsBCk k w`, `bSetk k w`, `IsSimClosedK N k` (Definition 1.53): the same notions for
  the product space `(ω^ω)^k`, whose elements are the functions from `k` to `ω^ω`.
* `IsStrongSimClosed N` (Definition 1.55): `N` is strongly `(∼_∞)`-closed.
* `orC`, `andC`, `sdC`: codes of unions, intersections and symmetric differences of two sets.
* `isBC_emb`, `mem_bSet_emb`: the codes and their interpretation are absolute.
* `lemma1_50`, `lemma1_51` (Lemmas 1.50 and 1.51): HOD is `(∼_∞)`-closed, and closedness is decided
  by the codes of nonempty sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Codes over a set of atoms -/

/-- The code `(0, s)`. -/
noncomputable def cAt (s : V) : V := opair ∅ s

/-- The code `(1, f)`. -/
noncomputable def cUn (f : V) : V := opair (succ ∅) f

/-- The code `(2, w)`. -/
noncomputable def cNg (w : V) : V := opair (succ (succ ∅)) w

@[defn] protected theorem DT.cAt {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cAt (f c) := by
  unfold Woodin2019.cAt; prove_def

@[defn] protected theorem DT.cUn {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cUn (f c) := by
  unfold Woodin2019.cUn; prove_def

@[defn] protected theorem DT.cNg {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cNg (f c) := by
  unfold Woodin2019.cNg; prove_def

@[defnu] protected theorem UT.cAt {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => cAt (f A c) := by unfold Woodin2019.cAt; prove_up

@[defnu] protected theorem UT.cUn {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => cUn (f A c) := by unfold Woodin2019.cUn; prove_up

@[defnu] protected theorem UT.cNg {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => cNg (f A c) := by unfold Woodin2019.cNg; prove_up

open Classical in
/-- The set `w` is a code with atoms from `T`, as a truth value. -/
noncomputable def codeV (T w : V) : V :=
  recT (fun w h => if (∃ s, s ∈ T ∧ w = cAt s) ∨
    (∃ f η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ w = cUn f ∧ ∀ α, α ∈ η → app h (app f α) ≠ ∅) ∨
    (∃ v, w = cNg v ∧ app h v ≠ ∅) then succ ∅ else ∅) w

/-- The set `w` is a **code with atoms from `T`**: it belongs to the smallest class that contains
`(0, s)` for `s ∈ T` and `(1, ⟨w_α : α < η⟩)` for every ordinal `η > 0` and every sequence of its
elements, and `(2, w)` for its elements `w`. -/
def IsCodeOn (T w : V) : Prop := codeV T w ≠ ∅

open Classical in
/-- The truth value of the code `w` if `E` is the set of the true atoms. -/
noncomputable def truV (E w : V) : V :=
  recT (fun w h => if (∃ s, s ∈ E ∧ w = cAt s) ∨
    (∃ f α, w = cUn f ∧ α ∈ dom f ∧ app h (app f α) ≠ ∅) ∨
    (∃ v, w = cNg v ∧ app h v = ∅) then succ ∅ else ∅) w

/-- The code `w` is **true** if `E` is the set of the true atoms: `(0, s)` is true if `s ∈ E`, a
code `(1, ⟨w_α : α < η⟩)` is true if some `w_α` is true, and `(2, w)` is true if `w` is not true. -/
def TrC (E w : V) : Prop := truV E w ≠ ∅

section Def

open Classical

variable {f g : (Fin n → V) → V} {f' g' : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.codeV (hf : DT f) (hg : DT g) : DT fun c => codeV (f c) (g c) := by
  unfold Woodin2019.codeV; prove_def

@[defnu] protected theorem UT.codeV (hf : UT f') (hg : UT g') :
    UT fun A c => codeV (f' A c) (g' A c) := by unfold Woodin2019.codeV; prove_up

@[defn] protected theorem DP.isCodeOn (hf : DT f) (hg : DT g) :
    DP fun c => IsCodeOn (f c) (g c) := by unfold Woodin2019.IsCodeOn; prove_def

@[defnu] protected theorem UP.isCodeOn (hf : UT f') (hg : UT g') :
    UP fun A c => IsCodeOn (f' A c) (g' A c) := by unfold Woodin2019.IsCodeOn; prove_up

@[defn] protected theorem DT.truV (hf : DT f) (hg : DT g) : DT fun c => truV (f c) (g c) := by
  unfold Woodin2019.truV; prove_def

@[defnu] protected theorem UT.truV (hf : UT f') (hg : UT g') :
    UT fun A c => truV (f' A c) (g' A c) := by unfold Woodin2019.truV; prove_up

@[defn] protected theorem DP.trC (hf : DT f) (hg : DT g) : DP fun c => TrC (f c) (g c) := by
  unfold Woodin2019.TrC; prove_def

@[defnu] protected theorem UP.trC (hf : UT f') (hg : UT g') :
    UP fun A c => TrC (f' A c) (g' A c) := by unfold Woodin2019.TrC; prove_up

end Def

variable {T T' E E' s f v w η α : V}

@[simp] theorem cAt_inj : cAt s = cAt v ↔ s = v := by simp [cAt]

@[simp] theorem cUn_inj : cUn s = cUn v ↔ s = v := by simp [cUn]

@[simp] theorem cNg_inj : cNg s = cNg v ↔ s = v := by simp [cNg]

theorem ib_two_ne_zero : succ (succ (∅ : V)) ≠ ∅ := succ_ne_empty _

theorem ib_two_ne_one : succ (succ (∅ : V)) ≠ succ ∅ := fun h => succ_ne_empty _ (succ_inj h)

@[simp] theorem cAt_ne_cUn : cAt s ≠ cUn v := fun h => succ_ne_empty (∅ : V) (opair_inj.1 h).1.symm

@[simp] theorem cAt_ne_cNg : cAt s ≠ cNg v := fun h => ib_two_ne_zero (opair_inj.1 h).1.symm

@[simp] theorem cUn_ne_cNg : cUn s ≠ cNg v := fun h => ib_two_ne_one (opair_inj.1 h).1.symm

@[simp] theorem cUn_ne_cAt : cUn s ≠ cAt v := fun h => cAt_ne_cUn h.symm

@[simp] theorem cNg_ne_cAt : cNg s ≠ cAt v := fun h => cAt_ne_cNg h.symm

@[simp] theorem cNg_ne_cUn : cNg s ≠ cUn v := fun h => cUn_ne_cNg h.symm

theorem mem_tc_cNg : v ∈ tc (cNg v) := mem_tc_opair

theorem app_mem_tc_cUn (hf : IsFn f η) (hα : α ∈ η) : app f α ∈ tc (cUn f) := by
  have h1 : f ∈ tc (cUn f) := mem_tc_opair
  have h2 := isTrans_tc _ _ h1 _ (IsFunc.opair_app_mem hf hα)
  have h3 : upair α (app f α) ∈ tc (cUn f) := isTrans_tc _ _ h2 _ (by simp [opair])
  exact isTrans_tc _ _ h3 _ (by simp)

/-- The clauses of the definition of the codes. -/
theorem isCodeOn_iff : IsCodeOn T w ↔ (∃ s, s ∈ T ∧ w = cAt s) ∨
    (∃ f η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ w = cUn f ∧ ∀ α, α ∈ η → IsCodeOn T (app f α)) ∨
    ∃ v, w = cNg v ∧ IsCodeOn T v := by
  classical
  have h1 : codeV T w = _ := recT_eq w
  have h2 : ∀ {v}, v ∈ tc w → app (lam (tc w) (codeV T)) v = codeV T v := fun hv => app_lam hv
  rw [IsCodeOn, h1]
  change (if (∃ s, s ∈ T ∧ w = cAt s) ∨ (∃ f η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ w = cUn f ∧
    ∀ α, α ∈ η → app (lam (tc w) (codeV T)) (app f α) ≠ ∅) ∨
      (∃ v, w = cNg v ∧ app (lam (tc w) (codeV T)) v ≠ ∅) then succ ∅ else ∅) ≠ ∅ ↔ _
  have h3 : ((∃ s, s ∈ T ∧ w = cAt s) ∨ (∃ f η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ w = cUn f ∧
      ∀ α, α ∈ η → app (lam (tc w) (codeV T)) (app f α) ≠ ∅) ∨
      (∃ v, w = cNg v ∧ app (lam (tc w) (codeV T)) v ≠ ∅)) ↔
      ((∃ s, s ∈ T ∧ w = cAt s) ∨
    (∃ f η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ w = cUn f ∧ ∀ α, α ∈ η → IsCodeOn T (app f α)) ∨
    ∃ v, w = cNg v ∧ IsCodeOn T v) := by
    refine or_congr_right (or_congr ?_ ?_)
    · refine exists_congr fun f => exists_congr fun η => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun hf => and_congr_right fun hw =>
          forall_congr' fun α => imp_congr_right fun hα => ?_
      subst hw
      rw [h2 (app_mem_tc_cUn hf hα)]; rfl
    · refine exists_congr fun v => and_congr_right fun hw => ?_
      subst hw
      rw [h2 mem_tc_cNg]; rfl
  split_ifs with h
  · exact iff_of_true (succ_ne_empty _) (h3.1 h)
  · exact iff_of_false (fun h' => h' rfl) fun h' => h (h3.2 h')

theorem isCodeOn_cAt : IsCodeOn T (cAt s) ↔ s ∈ T := by
  rw [isCodeOn_iff]; simp

theorem isCodeOn_cNg : IsCodeOn T (cNg w) ↔ IsCodeOn T w := by
  rw [isCodeOn_iff]; simp

theorem isCodeOn_cUn : IsCodeOn T (cUn f) ↔
    ∃ η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ ∀ α, α ∈ η → IsCodeOn T (app f α) := by
  rw [isCodeOn_iff]
  constructor
  · rintro (⟨s, -, h⟩ | ⟨g, η, h1, h2, h3, h4, h5⟩ | ⟨v, h, -⟩)
    · exact (cUn_ne_cAt h).elim
    · obtain rfl := cUn_inj.1 h4
      exact ⟨η, h1, h2, h3, h5⟩
    · exact (cUn_ne_cNg h).elim
  · rintro ⟨η, h1, h2, h3, h5⟩
    exact .inr (.inl ⟨f, η, h1, h2, h3, rfl, h5⟩)

/-- **Minimality of the class of codes**: a definable class that contains the codes `(0, s)` for
`s ∈ T` and is closed under the two other clauses contains all codes. -/
theorem IsCodeOn.induction {P : V → Prop} (h0 : ∀ s, s ∈ T → P (cAt s))
    (h1 : ∀ f η, IsOrd η → η ≠ ∅ → IsFn f η → (∀ α, α ∈ η → IsCodeOn T (app f α)) →
      (∀ α, α ∈ η → P (app f α)) → P (cUn f))
    (h2 : ∀ w, IsCodeOn T w → P w → P (cNg w)) (hw : IsCodeOn T w)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P w := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  refine tc_induction (P := fun w => IsCodeOn T w → P w) (fun w ih hw => ?_) w (by prove_def) hw
  rcases isCodeOn_iff.1 hw with ⟨s, hs, rfl⟩ | ⟨f, η, hη, h0', hf, rfl, h⟩ | ⟨v, rfl, hv⟩
  · exact h0 s hs
  · exact h1 f η hη h0' hf h fun α hα => ih _ (app_mem_tc_cUn hf hα) (h α hα)
  · exact h2 v hv (ih v mem_tc_cNg hv)

theorem trC_iff : TrC E w ↔ (∃ s, s ∈ E ∧ w = cAt s) ∨
    (∃ f α, w = cUn f ∧ α ∈ dom f ∧ app (lam (tc w) (truV E)) (app f α) ≠ ∅) ∨
    ∃ v, w = cNg v ∧ app (lam (tc w) (truV E)) v = ∅ := by
  classical
  have h1 : truV E w = _ := recT_eq w
  rw [TrC, h1]
  split_ifs with h
  · exact iff_of_true (succ_ne_empty _) h
  · exact iff_of_false (fun h' => h' rfl) h

@[simp] theorem trC_cAt : TrC E (cAt s) ↔ s ∈ E := by
  rw [trC_iff]; simp

@[simp] theorem trC_cNg : TrC E (cNg w) ↔ ¬ TrC E w := by
  rw [trC_iff]
  constructor
  · rintro (⟨s, -, h⟩ | ⟨g, α, h, -⟩ | ⟨v, h, h'⟩)
    · exact (cNg_ne_cAt h).elim
    · exact (cNg_ne_cUn h).elim
    · obtain rfl := cNg_inj.1 h
      rw [app_lam mem_tc_cNg] at h'
      exact fun h2 => h2 h'
  · intro h
    refine .inr (.inr ⟨w, rfl, ?_⟩)
    rw [app_lam mem_tc_cNg]
    exact not_not.1 h

theorem trC_cUn (hf : IsFn f η) : TrC E (cUn f) ↔ ∃ α, α ∈ η ∧ TrC E (app f α) := by
  rw [trC_iff]
  constructor
  · rintro (⟨s, -, h⟩ | ⟨g, α, h, h1, h2⟩ | ⟨v, h, -⟩)
    · exact (cUn_ne_cAt h).elim
    · obtain rfl := cUn_inj.1 h
      rw [hf.dom_eq] at h1
      rw [app_lam (app_mem_tc_cUn hf h1)] at h2
      exact ⟨α, h1, h2⟩
    · exact (cUn_ne_cNg h).elim
  · rintro ⟨α, h1, h2⟩
    refine .inr (.inl ⟨f, α, rfl, by rwa [hf.dom_eq], ?_⟩)
    rw [app_lam (app_mem_tc_cUn hf h1)]
    exact h2

/-! ### `∞`-Borel codes and `∞`-Borel sets -/

/-- **Definition 1.43** (`def:1.43`). The set `w` is an **`∞`-Borel code**: it belongs to the
smallest class `I` with (1) `(0, s) ∈ I` for all `s ∈ ω^{<ω}`; (2) `(1, ⟨w_α : α < η⟩) ∈ I` for
every ordinal `η > 0` and every sequence with `w_α ∈ I` for all `α < η`; (3) `(2, w) ∈ I` for all
`w ∈ I`. The clauses are `isBC_cAt`, `isBC_cUn` and `isBC_cNg`, and the minimality is
`IsBC.induction`. -/
def IsBC (w : V) : Prop := IsCodeOn (FinSeq omega) w

/-- **Definition 1.44** (`def:1.44`). The **interpretation** `A_w ⊆ ω^ω` of the `∞`-Borel code `w`.
The recursion on `w` is `bSet_cAt`, `bSet_cUn` and `bSet_cNg`. -/
noncomputable def bSet (w : V) : V :=
  sep (Rl V) fun x => TrC (sep (FinSeq omega) fun s => s ⊆ x) w

/-- **Definition 1.45** (`def:1.45`). The set `A` is **`∞`-Borel** if `A = A_w` for some `∞`-Borel
code `w`. Such a set is a subset of `ω^ω` (`IsInftyBorel.subset`). -/
def IsInftyBorel (A : V) : Prop := ∃ w, IsBC w ∧ A = bSet w

section Def

variable {f : (Fin n → V) → V} {f' : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DP.isBC (hf : DT f) : DP fun c => IsBC (f c) := by
  unfold Woodin2019.IsBC; prove_def

@[defnu] protected theorem UP.isBC (hf : UT f') : UP fun A c => IsBC (f' A c) := by
  unfold Woodin2019.IsBC; prove_up

@[defn] protected theorem DT.bSet (hf : DT f) : DT fun c => bSet (f c) := by
  unfold Woodin2019.bSet; prove_def

@[defnu] protected theorem UT.bSet (hf : UT f') : UT fun A c => bSet (f' A c) := by
  unfold Woodin2019.bSet; prove_up

@[defn] protected theorem DP.isInftyBorel (hf : DT f) : DP fun c => IsInftyBorel (f c) := by
  unfold Woodin2019.IsInftyBorel; prove_def

@[defnu] protected theorem UP.isInftyBorel (hf : UT f') :
    UP fun A c => IsInftyBorel (f' A c) := by unfold Woodin2019.IsInftyBorel; prove_up

end Def

theorem isBC_cAt : IsBC (cAt s) ↔ s ∈ FinSeq (omega : V) := isCodeOn_cAt

theorem isBC_cUn : IsBC (cUn f) ↔
    ∃ η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ ∀ α, α ∈ η → IsBC (app f α) := isCodeOn_cUn

theorem isBC_cNg : IsBC (cNg w) ↔ IsBC w := isCodeOn_cNg

/-- Minimality of the class of the `∞`-Borel codes. -/
theorem IsBC.induction {P : V → Prop} (h0 : ∀ s, s ∈ FinSeq (omega : V) → P (cAt s))
    (h1 : ∀ f η, IsOrd η → η ≠ ∅ → IsFn f η → (∀ α, α ∈ η → IsBC (app f α)) →
      (∀ α, α ∈ η → P (app f α)) → P (cUn f))
    (h2 : ∀ w, IsBC w → P w → P (cNg w)) (hw : IsBC w)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P w :=
  IsCodeOn.induction h0 h1 h2 hw hP

theorem mem_bSet {x : V} :
    x ∈ bSet w ↔ x ∈ Rl V ∧ TrC (sep (FinSeq omega) fun s => s ⊆ x) w :=
  mem_sep (by prove_def)

theorem bSet_subset : bSet w ⊆ Rl V := fun _ hx => (mem_bSet.1 hx).1

theorem IsInftyBorel.subset {A : V} (h : IsInftyBorel A) : A ⊆ Rl V := by
  obtain ⟨w, -, rfl⟩ := h; exact bSet_subset

theorem bSet_cAt (hs : s ∈ FinSeq (omega : V)) : bSet (cAt s) = sep (Rl V) fun x => s ⊆ x := by
  refine SetModel.ext fun x => ?_
  rw [mem_bSet, mem_sep (by prove_def), trC_cAt, mem_sep (by prove_def)]
  exact and_congr_right fun _ => and_iff_right hs

theorem bSet_cUn (hf : IsFn f η) :
    bSet (cUn f) = sep (Rl V) fun x => ∃ α, α ∈ η ∧ x ∈ bSet (app f α) := by
  refine SetModel.ext fun x => ?_
  rw [mem_bSet, mem_sep (by prove_def), trC_cUn hf]
  exact and_congr_right fun hx => exists_congr fun α => and_congr_right fun _ =>
    ⟨fun h => mem_bSet.2 ⟨hx, h⟩, fun h => (mem_bSet.1 h).2⟩

theorem bSet_cNg : bSet (cNg w) = Rl V \ bSet w := by
  refine SetModel.ext fun x => ?_
  rw [mem_bSet, mem_sdiff, trC_cNg]
  exact and_congr_right fun hx => not_congr ⟨fun h => mem_bSet.2 ⟨hx, h⟩, fun h => (mem_bSet.1 h).2⟩

/-! ### Equivalence of codes and closed inner models -/

/-- **Definition 1.47** (`def:1.47`), the relation `w ∼_∞ v` on the class `B_∞` of the `∞`-Borel
codes: `A_w = A_v`. The class `B_∞` is `IsBC`. -/
def SimB (w v : V) : Prop := IsBC w ∧ IsBC v ∧ bSet w = bSet v

@[defn] protected theorem DP.simB {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => SimB (f c) (g c) := by unfold Woodin2019.SimB; prove_def

@[defnu] protected theorem UP.simB {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UP fun A c => SimB (f A c) (g A c) := by unfold Woodin2019.SimB; prove_up

/-- **Definition 1.49** (`def:1.49`). The inner model `N` of ZFC is **`(∼_∞)`-closed** if
`{(w₁, w₂) ∈ B_∞ × B_∞ | w₁ ∼_∞ w₂} ∩ V_α ∩ N ∈ N` for all ordinals `α`. -/
def IsSimClosed (N : V → Prop) : Prop :=
  ∀ α, IsOrd α → N (sep (Vs α) fun p => N p ∧ ∃ w v, p = opair w v ∧ SimB w v)

/-! ### Codes for subsets of finite powers -/

/-- The product space `(ω^ω)^k`: the set of the functions from `k` to `ω^ω`. -/
noncomputable def RlPow (k : V) : V := funcs k (Rl V)

/-- The atom `s : k → ω^{<ω}` is true at the point `x` of `(ω^ω)^k`: `s_i ⊆ x_i` for all `i < k`. -/
def BoxAt (k s x : V) : Prop := ∀ i, i ∈ k → app s i ⊆ app x i

/-- **Definition 1.53(1)** (`def:1.53`). The class `B_∞^(k)` of the `∞`-Borel codes for subsets of
`(ω^ω)^k`. The atoms are the sequences `s : k → ω^{<ω}`, which stand for the basic open sets
`{x | s_i ⊆ x_i for all i < k}`. -/
def IsBCk (k w : V) : Prop := IsCodeOn (funcs k (FinSeq omega)) w

/-- The interpretation `A_w ⊆ (ω^ω)^k` of a code `w ∈ B_∞^(k)`. -/
noncomputable def bSetk (k w : V) : V :=
  sep (RlPow k) fun x => TrC (sep (funcs k (FinSeq omega)) fun s => BoxAt k s x) w

/-- **Definition 1.53(2)** (`def:1.53`). The relation `w ∼_∞^(k) v` on `B_∞^(k)`: `A_w = A_v`. -/
def SimBk (k w v : V) : Prop := IsBCk k w ∧ IsBCk k v ∧ bSetk k w = bSetk k v

section Def

variable {f g h : (Fin n → V) → V} {f' g' h' : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.rlPow (hf : DT f) : DT fun c => RlPow (f c) := by
  unfold Woodin2019.RlPow; prove_def

@[defnu] protected theorem UT.rlPow (hf : UT f') : UT fun A c => RlPow (f' A c) := by
  unfold Woodin2019.RlPow; prove_up

@[defn] protected theorem DP.boxAt (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => BoxAt (f c) (g c) (h c) := by unfold Woodin2019.BoxAt; prove_def

@[defnu] protected theorem UP.boxAt (hf : UT f') (hg : UT g') (hh : UT h') :
    UP fun A c => BoxAt (f' A c) (g' A c) (h' A c) := by unfold Woodin2019.BoxAt; prove_up

@[defn] protected theorem DP.isBCk (hf : DT f) (hg : DT g) : DP fun c => IsBCk (f c) (g c) := by
  unfold Woodin2019.IsBCk; prove_def

@[defnu] protected theorem UP.isBCk (hf : UT f') (hg : UT g') :
    UP fun A c => IsBCk (f' A c) (g' A c) := by unfold Woodin2019.IsBCk; prove_up

@[defn] protected theorem DT.bSetk (hf : DT f) (hg : DT g) : DT fun c => bSetk (f c) (g c) := by
  unfold Woodin2019.bSetk; prove_def

@[defnu] protected theorem UT.bSetk (hf : UT f') (hg : UT g') :
    UT fun A c => bSetk (f' A c) (g' A c) := by unfold Woodin2019.bSetk; prove_up

@[defn] protected theorem DP.simBk (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => SimBk (f c) (g c) (h c) := by unfold Woodin2019.SimBk; prove_def

@[defnu] protected theorem UP.simBk (hf : UT f') (hg : UT g') (hh : UT h') :
    UP fun A c => SimBk (f' A c) (g' A c) (h' A c) := by unfold Woodin2019.SimBk; prove_up

end Def

/-- **Definition 1.53(3)** (`def:1.53`). The inner model `N` of ZFC is **`(∼_∞^(k))`-closed** if
`{(w₁, w₂) ∈ B_∞^(k) × B_∞^(k) | w₁ ∼_∞^(k) w₂} ∩ V_α ∩ N ∈ N` for all ordinals `α`. -/
def IsSimClosedK (N : V → Prop) (k : V) : Prop :=
  ∀ α, IsOrd α → N (sep (Vs α) fun p => N p ∧ ∃ w v, p = opair w v ∧ SimBk k w v)

/-- **Definition 1.55** (`def:1.55`). The inner model `N` of ZFC is **strongly `(∼_∞)`-closed** if
it is `(∼_∞)`-closed and for all `w ∈ B_∞^(2) ∩ N` there is `u ∈ B_∞^(1) ∩ N` with
`A_u = {x ∈ ω^ω | (x, y) ∈ A_w for some y ∈ ω^ω}`. Here `B_∞^(1)` is `B_∞`. -/
def IsStrongSimClosed (N : V → Prop) : Prop :=
  IsSimClosed N ∧ ∀ w, N w → IsBCk (num 2) w → ∃ u, N u ∧ IsBC u ∧
    bSet u = sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ sq ![x, y] ∈ bSetk (num 2) w

theorem mem_bSetk {k x : V} : x ∈ bSetk k w ↔
    x ∈ RlPow k ∧ TrC (sep (funcs k (FinSeq omega)) fun s => BoxAt k s x) w :=
  mem_sep (by prove_def)

/-! ### Finite Boolean combinations of codes -/

/-- The code `(1, ⟨a, b⟩)` of the union of the sets with the codes `a` and `b`. -/
noncomputable def orC (a b : V) : V := cUn (upair (opair ∅ a) (opair (succ ∅) b))

/-- A code of the intersection of the sets with the codes `a` and `b`. -/
noncomputable def andC (a b : V) : V := cNg (orC (cNg a) (cNg b))

/-- A code of the symmetric difference of the sets with the codes `a` and `b`. -/
noncomputable def sdC (a b : V) : V := orC (andC a (cNg b)) (andC (cNg a) b)

section Def

variable {f g : (Fin n → V) → V} {f' g' : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.orC (hf : DT f) (hg : DT g) : DT fun c => orC (f c) (g c) := by
  unfold Woodin2019.orC; prove_def

@[defnu] protected theorem UT.orC (hf : UT f') (hg : UT g') :
    UT fun A c => orC (f' A c) (g' A c) := by unfold Woodin2019.orC; prove_up

@[defn] protected theorem DT.andC (hf : DT f) (hg : DT g) : DT fun c => andC (f c) (g c) := by
  unfold Woodin2019.andC; prove_def

@[defnu] protected theorem UT.andC (hf : UT f') (hg : UT g') :
    UT fun A c => andC (f' A c) (g' A c) := by unfold Woodin2019.andC; prove_up

@[defn] protected theorem DT.sdC (hf : DT f) (hg : DT g) : DT fun c => sdC (f c) (g c) := by
  unfold Woodin2019.sdC; prove_def

@[defnu] protected theorem UT.sdC (hf : UT f') (hg : UT g') :
    UT fun A c => sdC (f' A c) (g' A c) := by unfold Woodin2019.sdC; prove_up

end Def

theorem ib_isFn_two (a b : V) :
    IsFn (upair (opair ∅ a) (opair (succ ∅) b)) (succ (succ ∅)) ∧
      app (upair (opair ∅ a) (opair (succ ∅) b)) ∅ = a ∧
      app (upair (opair ∅ a) (opair (succ ∅) b)) (succ ∅) = b := by
  have h1 : IsFunc (upair (opair ∅ a) (opair (succ ∅) b)) (succ (succ ∅)) (upair a b) := by
    refine ⟨fun p hp => ?_, fun i hi => ?_⟩
    · rcases mem_upair.1 hp with rfl | rfl <;> simp [opair_mem_prod, mem_succ]
    · have h0 : (∅ : V) ≠ succ ∅ := fun h => succ_ne_empty _ h.symm
      rcases mem_succ.1 hi with hi | rfl
      · have hi : i = ∅ := by simpa [mem_succ] using hi
        subst hi
        exact ⟨a, by simp, fun y hy => by simpa [h0] using hy⟩
      · exact ⟨b, by simp, fun y hy => by simpa [h0.symm] using hy⟩
  refine ⟨h1.isFn, ?_, ?_⟩
  · exact (h1.opair_mem_iff (by simp [mem_succ])).1 (by simp) |>.symm
  · exact (h1.opair_mem_iff (by simp [mem_succ])).1 (by simp) |>.symm

theorem isCodeOn_orC {a b : V} : IsCodeOn T (orC a b) ↔ IsCodeOn T a ∧ IsCodeOn T b := by
  obtain ⟨h1, h2, h3⟩ := ib_isFn_two a b
  rw [orC, isCodeOn_cUn]
  constructor
  · rintro ⟨η, -, -, h4, h5⟩
    obtain rfl : η = succ (succ ∅) := h4.dom_eq.symm.trans h1.dom_eq
    exact ⟨h2 ▸ h5 ∅ (by simp [mem_succ]), h3 ▸ h5 (succ ∅) (by simp [mem_succ])⟩
  · rintro ⟨h4, h5⟩
    refine ⟨_, isOrd_empty.succ.succ, succ_ne_empty _, h1, fun i hi => ?_⟩
    rcases mem_succ.1 hi with hi | rfl
    · have hi : i = ∅ := by simpa [mem_succ] using hi
      rwa [hi, h2]
    · rwa [h3]

@[simp] theorem trC_orC {a b : V} : TrC E (orC a b) ↔ TrC E a ∨ TrC E b := by
  obtain ⟨h1, h2, h3⟩ := ib_isFn_two a b
  rw [orC, trC_cUn h1]
  constructor
  · rintro ⟨i, hi, h⟩
    rcases mem_succ.1 hi with hi | rfl
    · have hi : i = ∅ := by simpa [mem_succ] using hi
      exact .inl (by rwa [hi, h2] at h)
    · exact .inr (by rwa [h3] at h)
  · rintro (h | h)
    · exact ⟨∅, by simp [mem_succ], by rwa [h2]⟩
    · exact ⟨succ ∅, by simp [mem_succ], by rwa [h3]⟩

theorem isCodeOn_andC {a b : V} : IsCodeOn T (andC a b) ↔ IsCodeOn T a ∧ IsCodeOn T b := by
  rw [andC, isCodeOn_cNg, isCodeOn_orC, isCodeOn_cNg, isCodeOn_cNg]

@[simp] theorem trC_andC {a b : V} : TrC E (andC a b) ↔ TrC E a ∧ TrC E b := by
  rw [andC, trC_cNg, trC_orC, trC_cNg, trC_cNg]; tauto

theorem isCodeOn_sdC {a b : V} : IsCodeOn T (sdC a b) ↔ IsCodeOn T a ∧ IsCodeOn T b := by
  rw [sdC, isCodeOn_orC, isCodeOn_andC, isCodeOn_andC, isCodeOn_cNg, isCodeOn_cNg]; tauto

@[simp] theorem trC_sdC {a b : V} : TrC E (sdC a b) ↔ ¬ (TrC E a ↔ TrC E b) := by
  rw [sdC, trC_orC, trC_andC, trC_andC, trC_cNg, trC_cNg]; tauto

theorem mem_bSet_sdC {a b x : V} (hx : x ∈ Rl V) :
    x ∈ bSet (sdC a b) ↔ ¬ (x ∈ bSet a ↔ x ∈ bSet b) := by
  simp only [mem_bSet, hx, true_and, trC_sdC]

/-- Two codes are equivalent exactly if the code of the symmetric difference has the value `∅`. -/
theorem bSet_sdC_eq_empty {a b : V} : bSet (sdC a b) = ∅ ↔ bSet a = bSet b := by
  constructor
  · refine fun h => SetModel.ext fun x => ?_
    by_cases hx : x ∈ Rl V
    · have h1 := (mem_bSet_sdC (a := a) (b := b) hx).not.1 (h ▸ notMem_empty x)
      exact not_not.1 h1
    · exact iff_of_false (fun h => hx (bSet_subset _ h)) fun h => hx (bSet_subset _ h)
  · refine fun h => SetModel.ext fun x => iff_of_false (fun hx => ?_) (notMem_empty x)
    exact (mem_bSet_sdC (bSet_subset _ hx)).1 hx (by rw [h])

/-! ### Absoluteness -/

section Absolute

variable {W : Type u} {U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

include e

@[simp] theorem map_cAt (x : W) : e (cAt x) = cAt (e x) := by simp [cAt]

@[simp] theorem map_cUn (x : W) : e (cUn x) = cUn (e x) := by simp [cUn]

@[simp] theorem map_cNg (x : W) : e (cNg x) = cNg (e x) := by simp [cNg]

@[simp] theorem map_sdC (x y : W) : e (sdC x y) = sdC (e x) (e y) := by
  simp [sdC, andC, orC]

theorem ib_eq_cAt {w : W} {s : U} : e w = cAt s ↔ ∃ s', w = cAt s' ∧ s = e s' := by
  constructor
  · intro h
    rw [cAt, ← e.map_empty] at h
    obtain ⟨b, h1, h2⟩ := e.eq_opair h
    exact ⟨b, h1, h2⟩
  · rintro ⟨s', rfl, rfl⟩; simp

theorem ib_eq_cUn {w : W} {s : U} : e w = cUn s ↔ ∃ s', w = cUn s' ∧ s = e s' := by
  constructor
  · intro h
    rw [cUn, ← e.map_empty, ← e.map_succ] at h
    obtain ⟨b, h1, h2⟩ := e.eq_opair h
    exact ⟨b, h1, h2⟩
  · rintro ⟨s', rfl, rfl⟩; simp

theorem ib_eq_cNg {w : W} {s : U} : e w = cNg s ↔ ∃ s', w = cNg s' ∧ s = e s' := by
  constructor
  · intro h
    rw [cNg, ← e.map_empty, ← e.map_succ, ← e.map_succ] at h
    obtain ⟨b, h1, h2⟩ := e.eq_opair h
    exact ⟨b, h1, h2⟩
  · rintro ⟨s', rfl, rfl⟩; simp

theorem map_codeV (T w : W) : e (codeV T w) = codeV (e T) (e w) := by
  classical
  refine e.map_recT (fun x g => ?_) w
  have h1 : ((∃ s, s ∈ e T ∧ e x = cAt s) ∨ (∃ f η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ e x = cUn f ∧
      ∀ α, α ∈ η → app (e g) (app f α) ≠ ∅) ∨ (∃ v, e x = cNg v ∧ app (e g) v ≠ ∅)) ↔
      ((∃ s, s ∈ T ∧ x = cAt s) ∨ (∃ f η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ x = cUn f ∧
      ∀ α, α ∈ η → app g (app f α) ≠ ∅) ∨ (∃ v, x = cNg v ∧ app g v ≠ ∅)) := by
    refine or_congr ?_ (or_congr ?_ ?_)
    · constructor
      · rintro ⟨s, hs, h⟩
        obtain ⟨s', rfl, rfl⟩ := (ib_eq_cAt e).1 h
        exact ⟨s', e.mem_iff.1 hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨e s, e.mem_iff.2 hs, map_cAt e s⟩
    · constructor
      · rintro ⟨f, η, h1, h2, h3, h4, h5⟩
        obtain ⟨f', rfl, rfl⟩ := (ib_eq_cUn e).1 h4
        obtain rfl : η = e (dom f') := by rw [e.map_dom]; exact h3.dom_eq.symm
        refine ⟨f', _, e.isOrd_iff.1 h1, fun h => h2 (by rw [h, e.map_empty]), e.isFn_iff.1 h3, rfl,
          fun α hα h => h5 (e α) (e.mem_iff.2 hα) ?_⟩
        rw [← e.map_app, ← e.map_app, h, e.map_empty]
      · rintro ⟨f, η, h1, h2, h3, rfl, h5⟩
        refine ⟨e f, e η, e.isOrd_iff.2 h1, fun h => h2 (e.inj (by rw [h, e.map_empty])),
          e.isFn_iff.2 h3, map_cUn e f, e.forall_mem.2 fun α hα h => h5 α hα (e.inj ?_)⟩
        rwa [e.map_app, e.map_app, e.map_empty]
    · constructor
      · rintro ⟨v, h1, h2⟩
        obtain ⟨v', rfl, rfl⟩ := (ib_eq_cNg e).1 h1
        exact ⟨v', rfl, fun h => h2 (by rw [← e.map_app, h, e.map_empty])⟩
      · rintro ⟨v, rfl, h2⟩
        exact ⟨e v, map_cNg e v, fun h => h2 (e.inj (by rwa [e.map_app, e.map_empty]))⟩
  by_cases h : (∃ s, s ∈ T ∧ x = cAt s) ∨ (∃ f η, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ x = cUn f ∧
      ∀ α, α ∈ η → app g (app f α) ≠ ∅) ∨ (∃ v, x = cNg v ∧ app g v ≠ ∅)
  · rw [ite_eq_left h, ite_eq_left (h1.2 h)]; simp
  · rw [ite_eq_right h, ite_eq_right (mt h1.1 h)]; simp

theorem map_truV (E w : W) : e (truV E w) = truV (e E) (e w) := by
  classical
  refine e.map_recT (fun x g => ?_) w
  have h1 : ((∃ s, s ∈ e E ∧ e x = cAt s) ∨ (∃ f α, e x = cUn f ∧ α ∈ dom f ∧
      app (e g) (app f α) ≠ ∅) ∨ (∃ v, e x = cNg v ∧ app (e g) v = ∅)) ↔
      ((∃ s, s ∈ E ∧ x = cAt s) ∨ (∃ f α, x = cUn f ∧ α ∈ dom f ∧
      app g (app f α) ≠ ∅) ∨ (∃ v, x = cNg v ∧ app g v = ∅)) := by
    refine or_congr ?_ (or_congr ?_ ?_)
    · constructor
      · rintro ⟨s, hs, h⟩
        obtain ⟨s', rfl, rfl⟩ := (ib_eq_cAt e).1 h
        exact ⟨s', e.mem_iff.1 hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨e s, e.mem_iff.2 hs, map_cAt e s⟩
    · constructor
      · rintro ⟨f, α, h1, h2, h3⟩
        obtain ⟨f', rfl, rfl⟩ := (ib_eq_cUn e).1 h1
        rw [← e.map_dom] at h2
        obtain ⟨α, hα, rfl⟩ := e.mem_map.1 h2
        exact ⟨f', α, rfl, hα, fun h => h3 (by rw [← e.map_app, ← e.map_app, h, e.map_empty])⟩
      · rintro ⟨f, α, rfl, h2, h3⟩
        refine ⟨e f, e α, map_cUn e f, by rw [← e.map_dom]; exact e.mem_iff.2 h2, fun h => h3 ?_⟩
        exact e.inj (by rwa [e.map_app, e.map_app, e.map_empty])
    · constructor
      · rintro ⟨v, h1, h2⟩
        obtain ⟨v', rfl, rfl⟩ := (ib_eq_cNg e).1 h1
        exact ⟨v', rfl, e.inj (by rwa [e.map_app, e.map_empty])⟩
      · rintro ⟨v, rfl, h2⟩
        exact ⟨e v, map_cNg e v, by rw [← e.map_app, h2, e.map_empty]⟩
  by_cases h : (∃ s, s ∈ E ∧ x = cAt s) ∨ (∃ f α, x = cUn f ∧ α ∈ dom f ∧
      app g (app f α) ≠ ∅) ∨ (∃ v, x = cNg v ∧ app g v = ∅)
  · rw [ite_eq_left h, ite_eq_left (h1.2 h)]; simp
  · rw [ite_eq_right h, ite_eq_right (mt h1.1 h)]; simp

/-- The notion of a code is absolute. -/
theorem isCodeOn_emb {T w : W} : IsCodeOn (e T) (e w) ↔ IsCodeOn T w := by
  rw [IsCodeOn, IsCodeOn, ← map_codeV, ← e.map_empty, Ne, e.eq_iff]

/-- The truth of a code is absolute. -/
theorem trC_emb {E w : W} : TrC (e E) (e w) ↔ TrC E w := by
  rw [TrC, TrC, ← map_truV, ← e.map_empty, Ne, e.eq_iff]

theorem isBC_emb {w : W} : IsBC (e w) ↔ IsBC w := by
  rw [IsBC, IsBC, ← isCodeOn_emb e, e.map_FinSeq, e.map_omega]

/-- The set `A_w` in the sense of `W` is the intersection of `A_w` with `W`. -/
theorem mem_bSet_emb {x w : W} : e x ∈ bSet (e w) ↔ x ∈ bSet w := by
  have h1 : e x ∈ Rl U ↔ x ∈ Rl W := by
    rw [mem_Rl, mem_Rl, ← e.isFunc_iff, e.map_omega]
  have h2 : e (sep (FinSeq omega) fun s => s ⊆ x) = sep (FinSeq omega) fun s => s ⊆ e x := by
    rw [e.map_sep (P' := fun s => s ⊆ e x) fun s _ => by simp, e.map_FinSeq, e.map_omega]
  rw [mem_bSet, mem_bSet, ← trC_emb e, h1, h2]

end Absolute

/-! ### Singletons and wellordered unions -/

/-- A code of the set `{x}`: the intersection of the sets `[x ↾ m]` with `m < ω`. -/
noncomputable def sgC (x : V) : V := cNg (cUn (lam omega fun m => cNg (cAt (rst x m))))

@[defn] protected theorem DT.sgC {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => Woodin2019.sgC (f c) := by unfold Woodin2019.sgC; prove_def

theorem isBC_sgC {x : V} (hx : x ∈ Rl V) : IsBC (sgC x) :=
  isBC_cNg.2 (isBC_cUn.2 ⟨omega, isOrd_omega, nonempty_iff.2 ⟨_, empty_mem_omega⟩, isFn_lam _,
    fun m hm => by
      rw [app_lam hm]; exact isBC_cNg.2 (isBC_cAt.2 ((mem_Rl.1 hx).rst_mem_FinSeq hm))⟩)

theorem mem_bSet_sgC {x y : V} (hx : x ∈ Rl V) : y ∈ bSet (sgC x) ↔ y = x := by
  have h1 : ∀ m, m ∈ (omega : V) → rst x m ∈ FinSeq (omega : V) := fun m hm =>
    (mem_Rl.1 hx).rst_mem_FinSeq hm
  constructor
  · intro h
    obtain ⟨hy, h⟩ := mem_bSet.1 h
    rw [sgC, trC_cNg, trC_cUn (isFn_lam _)] at h
    have hxf := mem_Rl.1 hx
    have hyf := mem_Rl.1 hy
    refine hyf.ext hxf fun n hn => ?_
    have hsn := succ_mem_omega hn
    have h2 : rst x (succ n) ⊆ y := by
      by_contra h3
      exact h ⟨succ n, hsn, by
        rw [app_lam hsn, trC_cNg, trC_cAt, mem_sep]; exact fun h4 => h3 h4.2⟩
    have h6 := (hxf.rst (mem_omega_subset hsn)).opair_app_mem (mem_succ.2 (.inr rfl))
    rw [hxf.app_rst (mem_omega_subset hsn) (mem_succ.2 (.inr rfl))] at h6
    exact ((hyf.opair_mem_iff hn).1 (h2 _ h6)).symm
  · rintro rfl
    refine mem_bSet.2 ⟨hx, ?_⟩
    rw [sgC, trC_cNg, trC_cUn (isFn_lam _)]
    rintro ⟨m, hm, h⟩
    rw [app_lam hm, trC_cNg, trC_cAt, mem_sep] at h
    exact h ⟨h1 m hm, rst_subset⟩

/-- A nonempty subset of a wellordered set is the range of a function on an ordinal. -/
theorem ib_exists_enum_subset {R S A : V} (hR : IsWellOn R S) (hA : A ⊆ S) {a : V} (ha : a ∈ A) :
    ∃ η f, IsOrd η ∧ η ≠ ∅ ∧ IsFn f η ∧ (∀ β, β ∈ η → app f β ∈ A) ∧
      ∀ x, x ∈ A → ∃ β, β ∈ η ∧ app f β = x := by
  classical
  let g : V → V := fun β => if ∃ x, x ∈ A ∧ app (wrk R S) x = β then
    sUnion (sep A fun x => app (wrk R S) x = β) else a
  have hg : ∀ x, x ∈ A → g (app (wrk R S) x) = x := fun x hx => by
    simp only [g]
    rw [ite_eq_left ⟨x, hx, rfl⟩]
    refine SetModel.ext fun z => ?_
    rw [mem_sUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      obtain ⟨hy, h⟩ := (mem_sep).1 hy
      rwa [hR.wrk_inj (hA _ hy) (hA _ hx) h] at hz
    · exact fun hz => ⟨x, (mem_sep).2 ⟨hx, rfl⟩, hz⟩
  refine ⟨ran (wrk R S), lam (ran (wrk R S)) g, hR.isOrd_ran_wrk, ?_, isFn_lam _, ?_, ?_⟩
  · exact nonempty_iff.2 ⟨_, hR.isFunc_wrk.app_mem (hA _ ha)⟩
  · intro β hβ
    rw [app_lam hβ]
    by_cases h : ∃ x, x ∈ A ∧ app (wrk R S) x = β
    · obtain ⟨x, hx, rfl⟩ := h; rwa [hg x hx]
    · simp only [g]; rwa [ite_eq_right h]
  · intro x hx
    exact ⟨_, hR.isFunc_wrk.app_mem (hA _ hx), by
      rw [app_lam (hR.isFunc_wrk.app_mem (hA _ hx)), hg x hx]⟩

/-! ### Statements -/

/-- The union of a sequence of singletons in `ω^ω` is `∞`-Borel. -/
theorem isInftyBorel_of_enum {A η f : V} (hη : IsOrd η) (h1 : ∀ β, β ∈ η → app f β ∈ A)
    (h2 : ∀ x, x ∈ A → ∃ β, β ∈ η ∧ app f β = x) (hA : A ⊆ Rl V) : IsInftyBorel A := by
  by_cases h0 : η = ∅
  · refine ⟨cNg (cAt ∅), isBC_cNg.2 (isBC_cAt.2 (empty_mem_FinSeq _)), ?_⟩
    refine SetModel.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨β, hβ, -⟩ := h2 x h
      exact (notMem_empty _ (h0 ▸ hβ)).elim
    · rw [bSet_cNg, mem_sdiff, bSet_cAt (empty_mem_FinSeq _), mem_sep] at h
      exact (h.2 ⟨h.1, fun _ hz => (notMem_empty _ hz).elim⟩).elim
  · refine ⟨cUn (lam η fun β => sgC (app f β)), isBC_cUn.2 ⟨η, hη, h0, isFn_lam _,
      fun β hβ => by rw [app_lam hβ]; exact isBC_sgC (hA _ (h1 β hβ))⟩, ?_⟩
    refine SetModel.ext fun x => ?_
    rw [bSet_cUn (isFn_lam _), mem_sep]
    constructor
    · intro hx
      obtain ⟨β, hβ, rfl⟩ := h2 x hx
      exact ⟨hA _ hx, β, hβ, by rw [app_lam hβ, mem_bSet_sgC (hA _ hx)]⟩
    · rintro ⟨-, β, hβ, h⟩
      rw [app_lam hβ, mem_bSet_sgC (hA _ (h1 β hβ))] at h
      exact h ▸ h1 β hβ

/-- Assuming the axiom of choice, every set `A ⊆ ω^ω` is `∞`-Borel (`rem:1.46`). -/
theorem isInftyBorel_of_choice {V : Type u} [L.Structure V] [IsZFC V] {A : V} (hA : A ⊆ Rl V) :
    IsInftyBorel A := by
  obtain ⟨α, f, hα, hf, rfl, -⟩ := exists_ordinal_enum A
  refine isInftyBorel_of_enum hα (fun β hβ => mem_ran.2 ⟨β, hf.opair_app_mem hβ⟩)
    (fun x hx => ?_) hA
  obtain ⟨β, h⟩ := mem_ran.1 hx
  have hβ := (opair_mem_prod.1 (hf.1 _ h)).1
  exact ⟨β, hβ, ((hf.opair_mem_iff hβ).1 h).symm⟩

/-- **Remark 1.46** (`rem:1.46`), first claim: if `ω^ω` can be wellordered, then every set
`A ⊆ ω^ω` is `∞`-Borel. -/
theorem remark1_46 {R A : V} (hR : IsWellOn R (Rl V)) (hA : A ⊆ Rl V) : IsInftyBorel A := by
  by_cases h0 : ∃ a, a ∈ A
  · obtain ⟨a, ha⟩ := h0
    obtain ⟨η, f, hη, -, -, h1, h2⟩ := ib_exists_enum_subset hR hA ha
    exact isInftyBorel_of_enum hη h1 h2 hA
  · exact isInftyBorel_of_enum (f := ∅) isOrd_empty (fun β hβ => (notMem_empty _ hβ).elim)
      (fun x hx => (h0 ⟨x, hx⟩).elim) hA

variable {N : V → Prop}

/-- The class of the sets that are hereditarily ordinal definable from `P` is `(∼_∞)`-closed. -/
theorem isSimClosed_HD (P : V) : IsSimClosed (HD P) := fun α hα => by
  have h1 : IsOD P (sep (Vs α) fun p => ∃ w v, p = opair w v ∧ SimB w v) :=
    IsOD.op₁ (F := fun _ α => sep (Vs α) fun p => ∃ w v, p = opair w v ∧ SimB w v) (by prove_up)
      (.ord hα)
  have h2 := HD.sep h1
  rwa [show sep (sep (Vs α) fun p => ∃ w v, p = opair w v ∧ SimB w v) (HD P) =
    sep (Vs α) fun p => HD P p ∧ ∃ w v, p = opair w v ∧ SimB w v from SetModel.ext fun p => by
      rw [mem_sep, mem_sep, mem_sep]; tauto] at h2

/-- **Lemma 1.50** (`lem:1.50`). HOD is `(∼_∞)`-closed. -/
theorem lemma1_50 : IsSimClosed (HD (∅ : V)) := isSimClosed_HD ∅

/-- **Lemma 1.51** (`lem:1.51`). An inner model `N` of ZFC is `(∼_∞)`-closed if and only if
`{w ∈ B_∞ | A_w ≠ ∅} ∩ V_α ∩ N ∈ N` for all ordinals `α`. -/
theorem lemma1_51 (hN : IsInnerModel N) : IsSimClosed N ↔
    ∀ α, IsOrd α → N (sep (Vs α) fun w => N w ∧ IsBC w ∧ bSet w ≠ ∅) := by
  have := hN.zfc
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hbc : ∀ w : classSub N, IsBC (w : V) ↔ IsBC w := fun w => isBC_emb hN.emb
  constructor
  · -- the pairs `(w, c)`, where `c` is a code of the empty set
    intro h α hα
    obtain ⟨l, hl, hαl, -⟩ := exists_add_omega hα
    let c : V := cNg (cAt ∅)
    have hcN : N c := hN.opair (hN.ord _ isOrd_empty.succ.succ) (hN.opair hN.empty hN.empty)
    have hcB : IsBC c := isBC_cNg.2 (isBC_cAt.2 (empty_mem_FinSeq _))
    have hc0 : bSet c = ∅ := by
      refine SetModel.ext fun x => iff_of_false (fun hx => ?_) (notMem_empty x)
      rw [bSet_cNg, mem_sdiff, bSet_cAt (empty_mem_FinSeq _), mem_sep] at hx
      exact hx.2 ⟨hx.1, fun _ h => (notMem_empty _ h).elim⟩
    have h0 : ∀ {i : V}, i ∈ (omega : V) → i ∈ Vs l := fun hi =>
      ord_mem_Vs hl (omega_subset_of_isLim hl _ hi)
    have hcl : c ∈ Vs l := opair_mem_Vs hl (h0 (succ_mem_omega (succ_mem_omega empty_mem_omega)))
      (opair_mem_Vs hl (h0 empty_mem_omega) (h0 empty_mem_omega))
    let S : V := sep (Vs l) fun p => N p ∧ ∃ w v, p = opair w v ∧ SimB w v
    have hS : N S := h l hl.1
    have h1 : sep (Vs α) (fun w => N w ∧ IsBC w ∧ bSet w ≠ ∅) =
        sep (sep (Vs α) N) fun w => IsBC w ∧ opair w c ∉ S := by
      refine SetModel.ext fun w => ?_
      rw [mem_sep, mem_sep, mem_sep, and_assoc]
      refine and_congr_right fun hw => and_congr_right fun hwN => and_congr_right fun hwB =>
        not_congr ?_
      rw [mem_sep]
      constructor
      · exact fun h2 => ⟨opair_mem_Vs hl (Vs_mono hα hl.1 (hl.1.1 α hαl) _ hw) hcl,
          hN.opair hwN hcN, w, c, rfl, hwB, hcB, h2.trans hc0.symm⟩
      · rintro ⟨-, -, w', c', h2, -, -, h3⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
        exact h3.trans hc0
    rw [h1]
    refine hN.sep_mem (hN.Vs_mem hα) ?_
    refine (by prove_def : DP fun d : Fin 1 → classSub N =>
      IsBC (d 0) ∧ opair (d 0) ⟨c, hcN⟩ ∉ (⟨S, hS⟩ : classSub N)).congr fun d => ?_
    rw [hbc, ← hN.emb.mem_iff, hN.emb.map_opair]; rfl
  · -- the code of the symmetric difference
    intro h α hα
    obtain ⟨l, hl, hαl, -⟩ := exists_add_omega hα
    let S : V := sep (Vs l) fun w => N w ∧ IsBC w ∧ bSet w ≠ ∅
    have hS : N S := h l hl.1
    have h0 : ∀ {i : V}, i ∈ (omega : V) → i ∈ Vs l := fun hi =>
      ord_mem_Vs hl (omega_subset_of_isLim hl _ hi)
    have hor : ∀ {a b : V}, a ∈ Vs l → b ∈ Vs l → orC a b ∈ Vs l := fun ha hb =>
      opair_mem_Vs hl (h0 (succ_mem_omega empty_mem_omega)) (upair_mem_Vs hl
        (opair_mem_Vs hl (h0 empty_mem_omega) ha)
        (opair_mem_Vs hl (h0 (succ_mem_omega empty_mem_omega)) hb))
    have hng : ∀ {a : V}, a ∈ Vs l → cNg a ∈ Vs l := fun ha =>
      opair_mem_Vs hl (h0 (succ_mem_omega (succ_mem_omega empty_mem_omega))) ha
    have hsd : ∀ {a b : V}, a ∈ Vs l → b ∈ Vs l → sdC a b ∈ Vs l := fun ha hb =>
      hor (hng (hor (hng ha) (hng (hng hb)))) (hng (hor (hng (hng ha)) (hng hb)))
    have h1 : sep (Vs α) (fun p => N p ∧ ∃ w v, p = opair w v ∧ SimB w v) =
        sep (sep (Vs α) N) fun p => ∃ w v, p = opair w v ∧ IsBC w ∧ IsBC v ∧ sdC w v ∉ S := by
      refine SetModel.ext fun p => ?_
      rw [mem_sep, mem_sep, mem_sep, and_assoc]
      refine and_congr_right fun hp => and_congr_right fun hpN => exists_congr fun w =>
        exists_congr fun v => and_congr_right fun hpe => and_congr_right fun hw =>
          and_congr_right fun hv => ?_
      subst hpe
      have h2 := isTrans_Vs hα _ hp
      have hwv := hN.of_opair hpN
      have h3 : w ∈ Vs l ∧ v ∈ Vs l := by
        have h4 : upair w v ∈ Vs α := h2 _ (mem_upair.2 (.inr rfl))
        have h5 := Vs_mono hα hl.1 (hl.1.1 α hαl)
        exact ⟨h5 _ (isTrans_Vs hα _ h4 _ (by simp)), h5 _ (isTrans_Vs hα _ h4 _ (by simp))⟩
      have h4 : N (sdC w v) := (map_sdC hN.emb ⟨w, hwv.1⟩ ⟨v, hwv.2⟩) ▸ Subtype.property _
      rw [mem_sep, ← bSet_sdC_eq_empty]
      constructor
      · exact fun h5 h6 => h6.2.2.2 h5
      · exact fun h5 => by_contra fun h6 => h5 ⟨hsd h3.1 h3.2, h4, isCodeOn_sdC.2 ⟨hw, hv⟩, h6⟩
    rw [h1]
    refine hN.sep_mem (hN.Vs_mem hα) ?_
    refine (by prove_def : DP fun d : Fin 1 → classSub N => ∃ w v, d 0 = opair w v ∧ IsBC w ∧
      IsBC v ∧ sdC w v ∉ (⟨S, hS⟩ : classSub N)).congr fun d => ?_
    refine Iff.symm ⟨?_, ?_⟩
    · rintro ⟨w, v, h2, h3, h4, h5⟩
      refine ⟨w, v, by rw [h2]; exact hN.emb.map_opair w v, (hbc w).2 h3, (hbc v).2 h4, ?_⟩
      have h6 : sdC (w : V) (v : V) = hN.emb (sdC w v) := (map_sdC hN.emb w v).symm
      rw [h6]; exact fun h7 => h5 (hN.emb.mem_iff.1 h7)
    · rintro ⟨w, v, h2, h3, h4, h5⟩
      have hwv : N w ∧ N v := hN.of_opair (h2 ▸ (d 0).property)
      obtain ⟨w, rfl⟩ : ∃ w' : classSub N, (w' : V) = w := ⟨⟨w, hwv.1⟩, rfl⟩
      obtain ⟨v, rfl⟩ : ∃ v' : classSub N, (v' : V) = v := ⟨⟨v, hwv.2⟩, rfl⟩
      refine ⟨w, v, hN.emb.inj (h2.trans (hN.emb.map_opair w v).symm), (hbc w).1 h3, (hbc v).1 h4,
        fun h7 => h5 ?_⟩
      have h6 : sdC (w : V) (v : V) = hN.emb (sdC w v) := (map_sdC hN.emb w v).symm
      rw [h6]; exact hN.emb.mem_iff.2 h7

end Woodin2019
