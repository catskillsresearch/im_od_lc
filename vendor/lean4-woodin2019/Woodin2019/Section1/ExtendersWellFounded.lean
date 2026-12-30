module

public import Woodin2019.Basic.ClassCollapse
public import Woodin2019.Section1.ExtendersLos
public import SetModel.Embeddings.SetEmbeddings
public import SetModel.SetTheory.Skolem

/-!
# The ultrapower of the universe by an extender that preserves well-founded relations (Section 1.4)

Let `π` be a map on the elements and the subsets of `V_γ`, for a limit ordinal `γ > ω`, that preserves the
bounded formulas with the parameter `V_γ`. The sets `{X ⊆ V_γ | a ∈ π(X)}`, for `a ∈ π(V_γ)`, form an extender.
If `π` sends the well-founded relations on `V_γ` to well-founded relations, then the ultrapower of the
universe by this extender is well-founded.

* `IsExtMap π γ`: the assumptions on `π`.
* `IsLarge π γ P a`: the property `P` has measure one for the ultrafilter of `a`.
* `IsExtMap.isRepSys`: the relations `(f, a) = (g, b)` and `(f, a) ∈ (g, b)` modulo the extender
  satisfy the assumptions of the collapse theorem.
* `IsExtMap.isUltSys`: the collapse is the limit of the directed system of the ultrapowers of the universe by
  the ultrafilters, so Łoś's theorem holds for it.
* `IsExtMap.exists_isEmbedding`: there is an elementary embedding `j : V → M` in a transitive class `M`
  with `π(V_γ) ⊆ M`, `j(x) = π(x)` for all `x ∈ V_γ`, `j(X) ∩ π(V_γ) = π(X)` for all `X ⊆ V_γ`, and `M
  = {j(f)(a) | a ∈ π(V_γ)}`.
* `IsWFExt π γ T N`: the case of an elementary embedding `π : T → N` of transitive sets, where all subsets of
  `V_γ` belong to `T`. The set `N` need not be a level of the universe, and it need not contain the countable
  sequences of its elements.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {π γ T N : V}

/-- The set `R` of pairs is a well-founded relation on `S`: every nonempty subset of `S` has an
`R`-minimal element. -/
def IsWFOn {V : Type u} [L.Structure V] [IsZF V] (R S : V) : Prop := ∀ B, B ⊆ S → (∃ x, x ∈ B) →
  ∃ x, x ∈ B ∧ ∀ y, y ∈ B → opair y x ∉ R

@[defn] protected theorem DP.isWFOn {V : Type u} [L.Structure V] [IsZF V] {f g : (Fin n → V) → V}
    (hf : DT f) (hg : DT g) : DP fun c => IsWFOn (f c) (g c) := by unfold IsWFOn; prove_def

/-- The property `P` holds for almost all elements of `V_γ`, for the ultrafilter of `a`. -/
def IsLarge (π γ : V) (P : V → Prop) (a : V) : Prop := a ∈ app π (sep (Vs γ) P)

@[defn] protected theorem DP.isLarge {f g h : (Fin n → V) → V} {P : (Fin n → V) → V → Prop}
    (hf : DT f) (hg : DT g) (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n)))
    (hh : DT h) : DP fun c => IsLarge (f c) (g c) (P c) (h c) :=
  DP.mem hh (DT.app hf (DT.sep (DT.Vs hg) hP))

/-- The relation `P` holds for almost all pairs, for the ultrafilter of the pair `(a, b)`. -/
def IsLarge₂ (π γ : V) (P : V → V → Prop) (a b : V) : Prop :=
  IsLarge π γ (fun c => P (pfst c) (psnd c)) (opair a b)

/-- The relation `P` holds for almost all triples, for the ultrafilter of the triple `(a, b, d)`. -/
def IsLarge₃ (π γ : V) (P : V → V → V → Prop) (a b d : V) : Prop :=
  IsLarge π γ (fun c => P (pfst c) (pfst (psnd c)) (psnd (psnd c))) (opair a (opair b d))

/-- The elements that the pairs `p = (f, a)` and `q = (g, b)` represent are equal. -/
def ExtEq (π γ p q : V) : Prop :=
  IsLarge₂ π γ (fun x y => app (pfst p) x = app (pfst q) y) (psnd p) (psnd q)

/-- The element that `p = (f, a)` represents belongs to the element that `q = (g, b)` represents. -/
def ExtMem (π γ p q : V) : Prop :=
  IsLarge₂ π γ (fun x y => app (pfst p) x ∈ app (pfst q) y) (psnd p) (psnd q)

@[defn] protected theorem DP.extEq {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => ExtEq (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold ExtEq IsLarge₂; prove_def

@[defn] protected theorem DP.extMem {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => ExtMem (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold ExtMem IsLarge₂; prove_def

theorem lc_sep_sub (S : V) {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)) : sep S P ⊆ S :=
  fun _ hs => ((mem_sep hP).1 hs).1

theorem app_eq_empty_of_notMem {f S x : V} (hf : IsFn f S) (hx : x ∉ S) : app f x = ∅ :=
  eq_empty_iff.2 fun z hz => by
    obtain ⟨y, hy, -⟩ := mem_app.1 hz
    exact hx (opair_mem_prod.1 (hf.1 _ hy)).1

/-- The map `π` on the elements and the subsets of `V_γ`, for a limit ordinal `γ > ω`, preserves the properties
that are given by bounded formulas with the parameter `V_γ`, and it sends the well-founded relations on `V_γ` to
well-founded relations. -/
structure IsExtMap (π γ : V) : Prop where
  lim : IsLim γ
  omega_mem : omega ∈ γ
  /-- A property of subsets of `V_γ` that is given by a bounded formula is preserved by `π`. -/
  transfer : ∀ {P : ∀ A : ZModel.{u}, A → A → A → A → Prop},
    (D0 fun A (c : Fin 4 → A) => P A (c 0) (c 1) (c 2) (c 3)) → ∀ {X Y Z : V}, X ⊆ Vs γ → Y ⊆ Vs γ →
      Z ⊆ Vs γ → P ⟨V⟩ (Vs γ) X Y Z → P ⟨V⟩ (app π (Vs γ)) (app π X) (app π Y) (app π Z)
  wf : ∀ R, R ⊆ Vs γ → IsWFOn R (Vs γ) → IsWFOn (app π R) (app π (Vs γ))

namespace IsExtMap

variable (h : IsExtMap π γ)

include h

theorem map_subset {X Y : V} (hY : Y ⊆ Vs γ) (hXY : X ⊆ Y) : app π X ⊆ app π Y :=
  h.transfer (P := fun _ _ X Y _ => ∀ x, x ∈ X → x ∈ Y) (by prove_d0) (Subset.trans hXY hY) hY
    (Subset.refl _) hXY

theorem trans_map : IsTrans (app π (Vs γ)) :=
  h.transfer (P := fun _ S _ _ _ => ∀ x, x ∈ S → ∀ y, y ∈ x → y ∈ S) (by prove_d0) (Subset.refl _)
    (Subset.refl _) (Subset.refl _) (isTrans_Vs h.lim.1)

theorem map_mem {x : V} (hx : x ∈ Vs γ) : app π x ∈ app π (Vs γ) :=
  h.transfer (P := fun _ S X _ _ => X ∈ S) (by prove_d0) (isTrans_Vs h.lim.1 x hx) (Subset.refl _)
    (Subset.refl _) hx

theorem map_empty : app π ∅ = ∅ := eq_empty_iff.2 fun x hx =>
  h.transfer (P := fun _ _ X _ _ => ∀ x, x ∈ X → x ∉ X) (by prove_d0)
    (fun _ hx => absurd hx (notMem_empty _)) (Subset.refl _)
    (Subset.refl _) (fun x hx => absurd hx (notMem_empty x)) x hx hx

theorem opair_mem {x y : V} (hx : x ∈ Vs γ) (hy : y ∈ Vs γ) : opair x y ∈ Vs γ :=
    opair_mem_Vs h.lim hx hy

theorem transfer_mem {P : ∀ A : ZModel.{u}, A → A → A → A → Prop}
    (hP : D0 fun A (c : Fin 4 → A) => P A (c 0) (c 1) (c 2) (c 3)) {X Y x : V} (hX : X ⊆ Vs γ)
    (hY : Y ⊆ Vs γ) (hx : x ∈ Vs γ) (H : P ⟨V⟩ (Vs γ) X Y x) :
    P ⟨V⟩ (app π (Vs γ)) (app π X) (app π Y) (app π x) :=
  h.transfer hP hX hY (isTrans_Vs h.lim.1 x hx) H

theorem opair_mem' {x y : V} (hx : x ∈ app π (Vs γ)) (hy : y ∈ app π (Vs γ)) :
    opair x y ∈ app π (Vs γ) := by
  obtain ⟨w, hw, rfl⟩ := h.transfer (P := fun _ S _ _ _ => ∀ x, x ∈ S → ∀ y, y ∈ S →
    ∃ w, w ∈ S ∧ w = opair x y) (by prove_d0) (Subset.refl _) (Subset.refl _) (Subset.refl _)
    (fun x hx y hy => ⟨_, h.opair_mem hx hy, rfl⟩) x hx y hy
  exact hw

theorem zero_mem : ∅ ∈ γ := h.lim.1.trans empty_mem_omega h.omega_mem

theorem omega_subset : (omega : V) ⊆ Vs γ := fun _ hn =>
  (ord_mem_Vs_iff h.lim.1 (isOrd_omega.mem hn)).2 (h.lim.1.trans hn h.omega_mem)

theorem map_nat {k : V} (hk : k ∈ (omega : V)) : app π k = k := by
  refine omega_induction (P := fun n => app π n = n) (by prove_def) ?_ (fun n hn ih => ?_) hk
  · exact h.map_empty
  · have hT := isTrans_Vs h.lim.1
    have h1 := h.transfer (P := fun _ _ X Y _ => (∀ x, x ∈ X → x ∈ Y ∨ x = Y) ∧ (∀ x, x ∈ Y → x ∈ X) ∧ Y ∈ X)
      (by prove_d0)
      (hT _ (h.omega_subset _ (succ_mem_omega hn))) (hT _ (h.omega_subset _ hn)) (Subset.refl _)
      ⟨fun x hx => mem_succ.1 hx, fun x hx => mem_succ.2 (.inl hx), mem_succ.2 (.inr rfl)⟩
    rw [ih] at h1
    exact SetModel.ext fun x => ⟨fun hx => mem_succ.2 (h1.1 x hx), fun hx =>
      (mem_succ.1 hx).elim (h1.2.1 x) fun e => e ▸ h1.2.2⟩

theorem omega_subset' : (omega : V) ⊆ app π (Vs γ) := fun _ hn =>
  h.map_nat hn ▸ h.map_mem (h.omega_subset _ hn)

theorem transfer_nat {P : ∀ A : ZModel.{u}, A → A → A → A → Prop}
    (hP : D0 fun A (c : Fin 4 → A) => P A (c 0) (c 1) (c 2) (c 3)) {X Y k : V} (hX : X ⊆ Vs γ)
    (hY : Y ⊆ Vs γ) (hk : k ∈ (omega : V)) (H : P ⟨V⟩ (Vs γ) X Y k) :
    P ⟨V⟩ (app π (Vs γ)) (app π X) (app π Y) k := by
  have h1 := h.transfer_mem hP hX hY (h.omega_subset _ hk) H
  rwa [h.map_nat hk] at h1

/-- A function from `V_γ` to `V_γ` is a subset of `V_γ`. -/
theorem isFunc_subset {g : V} (hg : IsFunc g (Vs γ) (Vs γ)) : g ⊆ Vs γ := fun w hw => by
  obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hg.1 w hw)
  exact h.opair_mem hx hy

theorem map_isFunc {g : V} (hg : IsFunc g (Vs γ) (Vs γ)) : IsFunc (app π g) (app π (Vs γ))
    (app π (Vs γ)) :=
  h.transfer (P := fun _ S X _ _ => IsFunc X S S)
    (.isFunc ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩) (h.isFunc_subset hg)
    (Subset.refl _) (Subset.refl _) hg

/-! ### The ultrafilters -/

variable {P Q : V → Prop} {a b d : V}

theorem large_mono (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) (hPQ : ∀ s, s ∈ Vs γ → P s → Q s)
    (h1 : IsLarge π γ P a) : IsLarge π γ Q a := by
  refine h.map_subset (fun s hs => ((mem_sep hQ).1 hs).1) (fun s hs => ?_) a h1
  obtain ⟨h2, h3⟩ := (mem_sep hP).1 hs
  exact (mem_sep hQ).2 ⟨h2, hPQ s h2 h3⟩

omit h in
theorem large_of_forall (ha : a ∈ app π (Vs γ)) (hP : ∀ s, s ∈ Vs γ → P s)
    (hPd : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : IsLarge π γ P a := by
  have h1 : sep (Vs γ) P = Vs γ :=
      SetModel.ext fun s => (mem_sep hPd).trans (and_iff_left_of_imp (hP s))
  rw [IsLarge, h1]; exact ha

theorem large_not (ha : a ∈ app π (Vs γ)) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    IsLarge π γ (fun s => ¬ P s) a ↔ ¬ IsLarge π γ P a := by
  refine h.transfer (P := fun _ S X Y _ => ∀ a, a ∈ S → (a ∈ X ↔ a ∉ Y)) (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (lc_sep_sub _ hP) (Subset.refl _) (fun s hs => ?_) a ha
  rw [mem_sep hP.not, mem_sep hP]
  exact ⟨fun h1 h2 => h1.2 h2.2, fun h1 => ⟨hs, fun h2 => h1 ⟨hs, h2⟩⟩⟩

theorem large_and (ha : a ∈ app π (Vs γ)) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) :
    IsLarge π γ (fun s => P s ∧ Q s) a ↔ IsLarge π γ P a ∧ IsLarge π γ Q a := by
  refine h.transfer (P := fun _ S X Y Z => ∀ a, a ∈ S → (a ∈ X ↔ a ∈ Y ∧ a ∈ Z)) (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (lc_sep_sub _ hP) (lc_sep_sub _ hQ)
        (fun s hs => ?_) a ha
  rw [mem_sep (hP.and hQ), mem_sep hP, mem_sep hQ]
  exact ⟨fun h1 => ⟨⟨hs, h1.2.1⟩, hs, h1.2.2⟩, fun h1 => ⟨hs, h1.1.2, h1.2.2⟩⟩

end IsExtMap

namespace IsExtMap

variable (h : IsExtMap π γ) {a b d : V} (ha : a ∈ app π (Vs γ)) (hb : b ∈ app π (Vs γ))
    (hd : d ∈ app π (Vs γ))

section Pairs

variable {P : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1))

include h ha hb hP

theorem large₃_12 (hd : d ∈ app π (Vs γ)) : IsLarge₃ π γ (fun x y _ => P x y) a b d ↔
    IsLarge₂ π γ P a b := by
  have hP' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  refine h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ∈ S →
    ∀ w, w ∈ S → w = opair y z → (opair x w ∈ X ↔ opair x y ∈ Y)) (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (lc_sep_sub _ (by prove_def)) (Subset.refl _)
        (fun x hx y hy z hz w _ e => ?_) a ha b hb d hd _
    (h.opair_mem' hb hd) rfl
  rw [e, mem_sep, mem_sep]
  simp [h.opair_mem, hx, hy, hz]

theorem large₃_23 (hd : d ∈ app π (Vs γ)) : IsLarge₃ π γ (fun _ x y => P x y) d a b ↔
    IsLarge₂ π γ P a b := by
  have hP' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  refine h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ∈ S →
    ∀ w, w ∈ S → w = opair x y → (opair z w ∈ X ↔ opair x y ∈ Y)) (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (lc_sep_sub _ (by prove_def)) (Subset.refl _)
        (fun x hx y hy z hz w _ e => ?_) a ha b hb d hd _
    (h.opair_mem' ha hb) rfl
  rw [e, mem_sep, mem_sep]
  simp [h.opair_mem, hx, hy, hz]

theorem large₃_13 (hd : d ∈ app π (Vs γ)) : IsLarge₃ π γ (fun x _ y => P x y) a d b ↔
    IsLarge₂ π γ P a b := by
  have hP' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  refine h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ∈ S →
    ∀ w, w ∈ S → w = opair z y → (opair x w ∈ X ↔ opair x y ∈ Y)) (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (lc_sep_sub _ (by prove_def)) (Subset.refl _)
        (fun x hx y hy z hz w _ e => ?_) a ha b hb d hd _
    (h.opair_mem' hd hb) rfl
  rw [e, mem_sep, mem_sep]
  simp [h.opair_mem, hx, hy, hz]

theorem large₂_swap : IsLarge₂ π γ (fun y x => P x y) b a ↔ IsLarge₂ π γ P a b := by
  have hP' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  refine h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S →
    (opair y x ∈ X ↔ opair x y ∈ Y)) (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (lc_sep_sub _ (by prove_def)) (Subset.refl _)
        (fun x hx y hy => ?_) a ha b hb
  rw [mem_sep, mem_sep]
  simp [h.opair_mem, hx, hy]

omit hb in
theorem large₂_diag : IsLarge₂ π γ P a a ↔ IsLarge π γ (fun x => P x x) a := by
  have hP' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  refine h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → (opair x x ∈ X ↔ x ∈ Y)) (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (lc_sep_sub _ (by prove_def)) (Subset.refl _)
        (fun x hx => ?_) a ha
  rw [mem_sep, mem_sep]
  simp [h.opair_mem, hx]

end Pairs

section Single

variable {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0))

include h ha hb hP

theorem large₂_fst : IsLarge₂ π γ (fun x _ => P x) a b ↔ IsLarge π γ P a := by
  have hP' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  refine h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S → (opair x y ∈ X ↔ x ∈ Y))
      (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (lc_sep_sub _ (by prove_def)) (Subset.refl _)
        (fun x hx y hy => ?_) a ha b hb
  rw [mem_sep, mem_sep]
  simp [h.opair_mem, hx, hy]

end Single

end IsExtMap

/-! ### Representatives -/

/-- The set of the pairs of a function from `V_γ` to `V_β` and an element of `π(V_γ)`. -/
noncomputable def lcRep (π γ β : V) : V := prod (funcs (Vs γ) (Vs β)) (app π (Vs γ))

theorem mem_lcRep {β p : V} : p ∈ lcRep π γ β ↔
    ∃ f a, IsFunc f (Vs γ) (Vs β) ∧ a ∈ app π (Vs γ) ∧ p = opair f a := by
  rw [lcRep, mem_prod]; simp only [mem_funcs]

theorem opair_mem_lcRep {β f a : V} :
    opair f a ∈ lcRep π γ β ↔ IsFunc f (Vs γ) (Vs β) ∧ a ∈ app π (Vs γ) := by
  rw [lcRep, opair_mem_prod, mem_funcs]

namespace IsExtMap

variable (h : IsExtMap π γ) {f g k a b d : V} (ha : a ∈ app π (Vs γ)) (hb : b ∈ app π (Vs γ))
    (hd : d ∈ app π (Vs γ))

include h ha

theorem extEq_refl : ExtEq π γ (opair f a) (opair f a) := by
  simp only [ExtEq, pfst_opair, psnd_opair]
  exact (h.large₂_diag ha (P := fun x y => app f x = app f y) (by prove_def)).2
    (large_of_forall ha (fun _ _ => rfl))

include hb

theorem extEq_symm (h1 : ExtEq π γ (opair f a) (opair g b)) : ExtEq π γ (opair g b) (opair f a) := by
  simp only [ExtEq, pfst_opair, psnd_opair] at h1 ⊢
  have h2 := (h.large₂_swap ha hb (P := fun x y => app f x = app g y) (by prove_def)).2 h1
  exact h.large_mono (by prove_def) (by prove_def) (fun s _ h => h.symm) h2

include hd

/-- A relation between the values at three elements follows from two others. -/
theorem large₃_comp {P Q R : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1))
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (hi : ∀ x y z, P x y → Q y z → R x z) (h1 : IsLarge₂ π γ P a b) (h2 : IsLarge₂ π γ Q b d) :
    IsLarge₂ π γ R a d := by
  have hP' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  have hQ' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  have hR' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  refine (h.large₃_13 ha hd hR hb).1 ?_
  have h3 := (h.large₃_12 ha hb hP hd).2 h1
  have h4 := (h.large₃_23 hb hd hQ ha).2 h2
  exact h.large_mono (by prove_def) (by prove_def) (fun s _ h => hi _ _ _ h.1 h.2)
    ((h.large_and (h.opair_mem' ha (h.opair_mem' hb hd)) (by prove_def) (by prove_def)).2 ⟨h3, h4⟩)

theorem extEq_trans (h1 : ExtEq π γ (opair f a) (opair g b)) (h2 : ExtEq π γ (opair g b)
    (opair k d)) :
    ExtEq π γ (opair f a) (opair k d) := by
  simp only [ExtEq, pfst_opair, psnd_opair] at h1 h2 ⊢
  exact h.large₃_comp ha hb hd (by prove_def) (by prove_def) (by prove_def)
    (fun x y z h1 h2 => h1.trans h2) h1 h2

theorem extMem_left (h1 : ExtEq π γ (opair f a) (opair g b)) (h2 : ExtMem π γ (opair g b)
    (opair k d)) :
    ExtMem π γ (opair f a) (opair k d) := by
  simp only [ExtEq, ExtMem, pfst_opair, psnd_opair] at h1 h2 ⊢
  exact h.large₃_comp ha hb hd (by prove_def) (by prove_def) (by prove_def)
    (fun x y z (h1 : app f x = app g y) (h2 : app g y ∈ app k z) => h1 ▸ h2) h1 h2

theorem extMem_right (h1 : ExtMem π γ (opair f a) (opair g b)) (h2 : ExtEq π γ (opair g b)
    (opair k d)) :
    ExtMem π γ (opair f a) (opair k d) := by
  simp only [ExtEq, ExtMem, pfst_opair, psnd_opair] at h1 h2 ⊢
  exact h.large₃_comp ha hb hd (by prove_def) (by prove_def) (by prove_def)
    (fun x y z (h1 : app f x ∈ app g y) (h2 : app g y = app k z) => h2 ▸ h1) h1 h2

end IsExtMap

/-! ### The collapse of the class of representatives -/

namespace IsExtMap

variable (h : IsExtMap π γ)

include h

/-- An element that is below an element of level `β` has a representative of level `β`. -/
theorem extMem_norm {β f g a b : V} (hβ : IsOrd β) (hf : IsFunc f (Vs γ) (Vs β))
    (ha : a ∈ app π (Vs γ)) (hb : b ∈ app π (Vs γ)) (h1 : ExtMem π γ (opair g b) (opair f a)) :
    ∃ g', IsFunc g' (Vs γ) (Vs β) ∧ ExtEq π γ (opair g' b) (opair g b) := by
  have h0 : ∅ ∈ Vs γ := (mem_Vs h.lim.1).2 (by rw [rk_ord isOrd_empty]; exact h.zero_mem)
  have hne : ∅ ∈ Vs β := by
    have h2 := hf.app_mem h0
    refine mem_Vs_of_subset (fun z hz => absurd hz (notMem_empty z)) h2
  obtain ⟨g', hg', h2⟩ := exists_fn (R := fun s x => (app g s ∈ Vs β ∧ x = app g s) ∨
    (app g s ∉ Vs β ∧ x = ∅)) (Vs γ) fun s _ => by
      by_cases h : app g s ∈ Vs β
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨h, rfl⟩⟩
  refine ⟨g', hg'.isFunc fun s hs => ?_, ?_⟩
  · rcases h2 s hs with ⟨h3, h4⟩ | ⟨-, h4⟩
    · exact h4 ▸ h3
    · exact h4 ▸ hne
  · simp only [ExtEq, ExtMem, pfst_opair, psnd_opair] at h1 ⊢
    have h3 := h.large_mono (Q := fun c => app g (pfst c) ∈ Vs β) (by prove_def) (by prove_def)
      (fun s _ (h3 : app g (pfst s) ∈ app f (psnd s)) => by
        by_cases h4 : psnd s ∈ Vs γ
        · exact isTrans_Vs hβ _ (hf.app_mem h4) _ h3
        · exact absurd (app_eq_empty_of_notMem hf.isFn h4 ▸ h3) (notMem_empty _)) h1
    have h4 := (h.large₂_fst hb ha (P := fun x => app g x ∈ Vs β) (by prove_def)).1 h3
    refine (h.large₂_diag hb (P := fun x y => app g' x = app g y) (by prove_def)).2
      (h.large_mono (by prove_def) (by prove_def) (fun s hs h5 => ?_) h4)
    exact ((h2 s hs).resolve_right fun h6 => h6.1 h5).2

/-- The membership relation modulo the extender is well-founded. A descending sequence `(f_n, a_n)`
gives a relation on `V_γ` by `(n + 1, x) R (n, y)` if `f_{n+1}(x) ∈ f_n(y)`. It is well-founded, but
the pairs `(n, a_n)` have no minimal element for `π(R)`. -/
theorem exists_extMem_minimal {β B : V} (hB : B ⊆ lcRep π γ β) (hne : ∃ p, p ∈ B) :
    ∃ p, p ∈ B ∧ ∀ q, q ∈ B → ¬ ExtMem π γ q p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨F, hF, -, h1⟩ := exists_dc (S := B) (R := fun _ p q => ExtMem π γ q p) (by prove_def) hp₀
    fun _ _ p hp => hcon p hp
  have hsnd : ∀ n, n ∈ (omega : V) → psnd (app F n) ∈ app π (Vs γ) := fun n hn => by
    obtain ⟨f, a, -, ha, h2⟩ := mem_lcRep.1 (hB _ (hF.app_mem hn))
    rw [h2, psnd_opair]; exact ha
  let R := sep (Vs γ) fun z => pfst (pfst z) = succ (pfst (psnd z)) ∧
    app (pfst (app F (pfst (pfst z)))) (psnd (pfst z)) ∈ app (pfst (app F (pfst (psnd z))))
        (psnd (psnd z))
  have hRS : R ⊆ Vs γ := lc_sep_sub _ (by prove_def)
  have hR : IsWFOn R (Vs γ) := fun D hD ⟨w₀, hw₀⟩ => by
    obtain ⟨v, hv, hmin⟩ := IsZ.foundation (repl D fun w => app (pfst (app F (pfst w))) (psnd w))
      ⟨_, (mem_repl).2 ⟨w₀, hw₀, rfl⟩⟩
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hv
    refine ⟨w, hw, fun y hy h2 => hmin _ ?_ ((mem_repl).2 ⟨y, hy, rfl⟩)⟩
    simpa using ((mem_sep (by prove_def)).1 h2).2.2
  obtain ⟨x, hx, hmin⟩ := h.wf R hRS hR (repl omega fun n => opair n (psnd (app F n))) (fun x hx => by
    obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hx
    exact h.opair_mem' (h.omega_subset' n hn) (hsnd n hn)) ⟨_, (mem_repl).2 ⟨∅, empty_mem_omega, rfl⟩⟩
  obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hx
  have hn' := succ_mem_omega hn
  refine hmin _ ((mem_repl).2 ⟨succ n, hn', rfl⟩) ?_
  have h2 := h1 n hn
  refine (h.transfer_nat (P := fun _ S X Y n => ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ m, m ∈ S →
    (n ∈ m ∧ (∀ k, k ∈ n → k ∈ m) ∧ ∀ k, k ∈ m → k ∈ n ∨ k = n) → ∀ p, p ∈ S → p = opair m x →
        ∀ q, q ∈ S → q = opair n y → (opair p q ∈ X ↔ opair x y ∈ Y))
    (by prove_d0) hRS
    (Y := sep (Vs γ) fun c => app (pfst (app F (succ n))) (pfst c) ∈ app (pfst (app F n)) (psnd c))
    (lc_sep_sub _ (by prove_def)) hn (fun x hx y hy m hm e p hp e1 q hq e2 => ?_)
    _ (hsnd _ hn') _ (hsnd n hn) _ (h.omega_subset' _ hn')
    ⟨mem_succ.2 (.inr rfl), fun k hk => mem_succ.2 (.inl hk), fun k hk => mem_succ.1 hk⟩ _
    (h.opair_mem' (h.omega_subset' _ hn') (hsnd _ hn')) rfl _
    (h.opair_mem' (h.omega_subset' _ hn) (hsnd _ hn)) rfl).2 h2
  have e : m = succ n := SetModel.ext fun k => ⟨fun hk => mem_succ.2 (e.2.2 k hk), fun hk =>
    (mem_succ.1 hk).elim (e.2.1 k) fun h3 => h3 ▸ e.1⟩
  rw [mem_sep, mem_sep, e1, e2, e]
  rw [e1, e] at hp
  rw [e2] at hq
  simp [h.opair_mem, hx, hy, hp, hq]

/-- If the element represented by `(f, a)` is not contained in the one represented by `(g, b)`, then
an element of the first does not belong to the second. -/
theorem exists_extMem_notMem {β f g a b : V} (hβ : IsOrd β) (hf : IsFunc f (Vs γ) (Vs β))
    (ha : a ∈ app π (Vs γ)) (hb : b ∈ app π (Vs γ))
    (h1 : IsLarge₂ π γ (fun x y => ¬ app f x ⊆ app g y) a b) : ∃ k, k ∈ lcRep π γ β ∧
      ExtMem π γ k (opair f a) ∧ ¬ ExtMem π γ k (opair g b) := by
  have h0 : ∅ ∈ Vs γ := (mem_Vs h.lim.1).2 (by rw [rk_ord isOrd_empty]; exact h.zero_mem)
  have hne : ∅ ∈ Vs β := mem_Vs_of_subset (fun z hz => absurd hz (notMem_empty z)) (hf.app_mem h0)
  obtain ⟨k, hk, h2⟩ := exists_fn (R := fun s x => (¬ app f (pfst s) ⊆ app g (psnd s) ∧
      x ∈ app f (pfst s) ∧ x ∉ app g (psnd s)) ∨ (app f (pfst s) ⊆ app g (psnd s) ∧ x = ∅)) (Vs γ)
    fun s _ => by
      by_cases h2 : app f (pfst s) ⊆ app g (psnd s)
      · exact ⟨∅, .inr ⟨h2, rfl⟩⟩
      · have h3 : ∃ x, x ∈ app f (pfst s) ∧ x ∉ app g (psnd s) := by
          by_contra h4; push Not at h4; exact h2 h4
        obtain ⟨x, h3, h4⟩ := h3
        exact ⟨x, .inl ⟨h2, h3, h4⟩⟩
  have hc := h.opair_mem' ha hb
  have hkF : IsFunc k (Vs γ) (Vs β) := hk.isFunc fun s hs => by
    rcases h2 s hs with ⟨-, h3, -⟩ | ⟨-, h3⟩
    · by_cases h4 : pfst s ∈ Vs γ
      · exact isTrans_Vs hβ _ (hf.app_mem h4) _ h3
      · exact absurd (app_eq_empty_of_notMem hf.isFn h4 ▸ h3) (notMem_empty _)
    · exact h3 ▸ hne
  have hc' : opair (opair a b) (opair a b) ∈ app π (Vs γ) := h.opair_mem' hc hc
  have key : ∀ {P : V → V → V → Prop}, (DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2)) →
      IsLarge π γ (fun c => P c (pfst c) (psnd c)) (opair a b) →
        IsLarge₂ π γ (fun c x => P c x (psnd c)) (opair a b) a ∧
          IsLarge₂ π γ (fun c y => P c (pfst c) y) (opair a b) b := by
    intro P hP h3
    have hP' : ∀ {m : ℕ} {f g k : (Fin m → V) → V}, DT f → DT g → DT k →
        DP fun c => P (f c) (g c) (k c) := fun hf hg hk => DP.comp₃ hP hf hg hk
    constructor
    · refine (h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ w, w ∈ S → w = opair x y →
        (opair w x ∈ X ↔ w ∈ Y)) (by prove_d0) (lc_sep_sub _ (by prove_def))
            (lc_sep_sub _ (by prove_def))
        (Subset.refl _) (fun x hx y hy w hw e => ?_) a ha b hb _ hc rfl).2 h3
      rw [mem_sep, mem_sep, e]
      simp [h.opair_mem, hx, hy]
    · refine (h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ w, w ∈ S → w = opair x y →
        (opair w y ∈ X ↔ w ∈ Y)) (by prove_d0) (lc_sep_sub _ (by prove_def))
            (lc_sep_sub _ (by prove_def))
        (Subset.refl _) (fun x hx y hy w hw e => ?_) a ha b hb _ hc rfl).2 h3
      rw [mem_sep, mem_sep, e]
      simp [h.opair_mem, hx, hy]
  refine ⟨opair k (opair a b), opair_mem_lcRep.2 ⟨hkF, hc⟩, ?_, ?_⟩
  · simp only [ExtMem, pfst_opair, psnd_opair]
    exact (key (P := fun c x _ => app k c ∈ app f x) (by prove_def) (h.large_mono (by prove_def)
      (by prove_def) (fun s hs h3 => ((h2 s hs).resolve_right fun h4 => h3 h4.1).2.1) h1)).1
  · simp only [ExtMem, pfst_opair, psnd_opair]
    refine (h.large_not (h.opair_mem' hc hb)).1 ?_
    exact (key (P := fun c _ y => app k c ∉ app g y) (by prove_def) (h.large_mono (by prove_def)
      (by prove_def) (fun s hs h3 => ((h2 s hs).resolve_right fun h4 => h3 h4.1).2.2) h1)).2

theorem isRepSys : IsRepSys (lcRep π γ) (ExtMem π γ) (ExtEq π γ) where
  dt := by unfold lcRep; prove_def
  dpE := by prove_def
  dpQ := by prove_def
  mono α β hα hβ hαβ p hp := by
    obtain ⟨f, a, hf, ha, rfl⟩ := mem_lcRep.1 hp
    exact opair_mem_lcRep.2 ⟨hf.isFn.isFunc fun s hs => Vs_mono hα hβ hαβ _ (hf.app_mem hs), ha⟩
  refl β p _ hp := by
    obtain ⟨f, a, hf, ha, rfl⟩ := mem_lcRep.1 hp
    exact h.extEq_refl ha
  symm β p q _ hp hq h1 := by
    obtain ⟨f, a, hf, ha, rfl⟩ := mem_lcRep.1 hp
    obtain ⟨g, b, hg, hb, rfl⟩ := mem_lcRep.1 hq
    exact h.extEq_symm ha hb h1
  trans β p q r _ hp hq hr h1 h2 := by
    obtain ⟨f, a, hf, ha, rfl⟩ := mem_lcRep.1 hp
    obtain ⟨g, b, hg, hb, rfl⟩ := mem_lcRep.1 hq
    obtain ⟨k, d, hk, hd, rfl⟩ := mem_lcRep.1 hr
    exact h.extEq_trans ha hb hd h1 h2
  congr β p p' q q' _ hp hp' hq hq' h1 h2 h3 := by
    obtain ⟨f, a, hf, ha, rfl⟩ := mem_lcRep.1 hp
    obtain ⟨f', a', hf', ha', rfl⟩ := mem_lcRep.1 hp'
    obtain ⟨g, b, hg, hb, rfl⟩ := mem_lcRep.1 hq
    obtain ⟨g', b', hg', hb', rfl⟩ := mem_lcRep.1 hq'
    exact h.extMem_left ha' ha hb' (h.extEq_symm ha ha' h1) (h.extMem_right ha hb hb' h3 h2)
  norm β α p q hβ _ hp hq h1 := by
    obtain ⟨f, a, hf, ha, rfl⟩ := mem_lcRep.1 hp
    obtain ⟨g, b, hg, hb, rfl⟩ := mem_lcRep.1 hq
    obtain ⟨g', h2, h3⟩ := h.extMem_norm hβ hf ha hb h1
    exact ⟨opair g' b, opair_mem_lcRep.2 ⟨h2, hb⟩, h3⟩
  minimal β B _ hB hne := h.exists_extMem_minimal hB hne
  ext β p q hβ hp hq h1 := by
    obtain ⟨f, a, hf, ha, rfl⟩ := mem_lcRep.1 hp
    obtain ⟨g, b, hg, hb, rfl⟩ := mem_lcRep.1 hq
    have hab := h.opair_mem' ha hb
    by_cases h2 : IsLarge₂ π γ (fun x y => ¬ app f x ⊆ app g y) a b
    · obtain ⟨k, h3, h4⟩ := h.exists_extMem_notMem hβ hf ha hb h2
      exact ⟨k, h3, .inl h4⟩
    · by_cases h3 : IsLarge₂ π γ (fun y x => ¬ app g y ⊆ app f x) b a
      · obtain ⟨k, h3, h4⟩ := h.exists_extMem_notMem hβ hg hb ha h3
        exact ⟨k, h3, .inr h4⟩
      · refine absurd ?_ h1
        rw [h.large₂_swap ha hb (P := fun x y => ¬ app g y ⊆ app f x) (by prove_def)] at h3
        have h2' := (h.large_not hab).2 h2
        have h3' := (h.large_not hab).2 h3
        simp only [ExtEq, pfst_opair, psnd_opair]
        exact h.large_mono (by prove_def) (by prove_def)
          (fun s _ h4 => Subset.antisymm (not_not.1 h4.1) (not_not.1 h4.2))
          ((h.large_and hab (by prove_def) (by prove_def)).2 ⟨h2', h3'⟩)

/-- For `a ∈ π(V_γ)` the set `{X ⊆ V_γ | a ∈ π(X)}` is an ultrafilter on `V_γ`. -/
theorem isUF_ext {a : V} (ha : a ∈ app π (Vs γ)) :
    IsUF (sep (power (Vs γ)) fun X => a ∈ app π X) (Vs γ) := by
  have hU : ∀ X, X ∈ sep (power (Vs γ)) (fun X => a ∈ app π X) ↔ X ⊆ Vs γ ∧ a ∈ app π X := fun X => by
    rw [mem_sep, mem_power]
  refine ⟨fun A hA => ((hU A).1 hA).1, fun h1 => ?_, fun A B hA hB => (hU _).2 ?_, fun A B hA hAB hB =>
    (hU B).2 ⟨hB, h.map_subset hB hAB a ((hU A).1 hA).2⟩, fun A hA => ?_⟩
  · have h2 := ((hU _).1 h1).2
    rw [h.map_empty] at h2
    exact notMem_empty _ h2
  · obtain ⟨h1, h2⟩ := (hU A).1 hA
    obtain ⟨h3, h4⟩ := (hU B).1 hB
    have h5 : A ∩ B ⊆ Vs γ := fun z hz => h1 z (mem_inter.1 hz).1
    exact ⟨h5, h.transfer (P := fun _ _ X Y Z => ∀ a, a ∈ X → a ∈ Y → a ∈ Z) (by prove_d0) h1 h3 h5
      (fun s h6 h7 => mem_inter.2 ⟨h6, h7⟩) a h2 h4⟩
  · have h1 : Vs γ \ A ⊆ Vs γ := fun z hz => (mem_sdiff.1 hz).1
    refine (h.transfer (P := fun _ S X Y _ => ∀ a, a ∈ S → a ∈ X ∨ a ∈ Y) (by prove_d0) hA h1
      (Subset.refl _) (fun s hs => ?_) a ha).imp (fun h2 => (hU _).2 ⟨hA, h2⟩) fun h2 => (hU _).2 ⟨h1, h2⟩
    exact (em (s ∈ A)).imp id fun h2 => mem_sdiff.2 ⟨hs, h2⟩

/-- The components of an element of `V_γ` are elements of `V_γ`. -/
theorem proj_mem {x : V} (hx : x ∈ Vs γ) : pfst x ∈ Vs γ ∧ psnd x ∈ Vs γ := by
  have hT := isTrans_Vs h.lim.1
  by_cases h1 : ∃ a b, x = opair a b
  · obtain ⟨a, b, rfl⟩ := h1
    rw [pfst_opair, psnd_opair]
    have h2 := hT _ hx (upair a b) (by simp [opair])
    exact ⟨hT _ h2 _ (by simp), hT _ h2 _ (by simp)⟩
  · rw [pfst_of_ne h1, psnd_of_ne h1]
    exact ⟨h.omega_subset _ empty_mem_omega, h.omega_subset _ empty_mem_omega⟩

end IsExtMap

/-! ### Łoś's theorem and the ultrapower embedding -/

section Embedding

variable (h : IsExtMap π γ)

/-- The properties of the collapsing function of the class of representatives. -/
structure IsExtMapCl (π γ : V) (cl : V → V) : Prop where
  dt : DT fun c : Fin 1 → V => cl (c 0)
  mem_cl : ∀ β p, IsOrd β → p ∈ lcRep π γ β →
    ∀ z, z ∈ cl p ↔ ∃ q, q ∈ lcRep π γ β ∧ ExtMem π γ q p ∧ z = cl q
  eq_iff : ∀ f a g b, IsFn f (Vs γ) → a ∈ app π (Vs γ) → IsFn g (Vs γ) → b ∈ app π (Vs γ) →
    (cl (opair f a) = cl (opair g b) ↔ ExtEq π γ (opair f a) (opair g b))
  mem_iff : ∀ f a g b, IsFn f (Vs γ) → a ∈ app π (Vs γ) → IsFn g (Vs γ) → b ∈ app π (Vs γ) →
    (cl (opair f a) ∈ cl (opair g b) ↔ ExtMem π γ (opair f a) (opair g b))

theorem exists_lcRep {f a : V} (hf : IsFn f (Vs γ)) (ha : a ∈ app π (Vs γ)) :
    ∃ β, IsOrd β ∧ opair f a ∈ lcRep π γ β :=
  let ⟨β, hβ, h1⟩ := exists_isFunc_Vs hf; ⟨β, hβ, opair_mem_lcRep.2 ⟨h1, ha⟩⟩

include h

theorem IsExtMap.exists_isExtMapCl : ∃ cl : V → V, IsExtMapCl π γ cl := by
  obtain ⟨cl, h1, h2, h3, h4⟩ := h.isRepSys.exists_collapse
  have h5 : ∀ {f a g b}, IsFn f (Vs γ) → a ∈ app π (Vs γ) → IsFn g (Vs γ) → b ∈ app π (Vs γ) →
      ∃ β, IsOrd β ∧ opair f a ∈ lcRep π γ β ∧ opair g b ∈ lcRep π γ β := fun hf ha hg hb => by
    obtain ⟨β, hβ, h6⟩ := exists_lcRep hf ha
    obtain ⟨β', hβ', h7⟩ := exists_lcRep hg hb
    exact ⟨β ∪ β', hβ.union hβ', h.isRepSys.mono _ _ hβ (hβ.union hβ')
      (fun z hz => mem_union.2 (.inl hz)) _ h6, h.isRepSys.mono _ _ hβ' (hβ.union hβ')
      (fun z hz => mem_union.2 (.inr hz)) _ h7⟩
  refine ⟨cl, h1, h2, fun f a g b hf ha hg hb => ?_, fun f a g b hf ha hg hb => ?_⟩
  · obtain ⟨β, hβ, h6, h7⟩ := h5 hf ha hg hb
    exact h3 β _ _ hβ h6 h7
  · obtain ⟨β, hβ, h6, h7⟩ := h5 hf ha hg hb
    exact h4 β _ _ hβ h6 h7

/-- The class of the elements of the ultrapower. -/
def lcExtUlt (π γ : V) (cl : V → V) (y : V) : Prop :=
  ∃ f a, IsFn f (Vs γ) ∧ a ∈ app π (Vs γ) ∧ y = cl (opair f a)

variable {cl : V → V} (hcl : IsExtMapCl π γ cl)

include hcl

/-- Two representatives with the same second component. -/
theorem IsExtMap.cl_iff {f g a : V} (hf : IsFn f (Vs γ)) (hg : IsFn g (Vs γ)) (ha : a ∈ app π (Vs γ)) :
    (cl (opair f a) = cl (opair g a) ↔ IsLarge π γ (fun s => app f s = app g s) a) ∧
      (cl (opair f a) ∈ cl (opair g a) ↔ IsLarge π γ (fun s => app f s ∈ app g s) a) := by
  rw [hcl.eq_iff _ _ _ _ hf ha hg ha, hcl.mem_iff _ _ _ _ hf ha hg ha]
  simp only [ExtEq, ExtMem, pfst_opair, psnd_opair]
  exact ⟨h.large₂_diag ha (P := fun x y => app f x = app g y) (by prove_def),
    h.large₂_diag ha (P := fun x y => app f x ∈ app g y) (by prove_def)⟩

/-- A representative can be given a larger second component. -/
theorem IsExtMap.cl_fst {f a b : V} (hf : IsFn f (Vs γ)) (ha : a ∈ app π (Vs γ))
    (hb : b ∈ app π (Vs γ)) :
    cl (opair (lam (Vs γ) fun s => app f (pfst s)) (opair a b)) = cl (opair f a) ∧
      cl (opair (lam (Vs γ) fun s => app f (psnd s)) (opair b a)) = cl (opair f a) := by
  have hab := h.opair_mem' ha hb
  have hba := h.opair_mem' hb ha
  constructor
  · rw [hcl.eq_iff _ _ _ _ (isFn_lam _) hab hf ha]
    simp only [ExtEq, pfst_opair, psnd_opair]
    refine (h.transfer (P := fun _ S X _ _ => ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ w, w ∈ S → w = opair x y →
      opair w x ∈ X) (by prove_d0) (lc_sep_sub _ (by prove_def)) (Subset.refl _)
      (Subset.refl _) (fun x hx y hy w hw e => ?_) a ha b hb _ hab rfl)
    rw [mem_sep, pfst_opair, psnd_opair]
    refine ⟨h.opair_mem hw hx, ?_⟩
    change app (lam (Vs γ) fun s => app f (pfst s)) w = app f x
    rw [app_lam hw, e, pfst_opair]
  · rw [hcl.eq_iff _ _ _ _ (isFn_lam _) hba hf ha]
    simp only [ExtEq, pfst_opair, psnd_opair]
    refine (h.transfer (P := fun _ S X _ _ => ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ w, w ∈ S → w = opair y x →
      opair w x ∈ X) (by prove_d0) (lc_sep_sub _ (by prove_def)) (Subset.refl _)
      (Subset.refl _) (fun x hx y hy w hw e => ?_) a ha b hb _ hba rfl)
    rw [mem_sep, pfst_opair, psnd_opair]
    refine ⟨h.opair_mem hw hx, ?_⟩
    change app (lam (Vs γ) fun s => app f (psnd s)) w = app f x
    rw [app_lam hw, e, psnd_opair]

/-- The class of the elements of the ultrapower is the limit of the ultrapowers of the universe by the
ultrafilters `{X ⊆ V_γ | a ∈ π(X)}`, for `a ∈ π(V_γ)`. -/
theorem IsExtMap.isUltSys : IsUltSys (Vs γ) (fun a => a ∈ app π (Vs γ))
    (fun a => sep (power (Vs γ)) fun X => a ∈ app π X) (fun f a => cl (opair f a)) (lcExtUlt π γ cl) := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => cl (f c) :=
    fun hf => hcl.dt.subst (t := fun _ => _) fun _ => hf
  have hU : ∀ {P : V → Prop} {a : V}, DP (fun c : Fin 1 → V => P (c 0)) →
      (sep (Vs γ) P ∈ sep (power (Vs γ)) (fun X => a ∈ app π X) ↔ IsLarge π γ P a) := fun hP => by
    rw [mem_sep, mem_power]
    exact and_iff_right (lc_sep_sub _ hP)
  refine ⟨hd (by prove_def), by unfold lcExtUlt; prove_def, ?_, fun a ha => ?_, fun y => Iff.rfl,
    fun f g a hf hg ha => ?_, fun f g a hf hg ha => ?_, fun a b ha hb => ?_⟩
  · rintro _ y ⟨f, a, hf, ha, rfl⟩ hy
    obtain ⟨β, hβ, h1⟩ := exists_lcRep hf ha
    obtain ⟨q, hq, -, rfl⟩ := (hcl.mem_cl β _ hβ h1 y).1 hy
    obtain ⟨g, b, hg, hb, rfl⟩ := mem_lcRep.1 hq
    exact ⟨g, b, hg.isFn, hb, rfl⟩
  · exact h.isUF_ext ha
  · rw [hU (by prove_def)]; exact (h.cl_iff hcl hf hg ha).1
  · rw [hU (by prove_def)]; exact (h.cl_iff hcl hf hg ha).2
  · have hp : ∀ F : V → V, DT (fun c : Fin 1 → V => F (c 0)) → (∀ x, x ∈ Vs γ → F x ∈ Vs γ) →
        IsFunc (lam (Vs γ) F) (Vs γ) (Vs γ) := fun F hF h1 =>
      (isFn_lam _ hF).isFunc fun s hs => by rw [app_lam hs hF]; exact h1 s hs
    have hc : ∀ (F : V → V) (f : V), DT (fun c : Fin 1 → V => F (c 0)) →
        lam (Vs γ) (fun s => app f (app (lam (Vs γ) F) s)) = lam (Vs γ) fun s => app f (F s) := by
      intro F f hF
      have hF' : ∀ {m : ℕ} {g : (Fin m → V) → V}, DT g → DT fun c => F (g c) :=
        fun hg => hF.subst (t := fun _ => _) fun _ => hg
      refine IsFn.ext (x := Vs γ) (isFn_lam _) (isFn_lam _) fun s hs => ?_
      rw [app_lam hs, app_lam hs, app_lam hs]
    refine ⟨opair a b, lam (Vs γ) pfst, lam (Vs γ) psnd, h.opair_mem' ha hb, hp _ (by prove_def) ?_,
      hp _ (by prove_def) ?_, fun f hf => ?_, fun f hf => ?_⟩
    · exact fun x hx => h.proj_mem hx |>.1
    · exact fun x hx => h.proj_mem hx |>.2
    · rw [hc _ _ (by prove_def)]; exact (h.cl_fst hcl hf ha hb).1
    · rw [hc _ _ (by prove_def)]; exact (h.cl_fst hcl hf hb ha).2

/-- The map that sends `x` to the element represented by the constant function with value `x` is an
elementary embedding. -/
theorem IsExtMap.isEmbedding : IsEmbedding (fun x => cl (opair (constFn (Vs γ) x) ∅))
    (lcExtUlt π γ cl) :=
  (h.isUltSys hcl).isEmbedding (h.omega_subset' _ empty_mem_omega)

/-- The identity function on `V_γ` represents, with the second component `a`, the set `a`. -/
theorem IsExtMap.cl_id {a : V} (ha : a ∈ app π (Vs γ)) : cl (opair (lam (Vs γ) fun s => s) a) = a := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => cl (f c) :=
    fun hf => hcl.dt.subst (t := fun _ => _) fun _ => hf
  have hI : IsFunc (lam (Vs γ) fun s => s) (Vs γ) (Vs γ) := (isFn_lam _).isFunc fun s hs => by
    rwa [app_lam hs]
  refine mem_induction (P := fun a => a ∈ app π (Vs γ) → cl (opair (lam (Vs γ) fun s => s) a) = a)
    (by prove_def) (fun a ih ha => ?_) a ha
  have hmem : ∀ b, b ∈ app π (Vs γ) → (cl (opair (lam (Vs γ) fun s => s) b) ∈
      cl (opair (lam (Vs γ) fun s => s) a) ↔ b ∈ a) := fun b hb => by
    rw [hcl.mem_iff _ _ _ _ hI.isFn hb hI.isFn ha]
    simp only [ExtMem, pfst_opair, psnd_opair]
    refine h.transfer (P := fun _ S X _ _ => ∀ x, x ∈ S → ∀ y, y ∈ S → (opair x y ∈ X ↔ x ∈ y))
      (by prove_d0) (lc_sep_sub _ (by prove_def)) (Subset.refl _) (Subset.refl _)
      (fun x hx y hy => ?_) b hb a ha
    rw [mem_sep, pfst_opair, psnd_opair]
    refine (and_iff_right (h.opair_mem hx hy)).trans ?_
    change app (lam (Vs γ) fun s => s) x ∈ app (lam (Vs γ) fun s => s) y ↔ x ∈ y
    rw [app_lam hx, app_lam hy]
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨q, hq, h1, rfl⟩ := (hcl.mem_cl γ _ h.lim.1 (opair_mem_lcRep.2 ⟨hI, ha⟩) z).1 hz
    obtain ⟨g, b, hg, hb, rfl⟩ := mem_lcRep.1 hq
    have hgS := h.isFunc_subset hg
    have hg' := h.map_isFunc hg
    have hb' := hg'.app_mem hb
    have h2 : cl (opair g b) = cl (opair (lam (Vs γ) fun s => s) (app (app π g) b)) := by
      rw [hcl.eq_iff _ _ _ _ hg.isFn hb hI.isFn hb']
      simp only [ExtEq, pfst_opair, psnd_opair]
      refine h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S → y = app Y x → opair x y ∈ X)
        (by prove_d0) (lc_sep_sub _ (by prove_def)) hgS (Subset.refl _)
        (fun x hx y hy e => ?_) b hb _ hb' rfl
      rw [mem_sep, pfst_opair, psnd_opair]
      refine ⟨h.opair_mem hx hy, ?_⟩
      change app g x = app (lam (Vs γ) fun s => s) y
      rw [app_lam hy, e]
    rw [h2] at hz ⊢
    have h3 := (hmem _ hb').1 hz
    rwa [ih _ h3 hb']
  · have hz' := h.trans_map _ ha _ hz
    have h1 := (hmem z hz').2 hz
    rwa [ih z hz hz'] at h1

/-- The ultrapower embedding agrees with `π` on `V_γ`. -/
theorem IsExtMap.cl_constFn {x : V} (hx : x ∈ Vs γ) : cl (opair (constFn (Vs γ) x) ∅) = app π x := by
  have h0 : (∅ : V) ∈ app π (Vs γ) := h.omega_subset' _ empty_mem_omega
  have hx' := h.map_mem hx
  rw [← h.cl_id hcl hx', hcl.eq_iff _ _ _ _ (isFn_constFn _ x) h0 (isFn_lam _) hx']
  simp only [ExtEq, pfst_opair, psnd_opair]
  refine h.transfer_mem (P := fun _ S X _ x => ∀ u, u ∈ S → opair u x ∈ X) (by prove_d0)
    (lc_sep_sub _ (by prove_def)) (Subset.refl _) hx (fun u hu => ?_) ∅ h0
  rw [mem_sep, pfst_opair, psnd_opair]
  refine ⟨h.opair_mem hu hx, ?_⟩
  change app (constFn (Vs γ) x) u = app (lam (Vs γ) fun s => s) x
  rw [app_lam hx, app_constFn hu]

/-- Every element of the ultrapower is the value of the image of a function at an element of
`π(V_γ)`. -/
theorem IsExtMap.cl_eq_app {f a : V} (hf : IsFn f (Vs γ)) (ha : a ∈ app π (Vs γ)) :
    cl (opair f a) = app (cl (opair (constFn (Vs γ) f) ∅)) a := by
  have hj := h.isEmbedding hcl
  have := hj.isZFC
  have hS := h.isUltSys hcl
  have hI : IsFn (lam (Vs γ) fun s => s) (Vs γ) := isFn_lam _
  have h1 := (hS.los_up (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up)
    ![f, constFn (Vs γ) f, lam (Vs γ) fun s => s] (a := a)
    (fun i => by fin_cases i <;> [exact hf; exact isFn_constFn _ _; exact hI]) ha).2
    ((hS.uf a ha).mono _ _ (hS.uf a ha).lc_univ_mem (fun s hs => (mem_sep).2 ⟨hs, ?_⟩)
      fun s hs => ((mem_sep).1 hs).1)
  · have h2 := congrArg (fun x : classSub (lcExtUlt π γ cl) => (x : V)) h1
    have h3 := (classEmb hj.trans).map_app
      (⟨cl (opair (constFn (Vs γ) f) a), _, a, isFn_constFn _ _, ha, rfl⟩ : classSub (lcExtUlt π γ cl))
      ⟨cl (opair (lam (Vs γ) fun s => s) a), _, a, hI, ha, rfl⟩
    refine h2.trans (h3.trans ?_)
    change app (cl (opair (constFn (Vs γ) f) a)) (cl (opair (lam (Vs γ) fun s => s) a)) = _
    rw [h.cl_id hcl ha]
    exact congrArg (fun x => app x a) (hS.constFn_eq ha (h.omega_subset' _ empty_mem_omega) f)
  · change app f s = app (app (constFn (Vs γ) f) s) (app (lam (Vs γ) fun s => s) s)
    rw [app_constFn hs, app_lam hs]

/-- The subsets of `V_γ` have the same elements in `π(V_γ)` under the ultrapower embedding and under
`π`. -/
theorem IsExtMap.mem_cl_constFn {X a : V} (hX : X ⊆ Vs γ) (ha : a ∈ app π (Vs γ)) :
    a ∈ cl (opair (constFn (Vs γ) X) ∅) ↔ a ∈ app π X := by
  have h0 : (∅ : V) ∈ app π (Vs γ) := h.omega_subset' _ empty_mem_omega
  have h1 : a ∈ cl (opair (constFn (Vs γ) X) ∅) ↔
      ExtMem π γ (opair (lam (Vs γ) fun s => s) a) (opair (constFn (Vs γ) X) ∅) := by
    rw [← hcl.mem_iff _ _ _ _ (isFn_lam _) ha (isFn_constFn _ X) h0, h.cl_id hcl ha]
  rw [h1]
  simp only [ExtMem, pfst_opair, psnd_opair]
  refine h.transfer (P := fun _ S X Y _ => ∀ x, x ∈ S → ∀ y, y ∈ S → (opair x y ∈ X ↔ x ∈ Y))
    (by prove_d0) (lc_sep_sub _ (by prove_def)) hX (Subset.refl _)
    (fun x hx y hy => ?_) a ha _ h0
  rw [mem_sep, pfst_opair, psnd_opair]
  refine (and_iff_right (h.opair_mem hx hy)).trans ?_
  change app (lam (Vs γ) fun s => s) x ∈ app (constFn (Vs γ) X) y ↔ x ∈ X
  rw [app_lam hx, app_constFn hy]

end Embedding

/-- **The ultrapower by an extender that preserves well-founded relations.** Let `π` be a map on the elements
and the subsets of `V_γ` that preserves bounded formulas and well-founded relations. Then there is an
elementary embedding `j : V → M` in a transitive class `M` such that `j` agrees with `π` on `V_γ`,
`j(X)` and `π(X)` have the same elements in `π(V_γ)` for `X ⊆ V_γ`, `π(V_γ) ⊆ M`, and every element of
`M` is `j(f)(a)` for a function `f` on `V_γ` and an element `a` of `π(V_γ)`. -/
theorem IsExtMap.exists_isEmbedding (h : IsExtMap π γ) : ∃ (j : V → V) (M : V → Prop),
    IsEmbedding j M ∧ (∀ x, x ∈ Vs γ → j x = app π x) ∧
      (∀ X, X ⊆ Vs γ → ∀ a, a ∈ app π (Vs γ) → (a ∈ j X ↔ a ∈ app π X)) ∧
        (∀ x, x ∈ app π (Vs γ) → M x) ∧
          ∀ y, M y → ∃ f a, IsFn f (Vs γ) ∧ a ∈ app π (Vs γ) ∧ y = app (j f) a := by
  obtain ⟨cl, hcl⟩ := h.exists_isExtMapCl
  exact ⟨_, _, h.isEmbedding hcl, fun x hx => h.cl_constFn hcl hx,
    fun X hX a ha => h.mem_cl_constFn hcl hX ha,
    fun x hx => ⟨_, x, isFn_lam _, hx, (h.cl_id hcl hx).symm⟩,
    fun y ⟨f, a, hf, ha, e⟩ => ⟨f, a, hf, ha, e.trans (h.cl_eq_app hcl hf ha)⟩⟩

/-- `π : T → N` is an elementary embedding of transitive sets, all subsets of `V_γ` belong to `T`,
where `γ > ω` is a limit ordinal, and `π` preserves the well-founded relations on `V_γ`. -/
structure IsWFExt (π γ T N : V) : Prop where
  lim : IsLim γ
  omega_mem : omega ∈ γ
  transT : IsTrans T
  transN : IsTrans N
  sub_mem : ∀ X, X ⊆ Vs γ → X ∈ T
  emb : SetEmb π T N
  wf : ∀ R, R ⊆ Vs γ → IsWFOn R (Vs γ) → IsWFOn (app π R) (app π (Vs γ))

theorem IsWFExt.isExtMap (h : IsWFExt π γ T N) : IsExtMap π γ where
  lim := h.lim
  omega_mem := h.omega_mem
  transfer hP X Y Z hX hY hZ H := (h.emb.d0_iff h.transT h.transN hP ![Vs γ, X, Y, Z] fun i => by
    fin_cases i <;> [exact h.sub_mem _ (Subset.refl _); exact h.sub_mem _ hX; exact h.sub_mem _ hY;
      exact h.sub_mem _ hZ]).2 H
  wf := h.wf

theorem IsWFExt.trans_map (h : IsWFExt π γ T N) : IsTrans (app π (Vs γ)) := h.isExtMap.trans_map

/-- The ultrapower by the extender of an elementary embedding `π : T → N` of transitive sets, where all subsets
of `V_γ` belong to `T` and `π` preserves the well-founded relations on `V_γ`. -/
theorem IsWFExt.exists_isEmbedding (h : IsWFExt π γ T N) : ∃ (j : V → V) (M : V → Prop),
    IsEmbedding j M ∧ (∀ x, x ∈ Vs γ → j x = app π x) ∧
      (∀ X, X ⊆ Vs γ → ∀ a, a ∈ app π (Vs γ) → (a ∈ j X ↔ a ∈ app π X)) ∧
        (∀ x, x ∈ app π (Vs γ) → M x) ∧
          ∀ y, M y → ∃ f a, IsFn f (Vs γ) ∧ a ∈ app π (Vs γ) ∧ y = app (j f) a :=
  h.isExtMap.exists_isEmbedding

end Woodin2019
