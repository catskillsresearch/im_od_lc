module

public import Woodin2019.Section1.LargeCardinalsUltrapower
public import Woodin2019.Basic.Cardinals
public import SetModel.SetTheory.LevyLevels

/-!
# Measurable cardinals and their ultrapowers (Section 1.3)

* `remark1_14_1`, `remark1_14_2`, `text1_3_uniform`: elementary facts on ultrafilters.
* `text1_3_ultrapower`, `text1_3_setUlt`, `text1_3_sigma2`: the ultrapower `M_U` of the universe by a
  `κ`-complete ultrafilter `U` on `κ`, the ultrapowers `X_U` of the transitive sets, and the
  `Σ₂`-definability of `M_U` and `j_U`.
* `text1_3_crit`: the critical point of `j_U`.
* `text1_3_derived`, `text1_3_regressive`, `text1_3_normal`: the normal ultrafilter
  `W = {X ⊆ κ | κ ∈ j_U(X)}`.
* `lemma1_17`: a normal ultrafilter on `κ` is `κ`-complete.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Remark 1.14(1)** (`rem:1.14(1)`). Every ultrafilter on a set is `ω`-complete, by induction on
the finite subsets of `U`. -/
theorem remark1_14_1 {U X : V} (hU : IsUF U X) : IsCompl U X omega := by
  intro Z hZ hs
  have hZ' := mem_fins_of_sizeLt hs
  refine (fins_induction (P := fun s => s ⊆ U → interIn X s ∈ U) ?_ (fun s A _ _ ih h => ?_) hZ' :
    Z ⊆ U → interIn X Z ∈ U) hZ
  · intro _
    have h1 : interIn X (∅ : V) = X := SetModel.ext fun x => by
      rw [mem_interIn]
      exact and_iff_left fun A hA => (notMem_empty A hA).elim
    rw [h1]
    rcases hU.ultra X (Subset.refl _) with h2 | h2
    · exact h2
    · have h3 : X \ X = (∅ : V) := SetModel.ext fun x =>
        ⟨fun hx => ((mem_sdiff.1 hx).2 (mem_sdiff.1 hx).1).elim, fun hx => (notMem_empty x hx).elim⟩
      exact (hU.empty_notMem (h3 ▸ h2)).elim
  · have h1 : A ∈ U := h A (mem_union.2 (.inr (mem_upair.2 (.inl rfl))))
    have h2 : interIn X (s ∪ upair A A) = interIn X s ∩ A := SetModel.ext fun x => by
      rw [mem_interIn, mem_inter, mem_interIn]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨⟨h2, fun B hB => h3 B (mem_union.2 (.inl hB))⟩,
          h3 A (mem_union.2 (.inr (mem_upair.2 (.inl rfl))))⟩
      · rintro ⟨⟨h2, h3⟩, h4⟩
        refine ⟨h2, fun B hB => ?_⟩
        rcases mem_union.1 hB with h5 | h5
        · exact h3 B h5
        · rcases mem_upair.1 h5 with rfl | rfl <;> exact h4
    rw [h2]
    exact hU.inter _ _ (ih fun B hB => h B (mem_union.2 (.inl hB))) h1

/-- A non-principal `δ`-complete ultrafilter contains no set `Z` of size less than `δ`: the
intersection of the sets `X \ {a}` for `a ∈ Z` belongs to the ultrafilter. -/
theorem lc_notMem_of_sizeLt {U X Z δ : V} (hU : IsUF U X) (hn : IsNonprincipal U X)
    (hc : IsCompl U X δ) (hZ : SizeLt Z δ) : Z ∉ U := fun h => by
  have hZX := hU.subset Z h
  have h1 := hc (repl Z fun a => X \ upair a a) (fun A hA => by
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hA
    refine (hU.ultra (upair a a) fun x hx => ?_).resolve_left (hn a (hZX a ha))
    rcases mem_upair.1 hx with rfl | rfl <;> exact hZX _ ha) (SmallCard.repl (by prove_def) hZ)
  have h2 : Z ∩ interIn X (repl Z fun a => X \ upair a a) = ∅ := SetModel.ext fun x => by
    refine ⟨fun hx => ?_, fun hx => (notMem_empty x hx).elim⟩
    obtain ⟨h3, h4⟩ := mem_inter.1 hx
    exact ((mem_sdiff.1 ((mem_interIn.1 h4).2 _ ((mem_repl).2 ⟨x, h3, rfl⟩))).2
      (mem_upair.2 (.inl rfl))).elim
  exact hU.empty_notMem (h2 ▸ hU.inter _ _ h h1)

/-- **Remark 1.14(2)** (`rem:1.14(2)`). An ultrafilter `U` is non-principal if and only if every
`Z ∈ U` is infinite. -/
theorem remark1_14_2 {U X : V} (hU : IsUF U X) :
    IsNonprincipal U X ↔ ∀ Z, Z ∈ U → ¬ SizeLt Z omega := by
  refine ⟨fun hn Z hZ hs => lc_notMem_of_sizeLt hU hn (remark1_14_1 hU) hs hZ, fun h a _ ha =>
    h _ ha ⟨succ ∅, succ_mem_omega empty_mem_omega, leC_of (F := fun _ => ∅)
      (fun _ _ => mem_succ.2 (.inr rfl)) fun x y hx hy _ => ?_⟩⟩
  rcases mem_upair.1 hx with rfl | rfl <;> rcases mem_upair.1 hy with rfl | rfl <;> rfl

/-- **Uniform ultrafilters** (`txt:1.3-uniform`). A `κ`-complete non-principal ultrafilter on the
regular cardinal `κ` is uniform: it contains no set `α + 1` for `α < κ`. -/
theorem text1_3_uniform {U κ : V} (hκ : IsReg κ) (hU : IsUF U κ) (hn : IsNonprincipal U κ)
    (hc : IsCompl U κ κ) : IsUniform U κ := by
  intro α hα
  have hm : ∀ β, β ∈ sep κ (fun β => α ∈ β) ↔ β ∈ κ ∧ α ∈ β := fun β => mem_sep
  have hO := hκ.1.1
  have h1 := hκ.1.2.2 α hα
  refine (hU.ultra _ fun β hβ => ((hm β).1 hβ).1).resolve_right fun h =>
    lc_notMem_of_sizeLt hU hn hc ⟨succ α, h1, .refl _⟩ (hU.mono _ _ h (fun β hβ => ?_) (hO.1 _ h1))
  obtain ⟨h2, h3⟩ := mem_sdiff.1 hβ
  exact (hO.mem h2).mem_succ_iff (hO.mem hα) |>.2
    (((hO.mem hα).not_mem_iff (hO.mem h2)).1 fun h4 => h3 ((hm β).2 ⟨h2, h4⟩))

/-- **The ultrapower** (`txt:1.3-ultrapower`). Let `U` be a `κ`-complete ultrafilter on the
uncountable regular cardinal `κ`. The class `M_U` is transitive, it is isomorphic to the ultrapower
`V^κ/U`, whose elements are the functions on `κ` modulo `U`, and `j_U : V → M_U` is an elementary
embedding. -/
theorem text1_3_ultrapower {U κ : V} (hω : omega ∈ κ) (hU : IsUF U κ) (hc : IsCompl U κ κ) :
    IsEmbedding (jUlt U κ) (Ult U κ) ∧
    (∀ y, Ult U κ y ↔ ∃ f, IsFn f κ ∧ y = cl U κ f) ∧
    (∀ f g, IsFn f κ → IsFn g κ →
      ((cl U κ f = cl U κ g ↔ sep κ (fun α => app f α = app g α) ∈ U) ∧
        (cl U κ f ∈ cl U κ g ↔ sep κ (fun α => app f α ∈ app g α) ∈ U))) := by
  have h1 := hU.isCompleteUltrafilter hc hω
  exact ⟨isEmbedding_jUlt h1, fun y => Iff.rfl, fun f g hf hg =>
    ⟨cl_eq_iff h1 hf hg, cl_mem_cl_iff h1 hg hf⟩⟩

/-- A function with values almost everywhere in `X` represents the same element as a function with
all values in `X`. -/
theorem lc_exists_isFunc {U S X f : V} (hU : IsCompleteUltrafilter U S) (hf : IsFn f S)
    (h : AE U S fun s => app f s ∈ X) : ∃ g, IsFunc g S X ∧ cl U S f = cl U S g := by
  obtain ⟨s₀, -, h0⟩ := hU.ae_exists h
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun s y => y ∈ X ∧ (app f s ∈ X → app f s = y)) S
    fun s _ => by
      by_cases h1 : app f s ∈ X
      · exact ⟨_, h1, fun _ => rfl⟩
      · exact ⟨_, h0, fun h => (h1 h).elim⟩
  exact ⟨g, hg.isFunc fun s hs => (hg' s hs).1, (cl_eq_iff hU hf hg).2
    (hU.ae_mono h fun s hs h => (hg' s hs).2 h)⟩

/-- The function `f ↦ [f]` on `X^S` is an isomorphism of `X^S/U` with the transitive set `j_U(X)`. -/
theorem lc_isSetUlt {U S X : V} (hU : IsCompleteUltrafilter U S) (hX : IsTrans X) :
    IsSetUlt U S X (lam (funcs S X) (cl U S)) (jUlt U S X) := by
  have hcl : DT fun c : Fin 1 → V => cl U S (c 0) := dt_cl hU (.var 0)
  have happ : ∀ f, IsFunc f S X → app (lam (funcs S X) (cl U S)) f = cl U S f := fun f hf =>
    app_lam (mem_funcs.2 hf) hcl
  have hmem : ∀ f, IsFunc f S X → cl U S f ∈ jUlt U S X := fun f hf =>
    (cl_mem_jUlt_iff hU hf.isFn).2 (hU.ae_of_forall fun s hs => hf.app_mem hs)
  refine ⟨fun y hy z hz => ?_, (isFn_lam _ hcl).isFunc fun f hf => ?_, fun y hy => ?_,
    fun f g hf hg => ?_, fun f g hf hg => ?_⟩
  · exact (isEmbedding_jUlt hU).lc_d0_iff (P := fun _ c => ∀ y, y ∈ c 0 → ∀ z, z ∈ y → z ∈ c 0)
      (by prove_d0) ![X] |>.2 hX y hy z hz
  · rw [app_lam hf hcl]
    exact hmem f (mem_funcs.1 hf)
  · obtain ⟨f, hf, h1, rfl⟩ := (mem_cl hU (isFn_constFn S X)).1 hy
    obtain ⟨g, hg, h2⟩ := lc_exists_isFunc hU hf ((cl_mem_jUlt_iff hU hf).1 hy)
    exact ⟨g, hg, (happ g hg).trans h2.symm⟩
  · rw [happ f hf, happ g hg]
    exact cl_eq_iff hU hf.isFn hg.isFn
  · rw [happ f hf, happ g hg]
    exact cl_mem_cl_iff hU hg.isFn hf.isFn

/-- The isomorphism of `X^S/U` with a transitive set is unique: this is the uniqueness of the
transitive collapse, by induction on the value `y = π(f)`. -/
theorem lc_isSetUlt_app {U S X π Y : V} (hU : IsCompleteUltrafilter U S) (hX : IsTrans X)
    (h : IsSetUlt U S X π Y) {f : V} (hf : IsFunc f S X) : app π f = cl U S f := by
  have hcd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => cl U S (f c) := dt_cl hU
  refine mem_induction (P := fun y => ∀ f, IsFunc f S X → app π f = y → y = cl U S f) (by prove_def)
    (fun y ih f hf hy => ?_) (app π f) f hf rfl
  subst hy
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := h.surj z (h.trans _ (h.func.app_mem (mem_funcs.2 hf)) z hz)
    rw [ih _ hz g hg rfl]
    exact (cl_mem_cl_iff hU hf.isFn hg.isFn).2 ((h.mem_iff g f hg hf).1 hz)
  · obtain ⟨k, hk, h1, rfl⟩ := (mem_cl hU hf.isFn).1 hz
    obtain ⟨g, hg, h2⟩ := lc_exists_isFunc hU hk (X := X)
      (hU.ae_mono h1 fun s hs h => hX _ (hf.app_mem hs) _ h)
    rw [h2] at hz ⊢
    have h3 := (h.mem_iff g f hg hf).2 ((cl_mem_cl_iff hU hf.isFn hg.isFn).1 hz)
    rwa [ih _ h3 g hg rfl] at h3

/-- **The ultrapowers of the transitive sets** (`txt:1.3-setUlt`). Let `U` be a `κ`-complete
ultrafilter on the uncountable regular cardinal `κ`. For every transitive set `X` there are a unique
transitive set `X_U` and a unique isomorphism `π` of `X^κ/U` with it. The set `X_U` is `j_U(X)`, and
`j_U ↾ X` is the ultrapower embedding `j_U^X : X → X_U`, which sends `x` to the class of the constant
function with value `x`. The class `M_U` is the union of the sets `X_U`. -/
theorem text1_3_setUlt {U κ : V} (hω : omega ∈ κ) (hU : IsUF U κ) (hc : IsCompl U κ κ) :
    (∀ X, IsTrans X → ∃ π, IsSetUlt U κ X π (jUlt U κ X) ∧
      (∀ π' Y, IsSetUlt U κ X π' Y → π' = π ∧ Y = jUlt U κ X) ∧
      ∀ x, x ∈ X → jUlt U κ x = app π (constFn κ x)) ∧
    ∀ y, Ult U κ y ↔ ∃ X π Y, IsTrans X ∧ IsSetUlt U κ X π Y ∧ y ∈ Y := by
  have h1 := hU.isCompleteUltrafilter hc hω
  have hj := isEmbedding_jUlt h1
  have hcl : DT fun c : Fin 1 → V => cl U κ (c 0) := dt_cl h1 (.var 0)
  have huniq : ∀ X, IsTrans X → ∀ π' Y, IsSetUlt U κ X π' Y →
      π' = lam (funcs κ X) (cl U κ) ∧ Y = jUlt U κ X := fun X hX π' Y h => by
    have h2 := lc_isSetUlt h1 hX
    have h3 : π' = lam (funcs κ X) (cl U κ) := h.func.isFn.ext (isFn_lam _ hcl) fun f hf => by
      rw [lc_isSetUlt_app h1 hX h (mem_funcs.1 hf), lc_isSetUlt_app h1 hX h2 (mem_funcs.1 hf)]
    refine ⟨h3, SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · obtain ⟨f, hf, rfl⟩ := h.surj y hy
      exact h3 ▸ h2.func.app_mem (mem_funcs.2 hf)
    · obtain ⟨f, hf, rfl⟩ := h2.surj y hy
      exact h3 ▸ h.func.app_mem (mem_funcs.2 hf)
  refine ⟨fun X hX => ⟨_, lc_isSetUlt h1 hX, huniq X hX, fun x hx => ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · exact (lc_isSetUlt_app h1 hX (lc_isSetUlt h1 hX) ((isFn_constFn κ x).isFunc fun s hs => by
      rwa [app_constFn hs])).symm
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨β, hβ, h2⟩ := exists_isFunc_Vs hf
    exact ⟨_, _, _, isTrans_Vs hβ, lc_isSetUlt h1 (isTrans_Vs hβ), (cl_mem_jUlt_iff h1 hf).2
      (h1.ae_of_forall fun s hs => h2.app_mem hs)⟩
  · rintro ⟨X, π, Y, hX, h, hy⟩
    rw [(huniq X hX π Y h).2] at hy
    exact hj.trans _ _ (hj.mem X) hy

/-- The matrix of the definition of `X_U` for `X = X`, `Y = X_U`: `κ = ⋃ U`, the set `X` is
transitive, `F` is the set `X^κ` as far as the set `z` tells, and `π : F → Y` is an isomorphism of
`X^κ/U` with the transitive set `Y`. All quantifiers are bounded. -/
def SetUltMat {V : Type u} [L.Structure V] [IsZF V] (U κ X F π Y z : V) : Prop :=
  ((∀ A, A ∈ U → ∀ α, α ∈ A → α ∈ κ) ∧ ∀ α, α ∈ κ → ∃ A, A ∈ U ∧ α ∈ A) ∧
  (∀ a, a ∈ X → ∀ b, b ∈ a → b ∈ X) ∧
  (∀ f, f ∈ F → IsFunc f κ X) ∧ (IsFunc z κ X → z ∈ F) ∧
  (∀ a, a ∈ Y → ∀ b, b ∈ a → b ∈ Y) ∧ IsFunc π F Y ∧
  (∀ y, y ∈ Y → ∃ f, f ∈ F ∧ y = app π f) ∧
  (∀ f, f ∈ F → ∀ g, g ∈ F → ((∃ y, y ∈ Y ∧ (y = app π f ∧ y = app π g)) ↔
    ∃ A, A ∈ U ∧ ∀ s, s ∈ A → ∃ y, y ∈ X ∧ (y = app f s ∧ y = app g s))) ∧
  ∀ f, f ∈ F → ∀ g, g ∈ F → ((∃ y, y ∈ Y ∧ ∃ z, z ∈ Y ∧ (y = app π f ∧ z = app π g ∧ y ∈ z)) ↔
    ∃ A, A ∈ U ∧ ∀ s, s ∈ A → ∃ y, y ∈ X ∧ ∃ z, z ∈ X ∧ (y = app f s ∧ z = app g s ∧ y ∈ z))

theorem D0.setUltMat : D0 fun (A : ZModel.{u}) (c : Fin 7 → A) =>
    SetUltMat (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i :=
    fun i => ⟨i, fun _ _ => rfl⟩
  have h1 : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) =>
    ∃ y, y ∈ c 0 ∧ (y = app (c 1) (c 3) ∧ y = app (c 2) (c 4)) := by prove_d0
  have h2 : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) =>
    ∃ y, y ∈ c 0 ∧ ∃ z, z ∈ c 0 ∧ (y = app (c 1) (c 3) ∧ z = app (c 2) (c 4) ∧ y ∈ z) := by
      prove_d0
  refine .and (by prove_d0) (.and (by prove_d0) (.and (.ball (v 3) (.isFunc (v 7) (v 1) (v 2)))
    (.and (.imp (.isFunc (v 6) (v 1) (v 2)) (.mem (v 6) (v 3))) (.and (by prove_d0)
      (.and (.isFunc (v 4) (v 3) (v 5)) (.and (by prove_d0) (.and ?_ ?_)))))))
  · exact .ball (v 3) (.ball (v 3) (.iff ((h1.rename ![5, 4, 4, 7, 8]).congr fun _ _ => Iff.rfl)
      (.bex (v 0) (.ball (v 9) ((h1.rename ![2, 7, 8, 10, 10]).congr fun _ _ => Iff.rfl)))))
  · exact .ball (v 3) (.ball (v 3) (.iff ((h2.rename ![5, 4, 4, 7, 8]).congr fun _ _ => Iff.rfl)
      (.bex (v 0) (.ball (v 9) ((h2.rename ![2, 7, 8, 10, 10]).congr fun _ _ => Iff.rfl)))))

theorem setUltMat_iff {U κ X F π Y : V} (hU : IsUF U κ) :
    (∀ z, SetUltMat U κ X F π Y z) ↔ IsTrans X ∧ F = funcs κ X ∧ IsSetUlt U κ X π Y := by
  have hS : κ ∈ U := by
    rcases hU.ultra κ (Subset.refl _) with h | h
    · exact h
    · have h3 : κ \ κ = (∅ : V) := SetModel.ext fun x =>
        ⟨fun hx => ((mem_sdiff.1 hx).2 (mem_sdiff.1 hx).1).elim, fun hx => (notMem_empty x hx).elim⟩
      exact (hU.empty_notMem (h3 ▸ h)).elim
  -- a set of indices belongs to `U` if it contains an element of `U`
  have hm : ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) →
      (sep κ P ∈ U ↔ ∃ A, A ∈ U ∧ ∀ s, s ∈ A → P s) := fun {P} hP => by
    have hm : ∀ s, s ∈ sep κ P ↔ s ∈ κ ∧ P s := fun s => mem_sep hP
    exact ⟨fun h => ⟨_, h, fun s hs => ((hm s).1 hs).2⟩, fun ⟨A, hA, h⟩ =>
      hU.mono A _ hA (fun s hs => (hm s).2 ⟨hU.subset A hA s hs, h s hs⟩)
        fun s hs => ((hm s).1 hs).1⟩
  have h1 : ∀ f g, IsFunc f κ X → IsFunc g κ X → (sep κ (fun s => app f s = app g s) ∈ U ↔
      ∃ A, A ∈ U ∧ ∀ s, s ∈ A → ∃ y, y ∈ X ∧ (y = app f s ∧ y = app g s)) := fun f g hf _ => by
    rw [hm (by prove_def)]
    refine exists_congr fun A => and_congr_right fun hA => forall₂_congr fun s hs => ?_
    exact ⟨fun h => ⟨_, hf.app_mem (hU.subset A hA s hs), rfl, h⟩, fun ⟨y, _, h, h'⟩ => h ▸ h'⟩
  have h2 : ∀ f g, IsFunc f κ X → IsFunc g κ X → (sep κ (fun s => app f s ∈ app g s) ∈ U ↔
      ∃ A, A ∈ U ∧ ∀ s, s ∈ A → ∃ y, y ∈ X ∧ ∃ z, z ∈ X ∧ (y = app f s ∧ z = app g s ∧ y ∈ z)) :=
    fun f g hf hg => by
      rw [hm (by prove_def)]
      refine exists_congr fun A => and_congr_right fun hA => forall₂_congr fun s hs => ?_
      have h := hU.subset A hA s hs
      exact ⟨fun h' => ⟨_, hf.app_mem h, _, hg.app_mem h, rfl, rfl, h'⟩,
        fun ⟨y, _, z, _, h, h', h''⟩ => h ▸ h' ▸ h''⟩
  constructor
  · intro h
    obtain ⟨-, hX, hF, -, hY, hπ, hs, he, hm⟩ := h ∅
    have hF' : F = funcs κ X := SetModel.ext fun f => by
      rw [mem_funcs]
      exact ⟨hF f, (h f).2.2.2.1⟩
    subst hF'
    refine ⟨hX, rfl, hY, hπ, fun y hy => ?_, fun f g hf hg => ?_, fun f g hf hg => ?_⟩
    · obtain ⟨f, hf, h3⟩ := hs y hy
      exact ⟨f, mem_funcs.1 hf, h3.symm⟩
    · have hf' := mem_funcs.2 hf
      have hg' := mem_funcs.2 hg
      rw [h1 f g hf hg, ← he f hf' g hg']
      exact ⟨fun h => ⟨_, hπ.app_mem hf', rfl, h⟩, fun ⟨y, _, h, h'⟩ => h ▸ h'⟩
    · have hf' := mem_funcs.2 hf
      have hg' := mem_funcs.2 hg
      rw [h2 f g hf hg, ← hm f hf' g hg']
      exact ⟨fun h => ⟨_, hπ.app_mem hf', _, hπ.app_mem hg', rfl, rfl, h⟩,
        fun ⟨y, _, z, _, h, h', h''⟩ => h ▸ h' ▸ h''⟩
  · rintro ⟨hX, rfl, h⟩ z
    refine ⟨⟨hU.subset, fun α hα => ⟨κ, hS, hα⟩⟩, hX, fun f hf => mem_funcs.1 hf, mem_funcs.2,
      h.trans, h.func, fun y hy => ?_, fun f hf g hg => ?_, fun f hf g hg => ?_⟩
    · obtain ⟨f, hf, h3⟩ := h.surj y hy
      exact ⟨f, mem_funcs.2 hf, h3.symm⟩
    · rw [← h1 f g (mem_funcs.1 hf) (mem_funcs.1 hg), ← h.eq_iff f g (mem_funcs.1 hf)
        (mem_funcs.1 hg)]
      exact ⟨fun ⟨y, _, h, h'⟩ => h ▸ h', fun h' => ⟨_, h.func.app_mem hf, rfl, h'⟩⟩
    · rw [← h2 f g (mem_funcs.1 hf) (mem_funcs.1 hg), ← h.mem_iff f g (mem_funcs.1 hf)
        (mem_funcs.1 hg)]
      exact ⟨fun ⟨y, _, z, _, h, h', h''⟩ => h ▸ h' ▸ h'',
        fun h' => ⟨_, h.func.app_mem hf, _, h.func.app_mem hg, rfl, rfl, h'⟩⟩

theorem setUltMat_eq {U κ κ' X F π Y : V} (hU : IsUF U κ) (h : ∀ z, SetUltMat U κ' X F π Y z) :
    κ' = κ := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h ∅
  refine SetModel.ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
  · obtain ⟨A, hA, h3⟩ := h2 α hα
    exact hU.subset A hA α h3
  · rcases hU.ultra κ (Subset.refl _) with h3 | h3
    · exact h1 κ h3 α hα
    · have h4 : κ \ κ = (∅ : V) := SetModel.ext fun x =>
        ⟨fun hx => ((mem_sdiff.1 hx).2 (mem_sdiff.1 hx).1).elim, fun hx => (notMem_empty x hx).elim⟩
      exact (hU.empty_notMem (h4 ▸ h3)).elim

/-- **Definability of the ultrapower** (`txt:1.3-sigma2`). The classes `M_U` and `j_U` are
`Σ₂`-definable from the parameter `U`: one `Σ₂` formula defines `M_U`, and one defines the graph of
`j_U`, for all models of ZFC and all `κ`-complete ultrafilters `U` on uncountable regular cardinals
`κ`. -/
theorem text1_3_sigma2 :
    (∃ φ : L.BoundedFormula Empty 2, IsSigma2 φ ∧
      ∀ (V : Type u) [L.Structure V] [IsZFC V] (U κ : V), omega ∈ κ → IsUF U κ → IsCompl U κ κ →
        ∀ y, φ.Realize Empty.elim ![U, y] ↔ Ult U κ y) ∧
    ∃ φ : L.BoundedFormula Empty 3, IsSigma2 φ ∧
      ∀ (V : Type u) [L.Structure V] [IsZFC V] (U κ : V), omega ∈ κ → IsUF U κ → IsCompl U κ κ →
        ∀ x y, φ.Realize Empty.elim ![U, x, y] ↔ y = jUlt U κ x := by
  have h1 : S2 fun (A : ZModel.{u}) (c : Fin 2 → A) => ∃ κ X F π Y : A, ∀ z,
      SetUltMat (c 0) κ X F π Y z ∧ c 1 ∈ Y := by
    refine .ex (.ex (.ex (.ex (.ex (P1.s2 (.all (D0.p1 ?_)))))))
    exact (D0.and (D0.setUltMat.rename ![0, 2, 3, 4, 5, 6, 7]) (by prove_d0) :
      D0 fun A (c : Fin 8 → A) => SetUltMat (c 0) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) ∧
        c 1 ∈ c 6).congr fun _ _ => Iff.rfl
  have h2 : S2 fun (A : ZModel.{u}) (c : Fin 3 → A) => ∃ κ X F π Y : A, ∀ z,
      SetUltMat (c 0) κ X F π Y z ∧ c 1 ∈ X ∧
        ∃ k, k ∈ F ∧ ((∀ s, s ∈ κ → c 1 = app k s) ∧ c 2 = app π k) := by
    refine .ex (.ex (.ex (.ex (.ex (P1.s2 (.all (D0.p1 ?_)))))))
    exact (D0.and (D0.setUltMat.rename ![0, 3, 4, 5, 6, 7, 8]) (by prove_d0) :
      D0 fun A (c : Fin 9 → A) => SetUltMat (c 0) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) ∧
        (c 1 ∈ c 4 ∧ ∃ k, k ∈ c 5 ∧ ((∀ s, s ∈ c 3 → c 1 = app k s) ∧ c 2 = app (c 6) k))).congr
          fun _ _ => Iff.rfl
  obtain ⟨φ, hφ, h1⟩ := h1
  obtain ⟨ψ, hψ, h2⟩ := h2
  refine ⟨⟨φ, hφ, fun V _ _ U κ hω hU hc y => ?_⟩, ψ, hψ, fun V _ _ U κ hω hU hc x y => ?_⟩
  · have h3 := text1_3_setUlt hω hU hc
    refine (h1 ⟨V⟩ ![U, y]).symm.trans ((h3.2 y).trans ?_).symm
    constructor
    · rintro ⟨X, π, Y, hX, h4, h5⟩
      exact ⟨κ, X, _, π, Y, fun z => ⟨(setUltMat_iff hU).2 ⟨hX, rfl, h4⟩ z, h5⟩⟩
    · rintro ⟨κ', X, F, π, Y, h4⟩
      obtain rfl := setUltMat_eq hU fun z => (h4 z).1
      obtain ⟨hX, -, h5⟩ := (setUltMat_iff hU).1 fun z => (h4 z).1
      exact ⟨X, π, Y, hX, h5, (h4 ∅).2⟩
  · have h3 := text1_3_setUlt hω hU hc
    refine (h2 ⟨V⟩ ![U, x, y]).symm.trans (Iff.symm ?_)
    constructor
    · rintro rfl
      have hO := isTrans_Vs (isOrd_rk x).succ
      obtain ⟨π, h4, -, h5⟩ := h3.1 _ hO
      have hx := mem_Vs_succ_rk x
      have hf : IsFunc (constFn κ x) κ (Vs (succ (rk x))) :=
        (isFn_constFn κ x).isFunc fun s hs => by rwa [app_constFn hs]
      exact ⟨κ, _, _, π, _, fun z => ⟨(setUltMat_iff hU).2 ⟨hO, rfl, h4⟩ z, hx, constFn κ x,
        mem_funcs.2 hf, fun s hs => (app_constFn hs).symm, h5 x hx⟩⟩
    · rintro ⟨κ', X, F, π, Y, h4⟩
      obtain rfl := setUltMat_eq hU fun z => (h4 z).1
      obtain ⟨hX, rfl, h5⟩ := (setUltMat_iff hU).1 fun z => (h4 z).1
      obtain ⟨-, hx, k, hk, h6, h7⟩ := h4 ∅
      obtain ⟨π', -, h8, h9⟩ := h3.1 X hX
      obtain ⟨rfl, -⟩ := h8 π Y h5
      have h10 : k = constFn κ' x := (mem_funcs.1 hk).isFn.ext (isFn_constFn κ' x) fun s hs => by
        rw [app_constFn hs]
        exact (h6 s hs).symm
      exact (h7.trans (congrArg _ h10)).trans (h9 x hx).symm

/-- The identity function represents an upper bound of `κ` below `j_U(κ)`. -/
theorem lc_subset_id {U κ : V} (hO : IsOrd κ) (hω : omega ∈ κ) (hU : IsUF U κ)
    (hu : IsUniform U κ) (hc : IsCompl U κ κ) : κ ⊆ cl U κ (lam κ fun s => s) := fun α hα => by
  have h1 := hU.isCompleteUltrafilter hc hω
  have hid : IsFn (lam κ fun s => s) κ := isFn_lam _
  have h2 := (jUlt_mem_cl_iff h1 hid (x := α)).2
    (h1.ae_mono (hu α hα) fun s hs h => by rwa [app_lam hs])
  rwa [lc_jUlt_fix hU hc hω hO hα] at h2

theorem lc_mem_jUlt {U κ : V} (hO : IsOrd κ) (hω : omega ∈ κ) (hU : IsUF U κ)
    (hu : IsUniform U κ) (hc : IsCompl U κ κ) : κ ∈ jUlt U κ κ := by
  have h1 := hU.isCompleteUltrafilter hc hω
  exact hO.mem_of_subset_of_mem ((isEmbedding_jUlt h1).lc_isOrd_map hO)
    (lc_subset_id hO hω hU hu hc) ((lc_mem_iff_id_mem h1 (Subset.refl _)).1 h1.self_mem)

/-- **The critical point of `j_U`** (`txt:1.3-crit`). Let `U` be a `κ`-complete non-principal
ultrafilter on the uncountable regular cardinal `κ`. Then `j_U(α) = α` for all `α < κ`, and
`j_U(κ) > κ`. So `κ` is the critical point of `j_U`. -/
theorem text1_3_crit {U κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsUF U κ)
    (hn : IsNonprincipal U κ) (hc : IsCompl U κ κ) :
    (∀ α, α ∈ κ → jUlt U κ α = α) ∧ κ ∈ jUlt U κ κ ∧ IsCritP (jUlt U κ) κ := by
  have h1 : ∀ α, α ∈ κ → jUlt U κ α = α := fun α hα => lc_jUlt_fix hU hc hω hκ.1.1 hα
  have h2 := lc_mem_jUlt hκ.1.1 hω hU (text1_3_uniform hκ hU hn hc) hc
  exact ⟨h1, h2, hκ.1.1, h1, fun h => mem_irrefl κ (by rwa [h] at h2)⟩

/-- The ultrafilter `W = {X ⊆ κ | κ ∈ j_U(X)}` is the ultrafilter derived from `j_U` and `κ`. -/
theorem derW_eq (U κ : V) : derW U κ = derUF (jUlt U κ) κ κ := rfl

/-- The properties of the derived ultrafilter, for a uniform ultrafilter `U`. -/
theorem lc_derW {U κ : V} (hO : IsOrd κ) (hω : omega ∈ κ) (hU : IsUF U κ) (hu : IsUniform U κ)
    (hc : IsCompl U κ κ) :
    IsUF (derW U κ) κ ∧ IsCompl (derW U κ) κ κ ∧ IsUniform (derW U κ) κ := by
  have hj := isEmbedding_jUlt (hU.isCompleteUltrafilter hc hω)
  have h1 := lc_mem_jUlt hO hω hU hu hc
  have h2 : ∀ α, α ∈ κ → jUlt U κ α = α := fun α hα => lc_jUlt_fix hU hc hω hO hα
  refine ⟨hj.isUF_derUF h1, hj.isCompl_derUF h1 hO h2, fun α hα => ?_⟩
  have hm : ∀ β, β ∈ sep κ (fun β => α ∈ β) ↔ β ∈ κ ∧ α ∈ β := fun β => mem_sep
  refine hj.mem_derUF.2 ⟨fun β hβ => ((hm β).1 hβ).1, ?_⟩
  exact (hj.lc_d0_iff (P := fun _ c => ∀ β, β ∈ c 0 → c 1 ∈ β → β ∈ c 2) (by prove_d0)
    ![κ, α, sep κ fun β => α ∈ β]).2 (fun β hβ h => (hm β).2 ⟨hβ, h⟩) κ h1
      ((h2 α hα).symm ▸ hα : jUlt U κ α ∈ κ)

/-- The derived ultrafilter and regressive functions, for a uniform ultrafilter `U`. -/
theorem lc_derW_regressive {U κ f : V} (hO : IsOrd κ) (hω : omega ∈ κ) (hU : IsUF U κ)
    (hu : IsUniform U κ) (hc : IsCompl U κ κ) (h : sep κ (fun α => app f α ∈ α) ∈ derW U κ) :
    app (jUlt U κ f) κ ∈ κ ∧
      sep κ (fun α => app f α = app (jUlt U κ f) κ) ∈ derW U κ := by
  have hj := isEmbedding_jUlt (hU.isCompleteUltrafilter hc hω)
  have h1 := lc_mem_jUlt hO hω hU hu hc
  have hm : ∀ α, α ∈ sep κ (fun α => app f α ∈ α) ↔ α ∈ κ ∧ app f α ∈ α := fun β => mem_sep
  have h2 : app (jUlt U κ f) κ ∈ κ := by
    have hP : D0 fun A (c : Fin 2 → A) => ∀ σ, σ ∈ c 0 → app (c 1) σ ∈ σ :=
      (D0.ball ⟨_, fun _ _ => rfl⟩ (.bex (P := fun A (c : Fin 3 → A) y => y = app (c 1) (c 2))
        (f := fun A (c : Fin 3 → A) => c 2) ⟨_, fun _ _ => rfl⟩ (by prove_d0)) :
          D0 fun A (c : Fin 2 → A) => ∀ σ, σ ∈ c 0 → ∃ y, y ∈ σ ∧ y = app (c 1) σ).congr
          fun A c => by simp
    exact (hj.lc_d0_iff hP ![sep κ fun α => app f α ∈ α, f]).2 (fun α hα => ((hm α).1 hα).2) κ
      (hj.mem_derUF.1 h).2
  refine ⟨h2, ?_⟩
  generalize he : app (jUlt U κ f) κ = α₀ at h2 ⊢
  have hm' : ∀ α, α ∈ sep κ (fun α => app f α = α₀) ↔ α ∈ κ ∧ app f α = α₀ := fun β => mem_sep
  refine hj.mem_derUF.2 ⟨fun β hβ => ((hm' β).1 hβ).1, ?_⟩
  exact (hj.lc_d0_iff (P := fun _ c => ∀ β, β ∈ c 0 → c 2 = app (c 1) β → β ∈ c 3) (by prove_d0)
    ![κ, f, α₀, sep κ fun α => app f α = α₀]).2 (fun β hβ h => (hm' β).2 ⟨hβ, h.symm⟩) κ h1
      ((lc_jUlt_fix hU hc hω hO h2).trans he.symm)

/-- **The derived ultrafilter** (`txt:1.3-derived`). Let `U` be a `κ`-complete non-principal
ultrafilter on the uncountable regular cardinal `κ`. Then `W = {X ⊆ κ | κ ∈ j_U(X)}` is a
`κ`-complete uniform ultrafilter on `κ`. -/
theorem text1_3_derived {U κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsUF U κ)
    (hn : IsNonprincipal U κ) (hc : IsCompl U κ κ) :
    IsUF (derW U κ) κ ∧ IsCompl (derW U κ) κ κ ∧ IsUniform (derW U κ) κ := by
  exact lc_derW hκ.1.1 hω hU (text1_3_uniform hκ hU hn hc) hc

/-- **Regressive functions** (`txt:1.3-regressive`). Let `W = {X ⊆ κ | κ ∈ j_U(X)}`, and let
`f : κ → κ` be a function with `{α < κ | f(α) < α} ∈ W`. Then `α₀ = j_U(f)(κ)` is less than `κ`, and
`{α < κ | f(α) = α₀} ∈ W`. -/
theorem text1_3_regressive {U κ f : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsUF U κ)
    (hn : IsNonprincipal U κ) (hc : IsCompl U κ κ) (_hf : IsFunc f κ κ)
    (h : sep κ (fun α => app f α ∈ α) ∈ derW U κ) :
    app (jUlt U κ f) κ ∈ κ ∧
      sep κ (fun α => app f α = app (jUlt U κ f) κ) ∈ derW U κ := by
  exact lc_derW_regressive hκ.1.1 hω hU (text1_3_uniform hκ hU hn hc) hc h

/-- **Lemma 1.17** (`lem:1.17`). A normal ultrafilter on the uncountable regular cardinal `κ` is
`κ`-complete.

Otherwise some `Z ⊆ U` of size `γ < κ` has `⋂ Z ∉ U`. For almost all `α` choose `A_α ∈ Z` with
`α ∉ A_α`. With `Z` enumerated by ordinals below `γ`, the map `α ↦ A_α` is regressive on the ordinals
above `γ`, and so it is constant on a set `B ∈ U`. Its value `A ∈ U` is disjoint from `B`. -/
theorem lemma1_17 {U κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsNormalUF U κ) :
    IsCompl U κ κ := by
  obtain ⟨hUF, hu, hn⟩ := hU
  have hO := hκ.1.1
  intro Z hZ ⟨γ, hγ, e, he, hinj⟩
  by_contra hne
  have h1 := (hUF.ultra (interIn κ Z) fun x hx => (mem_interIn.1 hx).1).resolve_left hne
  have h2 := hUF.inter _ _ h1 (hu γ hγ)
  generalize hB : κ \ interIn κ Z ∩ sep κ (fun β => γ ∈ β) = B at h2
  have hBm : ∀ α, α ∈ B → α ∈ κ ∧ γ ∈ α ∧ ∃ A, A ∈ Z ∧ α ∉ A := fun α hα => by
    obtain ⟨h3, h4⟩ := mem_inter.1 (hB ▸ hα)
    obtain ⟨h5, h6⟩ := mem_sdiff.1 h3
    refine ⟨h5, ((mem_sep (P := fun β => γ ∈ β)).1 h4).2, ?_⟩
    by_contra h7
    push Not at h7
    exact h6 (mem_interIn.2 ⟨h5, h7⟩)
  -- choose an element of `Z` that omits `α`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun α A => A ∈ Z ∧ α ∉ A) B fun α hα => (hBm α hα).2.2
  obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun α y => y ∈ κ ∧ (α ∈ B → y = app e (app g α))) κ
    fun α _ => by
      by_cases h3 : α ∈ B
      · exact ⟨_, hO.trans (he.app_mem (hg α h3).1) hγ, fun _ => rfl⟩
      · exact ⟨∅, hO.trans empty_mem_omega hω, fun h => (h3 h).elim⟩
  have hfB : ∀ α, α ∈ B → app f α = app e (app g α) := fun α hα => (hf' α (hBm α hα).1).2 hα
  have hm1 : ∀ α, α ∈ sep κ (fun α => app f α ∈ α) ↔ α ∈ κ ∧ app f α ∈ α := fun α => mem_sep
  obtain ⟨α₀, -, h3⟩ := hn f (hf.isFunc fun α hα => (hf' α hα).1) (hUF.mono _ _ h2
    (fun α hα => (hm1 α).2 ⟨(hBm α hα).1, by
      rw [hfB α hα]
      exact (hO.mem (hBm α hα).1).trans (he.app_mem (hg α hα).1) (hBm α hα).2.1⟩)
    fun α hα => ((hm1 α).1 hα).1)
  have hm2 : ∀ α, α ∈ sep κ (fun α => app f α = α₀) ↔ α ∈ κ ∧ app f α = α₀ := fun α => mem_sep
  -- on a set in `U` the choice is constant
  have h4 := hUF.inter _ _ h2 h3
  obtain ⟨α₁, hα₁⟩ : ∃ α, α ∈ B ∩ sep κ (fun α => app f α = α₀) := by
    by_contra h5
    push Not at h5
    exact hUF.empty_notMem ((SetModel.ext fun z => ⟨fun hz => (h5 z hz).elim,
      fun hz => (notMem_empty z hz).elim⟩ : B ∩ sep κ (fun α => app f α = α₀) = ∅) ▸ h4)
  obtain ⟨h5, h6⟩ := mem_inter.1 hα₁
  have h7 := hUF.inter _ _ h4 (hZ _ (hg α₁ h5).1)
  refine hUF.empty_notMem ((SetModel.ext fun z => ⟨fun hz => ?_,
    fun hz => (notMem_empty z hz).elim⟩ : B ∩ sep κ (fun α => app f α = α₀) ∩ app g α₁ = ∅) ▸ h7)
  obtain ⟨h8, h9⟩ := mem_inter.1 hz
  obtain ⟨h10, h11⟩ := mem_inter.1 h8
  have h12 : app g z = app g α₁ := hinj _ _ (hg z h10).1 (hg α₁ h5).1 (by
    rw [← hfB z h10, ← hfB α₁ h5, ((hm2 _).1 h11).2, ((hm2 _).1 h6).2])
  exact ((hg z h10).2 (h12 ▸ h9)).elim

/-- **The derived ultrafilter is normal** (`txt:1.3-normal`). Let `U` be a `κ`-complete uniform
ultrafilter on the uncountable regular cardinal `κ`. Then `W = {X ⊆ κ | κ ∈ j_U(X)}` is a normal
ultrafilter on `κ`, and `W = U` if and only if `U` is a normal ultrafilter on `κ`. -/
theorem text1_3_normal {U κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsUF U κ)
    (hu : IsUniform U κ) (hc : IsCompl U κ κ) :
    IsNormalUF (derW U κ) κ ∧ (derW U κ = U ↔ IsNormalUF U κ) := by
  have hO := hκ.1.1
  have h1 := lc_derW hO hω hU hu hc
  have h2 : IsNormalUF (derW U κ) κ := ⟨h1.1, h1.2.2, fun f _ h =>
    ⟨_, lc_derW_regressive hO hω hU hu hc h⟩⟩
  refine ⟨h2, fun h => h ▸ h2, fun ⟨_, _, hn⟩ => ?_⟩
  have h3 := hU.isCompleteUltrafilter hc hω
  have hid : IsFn (lam κ fun s => s) κ := isFn_lam _
  -- if `U` is normal, then the identity function represents `κ`
  have h4 : cl U κ (lam κ fun s => s) = κ := by
    refine SetModel.ext fun z => ⟨fun hz => ?_, lc_subset_id hO hω hU hu hc z⟩
    obtain ⟨f, hf, h4, rfl⟩ := (mem_cl h3 hid).1 hz
    have h5 : AE U κ fun s => app f s ∈ s := h3.ae_mono h4 fun s hs h => by rwa [app_lam hs] at h
    have h0 : (∅ : V) ∈ κ := hO.trans empty_mem_omega hω
    obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun s y => y ∈ κ ∧ (app f s ∈ s → y = app f s)) κ
      fun s hs => by
        by_cases h6 : app f s ∈ s
        · exact ⟨_, hO.trans h6 hs, fun _ => rfl⟩
        · exact ⟨∅, h0, fun h => (h6 h).elim⟩
    obtain ⟨α₀, hα₀, h6⟩ := hn g (hg.isFunc fun s hs => (hg' s hs).1)
      (h3.ae_mono h5 fun s hs h => (hg' s hs).2 h ▸ h)
    have h7 : AE U κ fun s => app f s = α₀ := h3.ae_mono (h3.ae_and h5 h6) fun s hs h =>
      ((hg' s hs).2 h.1).symm.trans h.2
    rw [(cl_eq_jUlt_iff h3 hf).2 h7, lc_jUlt_fix hU hc hω hO hα₀]
    exact hα₀
  refine SetModel.ext fun A => ?_
  rw [derW_eq, (isEmbedding_jUlt h3).mem_derUF]
  constructor
  · rintro ⟨h5, h6⟩
    exact (lc_mem_iff_id_mem h3 h5).2 (h4.symm ▸ h6)
  · intro h5
    have h6 := hU.subset A h5
    have h7 := (lc_mem_iff_id_mem h3 h6).1 h5
    rw [h4] at h7
    exact ⟨h6, h7⟩

end Woodin2019
