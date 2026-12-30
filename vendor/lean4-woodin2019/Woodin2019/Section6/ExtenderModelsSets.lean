module

public import Woodin2019.Section1.ExtendersLimit

/-!
# Restrictions of ultrapower embeddings to sets

Let `E` be an `N`-extender of length `η` with the ultrapower embedding `j : N → M`, let `η̄` be the least
ordinal with `η ≤ j(η̄)`, and let `T` be an initial segment of `N`. The restriction `J = j ↾ T` has
properties that are expressed by bounded formulas in the sets `J`, `T`, `[η̄]^{<ω}`, `[η]^{<ω}` and `E`,
and that determine the values `J(f)(s)`.

* `IsUltSet J T B S E`: these properties, for `B = [η̄]^{<ω}` and `S = [η]^{<ω}`.
* `D1.isUltSet`: they are absolute, and elementary embeddings preserve them.
* `IsUltExt.isUltSet`: the restriction of `j` has them.
* `IsUltSet.eq`: two sets `J` and `J'` with these properties take the same values `J(f)(s) = J'(f)(s)`
  for the functions `f : B → a` in both domains, if the domains contain the same functions `B → a`, for a
  transitive set `a`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The function `J` with domain `T` behaves as the restriction to `T` of the ultrapower embedding by the
extender `E`, whose measures `E_s`, for `s ∈ S`, are on the set `B`. -/
structure IsUltSet (J T B S E : V) : Prop where
  los : ∀ f, f ∈ T → ∀ g, g ∈ T → ∀ s, s ∈ S → ∀ t, t ∈ S →
    (app (app J f) s ∈ app (app J g) t ↔
      sep B (fun a => app f (posMap (s ∪ t) s a) ∈ app g (posMap (s ∪ t) t a)) ∈ app E (s ∪ t))
  rep : ∀ a, a ∈ T → ∀ y, y ∈ app J a → ∃ f, f ∈ T ∧ IsFunc f B a ∧ ∃ s, s ∈ S ∧ y = app (app J f) s
  mem : ∀ a, a ∈ T → ∀ f, f ∈ T → IsFunc f B a → ∀ s, s ∈ S → app (app J f) s ∈ app J a
  trans : ∀ a, a ∈ T → IsTrans a → IsTrans (app J a)
  comp : ∀ h, h ∈ T → ∀ f, f ∈ T → ∀ g, g ∈ T → IsFn g B → (∀ a, a ∈ B → app g a = app h (app f a)) →
    ∀ s, s ∈ S → app (app J g) s = app (app J h) (app (app J f) s)

theorem isUltSet_iff {J T B S E : V} : IsUltSet J T B S E ↔
    (∀ f, f ∈ T → ∀ g, g ∈ T → ∀ s, s ∈ S → ∀ t, t ∈ S →
      (app (app J f) s ∈ app (app J g) t ↔ sep B (fun a =>
        app f (posMap (s ∪ t) s a) ∈ app g (posMap (s ∪ t) t a)) ∈ app E (s ∪ t))) ∧
    (∀ a, a ∈ T → ∀ y, y ∈ app J a → ∃ f, f ∈ T ∧ IsFunc f B a ∧ ∃ s, s ∈ S ∧ y = app (app J f) s) ∧
    (∀ a, a ∈ T → ∀ f, f ∈ T → IsFunc f B a → ∀ s, s ∈ S → app (app J f) s ∈ app J a) ∧
    (∀ a, a ∈ T → IsTrans a → IsTrans (app J a)) ∧
    ∀ h, h ∈ T → ∀ f, f ∈ T → ∀ g, g ∈ T → IsFn g B → (∀ a, a ∈ B → app g a = app h (app f a)) →
      ∀ s, s ∈ S → app (app J g) s = app (app J h) (app (app J f) s) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

end Defs

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.posMap ?_ ?_ ?_)

/-- The property `IsUltSet` is `Δ₁`. -/
theorem D1.isUltSet : D1.{u} fun A (c : Fin 5 → A) => IsUltSet (c 0) (c 1) (c 2) (c 3) (c 4) :=
  (by prove_s1 : D1.{u} fun A (c : Fin 5 → A) => _).congr fun _ _ => isUltSet_iff

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {E η : V}

/-- Two restrictions of ultrapower embeddings by one extender have the same values at functions
`f : B → a`, if their domains contain the same functions of this kind and `a` is transitive. -/
theorem IsUltSet.eq {J T J' T' B S E a : V} (h : IsUltSet J T B S E) (h' : IsUltSet J' T' B S E)
    (ha : a ∈ T) (ha' : a ∈ T') (hat : IsTrans a) (hf : ∀ f, IsFunc f B a → (f ∈ T ↔ f ∈ T')) :
    ∀ f, f ∈ T → IsFunc f B a → ∀ s, s ∈ S → app (app J f) s = app (app J' f) s := by
  suffices key : ∀ x f s, f ∈ T → IsFunc f B a → s ∈ S → x = app (app J f) s → app (app J' f) s = x from
    fun f h1 h2 s hs => (key _ f s h1 h2 hs rfl).symm
  intro x
  refine mem_induction (P := fun x => ∀ f s, f ∈ T → IsFunc f B a → s ∈ S → x = app (app J f) s →
    app (app J' f) s = x) (by prove_def) (fun x ih f s h1 h2 hs hx => ?_) x
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨g, h3, h4, t, ht, rfl⟩ := h'.rep a ha' z
      (h'.trans a ha' hat _ (h'.mem a ha' f ((hf f h2).1 h1) h2 s hs) _ hz)
    have h5 : app (app J g) t ∈ x := hx ▸ (h.los g ((hf g h4).2 h3) f h1 t ht s hs).2
      ((h'.los g h3 f ((hf f h2).1 h1) t ht s hs).1 hz)
    rwa [ih _ h5 g t ((hf g h4).2 h3) h4 ht rfl]
  · obtain ⟨g, h3, h4, t, ht, rfl⟩ := h.rep a ha z (h.trans a ha hat _ (hx ▸ h.mem a ha f h1 h2 s hs) _ hz)
    rw [← ih _ hz g t h3 h4 ht rfl]
    exact (h'.los g ((hf g h4).1 h3) f ((hf f h2).1 h1) t ht s hs).2
      ((h.los g h3 f h1 t ht s hs).1 (hx ▸ hz))

/-- The function `b ↦ f(b)` on `B`, with the value `a₀` in place of the values `f(b)` that are not in
`a`. -/
noncomputable def buFix {V : Type u} [L.Structure V] [IsZF V] (B f a a₀ : V) : V :=
  lam B fun b => sUnion (sep a fun v => app f b ∈ a ∧ v = app f b ∨ ¬ app f b ∈ a ∧ v = a₀)

theorem S1T.buFix : S1T.{u} fun A (c : Fin 4 → A) => buFix (c 0) (c 1) (c 2) (c 3) := by
  unfold Woodin2019.buFix; prove_s1

theorem app_buFix {B f a a₀ b : V} (ha₀ : a₀ ∈ a) (hb : b ∈ B) : (app (buFix B f a a₀) b ∈ a) ∧
    (app f b ∈ a → app (buFix B f a a₀) b = app f b) := by
  have h1 : ∀ v, v ∈ a → sep a (fun w => w = v) = upair v v := fun v hv => SetModel.ext fun w => by
    rw [mem_sep, mem_upair, or_self]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
  have h2 : app (buFix B f a a₀) b = sUnion (sep a fun v => app f b ∈ a ∧ v = app f b ∨
    ¬ app f b ∈ a ∧ v = a₀) := app_lam hb (by prove_def)
  by_cases h3 : app f b ∈ a
  · have h4 : app (buFix B f a a₀) b = app f b := by
      simp only [h2, h3, true_and, not_true_eq_false, false_and, or_false, h1 _ h3, lc_sUnion_singleton]
    exact ⟨h4 ▸ h3, fun _ => h4⟩
  · refine ⟨?_, fun h => (h3 h).elim⟩
    simp only [h2, h3, not_false_eq_true, true_and, false_and, false_or, h1 _ ha₀, lc_sUnion_singleton]
    exact ha₀

/-- Every element of `j(a)`, for `a ∈ N`, is `j(f)(s)` for a function `f ∈ N` with values in `a`. -/
theorem IsUltExt.exists_rep_mem (hU : IsUltExt N E η j M) (hN : IsInnerModel N) {a y : V} (ha : N a)
    (hy : y ∈ j a) : ∃ f s, N f ∧ IsFunc f (fins (lenBase j η)) a ∧ s ∈ fins η ∧ y = app (j f) s := by
  have hM := hU.isInnerModel hN
  obtain ⟨hB, hBj, hsub⟩ := lc_fins_base hU.emb hN hM hU.isOrd
  obtain ⟨f, s, hf, -, hs, rfl⟩ := hU.exists_rep y (hM.trans _ _ (hU.emb.mem a ha) hy)
  have h0 : ∃ a₀, a₀ ∈ a := by
    by_contra h1
    have h2 : a = ∅ := eq_empty_iff.2 fun z hz => h1 ⟨z, hz⟩
    have h3 : j ∅ = ∅ := hU.emb.map_s1T hN hM (f := fun A (_ : Fin 0 → A) => ∅) (by prove_s1)
      (fun i => i.elim0) fun i => i.elim0
    rw [h2, h3] at hy
    exact notMem_empty _ hy
  obtain ⟨a₀, h0⟩ := h0
  have h0N := hN.trans _ _ ha h0
  refine ⟨buFix (fins (lenBase j η)) f a a₀, s, hN.s1T_mem₄ S1T.buFix hB hf ha h0N, ?_, hs, ?_⟩
  · exact (isFn_lam _ (by prove_def)).isFunc fun b hb => (app_buFix h0 hb).1
  · rw [hU.emb.map_s1T₄ hN hM S1T.buFix hB hf ha h0N]
    exact ((app_buFix ((hU.emb.mem_iff hN hM h0N ha).2 h0) (hBj ▸ hsub s hs)).2 hy).symm

/-- The restriction of the ultrapower embedding by `E` to a transitive set `T ∈ N` with enough closure. -/
theorem IsUltExt.isUltSet (hU : IsUltExt N E η j M) (hN : IsInnerModel N) {T : V}
    (hT : ∀ x, x ∈ T → N x) (hcl : ∀ a, a ∈ T → ∀ f, N f → IsFunc f (fins (lenBase j η)) a → f ∈ T) :
    IsUltSet (lam T j) T (fins (lenBase j η)) (fins η) E := by
  have hM := hU.isInnerModel hN
  have hη := hU.isOrd
  have hjd : DT fun c : Fin 1 → V => j (c 0) := hU.emb.def_j
  obtain ⟨hB, hBj, hsub⟩ := lc_fins_base hU.emb hN hM hη
  obtain ⟨hl, hl1, -⟩ := lc_lenBase hU.emb hN hM hη
  have hsB : ∀ s, s ∈ fins η → s ∈ j (fins (lenBase j η)) := fun s hs => hBj ▸ hsub s hs
  have hJ : ∀ {x}, x ∈ T → app (lam T j) x = j x := fun hx => app_lam hx hjd
  refine ⟨fun f hf g hg s hs t ht => ?_, fun a ha y hy => ?_, fun a ha f hf hfa s hs => ?_,
    fun a ha hat => ?_, fun h hh f hf g hg hgB hgh s hs => ?_⟩
  · have hu := union_mem_fins hs ht
    obtain ⟨h1, h2⟩ := lc_app_extPull hN hη hU.emb hM hl hl1 hu
      (fun z hz => mem_union.2 (.inl hz) : s ⊆ s ∪ t) (hT f hf)
    obtain ⟨h3, h4⟩ := lc_app_extPull hN hη hU.emb hM hl hl1 hu
      (fun z hz => mem_union.2 (.inr hz) : t ⊆ s ∪ t) (hT g hg)
    have hF : S1T.{u} fun A (c : Fin 4 → A) => sep (c 0) fun a => app (c 1) a ∈ app (c 2) a := by prove_s1
    have h5 := hU.emb.map_s1T₄ hN hM (F := fun _ B f g _ => sep B fun a => app f a ∈ app g a) hF hB h1 h3
      hB
    have h6 := hN.s1T_mem₄ (F := fun _ B f g _ => sep B fun a => app f a ∈ app g a) hF hB h1 h3 hB
    have h7 : sep (fins (lenBase j η)) (fun a => app (extPull (lenBase j η) s (s ∪ t) f) a ∈
        app (extPull (lenBase j η) t (s ∪ t) g) a) = sep (fins (lenBase j η)) fun a =>
          app f (posMap (s ∪ t) s a) ∈ app g (posMap (s ∪ t) t a) := SetModel.ext fun a => by
      rw [mem_sep, mem_sep]
      refine and_congr_right fun ha => ?_
      rw [extPull, extPull, app_lam ha (by prove_def), app_lam ha (by prove_def)]
    simp only at h5 h6
    rw [h7] at h5 h6
    rw [hJ hf, hJ hg, hU.eq, lc_app_derExt hU.emb hN hu, h5, mem_sep, h2, h4]
    exact ⟨fun h => ⟨fun z hz => ((mem_sep).1 hz).1, h6, hsB _ hu, h⟩, fun h => h.2.2.2⟩
  · rw [hJ ha] at hy
    obtain ⟨f, s, h1, h2, h3, h4⟩ := hU.exists_rep_mem hN (hT a ha) hy
    have h5 := hcl a ha f h1 h2
    exact ⟨f, h5, h2, s, h3, by rw [hJ h5, h4]⟩
  · rw [hJ hf, hJ ha]
    refine IsFunc.app_mem ?_ (hsB s hs)
    exact (hU.emb.d1_iff hN hM (P := fun A (c : Fin 3 → A) => IsFunc (c 0) (c 1) (c 2)) (by prove_s1)
      ![f, _, a] fun i => by fin_cases i <;> [exact hT f hf; exact hB; exact hT a ha]).2 hfa
  · rw [hJ ha]
    exact (hU.emb.d1_iff hN hM (P := fun A (c : Fin 1 → A) => IsTrans (c 0)) (by prove_s1)
      ![a] fun i => by fin_cases i; exact hT a ha).2 hat
  · rw [hJ hh, hJ hf, hJ hg]
    exact (hU.emb.d1_iff hN hM (P := fun A (c : Fin 4 → A) => ∀ a, a ∈ c 0 →
      app (c 1) a = app (c 2) (app (c 3) a)) (by prove_s1) ![_, g, h, f] fun i => by
        fin_cases i <;> [exact hB; exact hT g hg; exact hT h hh; exact hT f hf]).2 hgh s (hsB s hs)

end Woodin2019
