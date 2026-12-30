module

public import SetModel.Embeddings.CompleteUltrapower
public import Woodin2019.Section1.LargeCardinals

/-!
# Łoś's theorem for a directed system of ultrapowers (Section 1.4)

An extender gives ultrafilters `U_a` on one set `D`, for the elements `a` of an index class. The functions
`f` on `D` are compared modulo `U_a`, and the ultrapowers by two of the ultrafilters embed in the
ultrapower by a third one.

* `IsUltSys D I U r M`: the transitive class `M` is the limit of these ultrapowers, and `r f a` is the
  element of `M` that the function `f` represents in the ultrapower by `U_a`.
* `IsUltSys.los`: **Łoś's theorem**.
* `IsUltSys.isEmbedding`: the map that sends `x` to the element represented by the constant function with
  value `x` is an elementary embedding of the universe in `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The transitive class `M` is the limit of the ultrapowers of the universe by the ultrafilters `U a` on
`D`, where `a` satisfies `I`, and `r f a` is the element of `M` that the function `f` on `D` represents in
the ultrapower by `U a`. The system is directed: for `a` and `b` there are `d` and functions `p` and `q` on
`D` such that `r f a = r (f ∘ p) d` and `r f b = r (f ∘ q) d` for all `f`. -/
structure IsUltSys (D : V) (I : V → Prop) (U : V → V) (r : V → V → V) (M : V → Prop) : Prop where
  def_r : DT fun c : Fin 2 → V => r (c 0) (c 1)
  def_M : DP fun c : Fin 1 → V => M (c 0)
  trans : ∀ x y, M x → y ∈ x → M y
  uf : ∀ a, I a → IsUF (U a) D
  mem : ∀ y, M y ↔ ∃ f a, IsFn f D ∧ I a ∧ y = r f a
  eq_iff : ∀ f g a, IsFn f D → IsFn g D → I a →
    (r f a = r g a ↔ sep D (fun s => app f s = app g s) ∈ U a)
  mem_iff : ∀ f g a, IsFn f D → IsFn g D → I a →
    (r f a ∈ r g a ↔ sep D (fun s => app f s ∈ app g s) ∈ U a)
  directed : ∀ a b, I a → I b → ∃ d p q, I d ∧ IsFunc p D D ∧ IsFunc q D D ∧
    (∀ f, IsFn f D → r (lam D fun s => app f (app p s)) d = r f a) ∧
      ∀ f, IsFn f D → r (lam D fun s => app f (app q s)) d = r f b

/-! ### Sets of an ultrafilter that are given by a property -/

section Sep

variable {U D : V} (hU : IsUF U D) {P Q : V → Prop}

include hU

theorem IsUF.lc_sep_mono (hP : DP fun c : Fin 1 → V => P (c 0))
    (hQ : DP fun c : Fin 1 → V => Q (c 0)) (h : ∀ s, s ∈ D → P s → Q s) (h1 : sep D P ∈ U) :
    sep D Q ∈ U :=
  hU.mono _ _ h1 (fun _ hs => (mem_sep hQ).2 ⟨((mem_sep hP).1 hs).1, h _ ((mem_sep hP).1 hs).1
    ((mem_sep hP).1 hs).2⟩) fun _ hs => ((mem_sep hQ).1 hs).1

theorem IsUF.lc_sep_congr (hP : DP fun c : Fin 1 → V => P (c 0))
    (hQ : DP fun c : Fin 1 → V => Q (c 0)) (h : ∀ s, s ∈ D → (P s ↔ Q s)) :
    sep D P ∈ U ↔ sep D Q ∈ U :=
  ⟨hU.lc_sep_mono hP hQ fun s hs => (h s hs).1, hU.lc_sep_mono hQ hP fun s hs => (h s hs).2⟩

theorem IsUF.lc_univ_mem : D ∈ U := (hU.ultra D (Subset.refl D)).elim id fun h =>
  hU.mono _ _ h (fun _ hs => (mem_sdiff.1 hs).1) (Subset.refl D)

theorem IsUF.lc_sep_and (hP : DP fun c : Fin 1 → V => P (c 0))
    (hQ : DP fun c : Fin 1 → V => Q (c 0)) :
    sep D (fun s => P s ∧ Q s) ∈ U ↔ sep D P ∈ U ∧ sep D Q ∈ U := by
  refine ⟨fun h => ⟨hU.lc_sep_mono (hP.and hQ) hP (fun _ _ h => h.1) h,
    hU.lc_sep_mono (hP.and hQ) hQ (fun _ _ h => h.2) h⟩, fun ⟨h1, h2⟩ =>
      hU.mono _ _ (hU.inter _ _ h1 h2) (fun s hs => ?_) fun s hs => ((mem_sep (hP.and hQ)).1 hs).1⟩
  obtain ⟨h3, h4⟩ := mem_inter.1 hs
  exact (mem_sep (hP.and hQ)).2 ⟨((mem_sep hP).1 h3).1, ((mem_sep hP).1 h3).2, ((mem_sep hQ).1 h4).2⟩

theorem IsUF.lc_sep_exists (hP : DP fun c : Fin 1 → V => P (c 0)) (h : sep D P ∈ U) :
    ∃ s, s ∈ D ∧ P s := by
  by_contra h1
  push Not at h1
  exact hU.empty_notMem ((eq_empty_iff.2 fun s hs => h1 s ((mem_sep hP).1 hs).1
    ((mem_sep hP).1 hs).2) ▸ h)

theorem IsUF.lc_sep_not (hP : DP fun c : Fin 1 → V => P (c 0)) :
    sep D (fun s => ¬ P s) ∈ U ↔ sep D P ∉ U := by
  refine ⟨fun h h1 => ?_, fun h => ?_⟩
  · obtain ⟨s, -, h2, h3⟩ := hU.lc_sep_exists (hP.and hP.not) ((hU.lc_sep_and hP hP.not).2 ⟨h1, h⟩)
    exact h3 h2
  · refine hU.mono _ _ ((hU.ultra (sep D P) fun s hs => ((mem_sep hP).1 hs).1).resolve_left h)
      (fun s hs => ?_) fun s hs => ((mem_sep hP.not).1 hs).1
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
    exact (mem_sep hP.not).2 ⟨h1, fun h3 => h2 ((mem_sep hP).2 ⟨h1, h3⟩)⟩

/-- Two properties that are equivalent on a set of the ultrafilter define sets that both belong to it or
both do not. -/
theorem IsUF.lc_sep_congr_on (hP : DP fun c : Fin 1 → V => P (c 0))
    (hQ : DP fun c : Fin 1 → V => Q (c 0)) {A : V} (hA : A ∈ U) (h : ∀ s, s ∈ A → (P s ↔ Q s)) :
    sep D P ∈ U ↔ sep D Q ∈ U := by
  have key : ∀ {P Q : V → Prop}, DP (fun c : Fin 1 → V => P (c 0)) → DP (fun c : Fin 1 → V => Q (c 0)) →
      (∀ s, s ∈ A → P s → Q s) → sep D P ∈ U → sep D Q ∈ U := fun hP hQ h h1 =>
    hU.mono _ _ (hU.inter _ _ h1 hA) (fun s hs => (mem_sep hQ).2 ⟨((mem_sep hP).1 (mem_inter.1 hs).1).1,
      h s (mem_inter.1 hs).2 ((mem_sep hP).1 (mem_inter.1 hs).1).2⟩) fun _ hs => ((mem_sep hQ).1 hs).1
  exact ⟨key hP hQ fun s hs => (h s hs).1, key hQ hP fun s hs => (h s hs).2⟩

end Sep

namespace IsUltSys

variable {D : V} {I : V → Prop} {U : V → V} {r : V → V → V} {M : V → Prop} (h : IsUltSys D I U r M)

include h

/-- The map `p` of the directed system sends the ultrafilter of `d` to the ultrafilter of `a`. -/
theorem sep_comp {a d p : V} (ha : I a) (hd : I d) (hp : IsFunc p D D)
    (hr : ∀ f, IsFn f D → r (lam D fun s => app f (app p s)) d = r f a) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0)) :
    sep D P ∈ U a ↔ sep D (fun s => P (app p s)) ∈ U d := by
  have hP' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  -- the characteristic function of `P`
  let f := lam D fun s => sep (succ ∅) fun _ => P s
  have h0 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
  have hf : ∀ s, s ∈ D → (app f s = succ ∅ ↔ P s) := fun s hs => by
    rw [app_lam hs (by prove_def)]
    constructor
    · intro h1
      rw [← h1] at h0
      exact ((mem_sep (by prove_def)).1 h0).2
    · exact fun h1 => SetModel.ext fun z => (mem_sep (by prove_def)).trans (and_iff_left h1)
  have hfn : IsFn f D := isFn_lam _ (by prove_def)
  have hcn : IsFn (constFn D (succ ∅)) D := isFn_constFn _ _
  have h1 := h.eq_iff f (constFn D (succ ∅)) a hfn hcn ha
  rw [← hr f hfn, ← hr _ hcn, h.eq_iff _ _ d (isFn_lam _) (isFn_lam _) hd] at h1
  refine ((h.uf a ha).lc_sep_congr hP (by prove_def) fun s hs => ?_).trans (h1.symm.trans
    ((h.uf d hd).lc_sep_congr (by prove_def) (by prove_def) fun s hs => ?_))
  · rw [app_constFn hs, hf s hs]
  · rw [app_lam hs, app_lam hs, app_constFn (hp.app_mem hs), hf _ (hp.app_mem hs)]

/-- **Łoś's theorem.** A formula is true in `M` at the elements represented by the functions `F i` in the
ultrapower by `U a` exactly if it is true at `F i (s)` for almost all `s` with respect to `U a`. -/
theorem los {m : ℕ} (φ : L.BoundedFormula Empty m) : ∀ (F : Fin m → V) (a : V),
    (∀ i, IsFn (F i) D) → I a → (RC M φ (fun i => r (F i) a) ↔
      sep D (fun s => φ.Realize Empty.elim fun i => app (F i) s) ∈ U a) := by
  have hdef : ∀ {m : ℕ} (φ : L.BoundedFormula Empty m) (F : Fin m → V),
      DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i => app (F i) (c 0) := fun φ F =>
    (DP.of_formula φ).subst (t := fun i c => app (F i) (c 0)) fun i => by prove_def
  induction φ with
  | falsum =>
    intro F a _ ha
    refine ⟨fun h => h.elim, fun h1 => ?_⟩
    obtain ⟨s, -, h1⟩ := (h.uf a ha).lc_sep_exists (hdef .falsum F) h1
    exact h1.elim
  | equal t₁ t₂ =>
    intro F a hF ha
    rcases t₁ with (e | i) | ⟨e, -⟩
    · exact e.elim
    · rcases t₂ with (e | k) | ⟨e, -⟩
      · exact e.elim
      · exact h.eq_iff _ _ a (hF i) (hF k) ha
      · exact e.elim
    · exact e.elim
  | rel R ts =>
    cases R
    intro F a hF ha
    have h1 : (RC M (BoundedFormula.rel (L := L) Rel.mem ts) fun i => r (F i) a) ↔
      tv (ts 0) (fun i => r (F i) a) ∈ tv (ts 1) (fun i => r (F i) a) := Iff.rfl
    have h2 : (fun s => (BoundedFormula.rel (L := L) Rel.mem ts).Realize Empty.elim
        fun i => app (F i) s) = fun s => tv (ts 0) (fun i => app (F i) s) ∈
          tv (ts 1) (fun i => app (F i) s) := funext fun s => propext (realize_rel' _ _ _)
    rw [h1, h2]
    generalize ts 0 = t₁, ts 1 = t₂
    rcases t₁ with (e | i) | ⟨e, -⟩
    · exact e.elim
    · rcases t₂ with (e | k) | ⟨e, -⟩
      · exact e.elim
      · exact h.mem_iff _ _ a (hF i) (hF k) ha
      · exact e.elim
    · exact e.elim
  | imp φ ψ ih₁ ih₂ =>
    intro F a hF ha
    have h1 := hdef φ F
    have h2 := hdef ψ F
    have h3 := hdef (φ.imp ψ) F
    have hU := h.uf a ha
    refine (imp_congr (ih₁ F a hF ha) (ih₂ F a hF ha)).trans ⟨fun h4 => ?_, fun h4 h5 => ?_⟩
    · by_cases h5 : sep D (fun s => φ.Realize Empty.elim fun i => app (F i) s) ∈ U a
      · exact hU.lc_sep_mono h2 h3 (fun s _ hs _ => hs) (h4 h5)
      · exact hU.lc_sep_mono h1.not h3 (fun s _ hs hs' => absurd hs' hs) ((hU.lc_sep_not h1).2 h5)
    · exact hU.lc_sep_mono (h3.and h1) h2 (fun s _ hs => hs.1 hs.2) ((hU.lc_sep_and h3 h1).2 ⟨h4, h5⟩)
  | @all m φ ih =>
    intro F a hF ha
    have h3 := hdef φ.all F
    have hsn : ∀ (F : Fin m → V) (g s : V),
        (fun i => app ((Fin.snoc F g : Fin (m + 1) → V) i) s) =
          Fin.snoc (fun i => app (F i) s) (app g s) := fun F g s => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hsc : ∀ (F : Fin m → V) (g a : V), (fun i => r ((Fin.snoc F g : Fin (m + 1) → V) i) a) =
        Fin.snoc (fun i => r (F i) a) (r g a) := fun F g a => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hfn : ∀ (F : Fin m → V) g, (∀ i, IsFn (F i) D) → IsFn g D →
        ∀ i, IsFn ((Fin.snoc F g : Fin (m + 1) → V) i) D := fun F g hF hg i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hg
      · simpa using hF i
    have hR : ∀ F : Fin m → V, DP fun c : Fin 2 → V => φ.Realize Empty.elim
        (Fin.snoc (fun i => app (F i) (c 0)) (c 1) : Fin (m + 1) → V) := fun F => by
      refine ((DP.of_formula φ).subst (t := Fin.snoc (α := fun _ => (Fin 2 → V) → V)
        (fun i c => app (F i) (c 0)) fun c => c 1) fun i => ?_).congr fun c => ?_
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using DT.var _
        · simp only [Fin.snoc_castSucc]; prove_def
      · refine iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hR' : ∀ (F : Fin m → V) {k : ℕ} {f g : (Fin k → V) → V}, DT f → DT g →
        DP fun c => φ.Realize Empty.elim
          (Fin.snoc (fun i => app (F i) (f c)) (g c) : Fin (m + 1) → V) := fun F _ _ _ hf hg =>
      DP.comp₂ (P := fun s x => φ.Realize Empty.elim
        (Fin.snoc (fun i => app (F i) s) x : Fin (m + 1) → V)) (hR F) hf hg
    constructor
    · intro h1
      obtain ⟨g, hg, h2⟩ := exists_fn (R := fun s x => (∃ y, ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => app (F i) s) y : Fin (m + 1) → V)) → ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => app (F i) s) x : Fin (m + 1) → V)) D (fun s _ => by
        by_cases h2 : ∃ y, ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => app (F i) s) y : Fin (m + 1) → V)
        · exact h2.imp fun _ hy _ => hy
        · exact ⟨∅, fun h => absurd h h2⟩) (by
        have hR'' := fun {k : ℕ} {f g : (Fin k → V) → V} => hR' F (f := f) (g := g)
        prove_def)
      have h4 := (ih _ a (hfn F g hF hg) ha).1 (by
        rw [hsc]; exact h1 _ ((h.mem _).2 ⟨g, a, hg, ha, rfl⟩))
      simp only [hsn] at h4
      refine (h.uf a ha).lc_sep_mono (hR' F (by prove_def) (by prove_def)) h3 (fun s hs h5 => ?_) h4
      rw [BoundedFormula.realize_all]
      by_contra h6
      push Not at h6
      exact h2 s hs h6 h5
    · intro h1 y hy
      obtain ⟨g, b, hg, hb, rfl⟩ := (h.mem y).1 hy
      obtain ⟨d, p, q, hd, hp, hq, hra, hrb⟩ := h.directed a b ha hb
      have h4 : (fun i => r (F i) a) = fun i => r (lam D fun s => app (F i) (app p s)) d :=
        funext fun i => (hra _ (hF i)).symm
      rw [h4, ← hrb g hg, ← hsc]
      refine (ih _ _ (hfn _ _ (fun i => isFn_lam _) (isFn_lam _)) hd).2 ?_
      simp only [hsn]
      have h5 := (h.sep_comp ha hd hp hra h3).1 h1
      refine (h.uf d hd).lc_sep_mono (DP.comp₁ (P := fun s => φ.all.Realize Empty.elim
        fun i => app (F i) s) h3 (by prove_def)) (hR' (fun i => lam D fun s => app (F i) (app p s))
          (by prove_def) (by prove_def)) (fun s hs h6 => ?_) h5
      have h7 := BoundedFormula.realize_all.1 h6 (app (lam D fun s => app g (app q s)) s)
      have h8 : (fun i => app (lam D fun s => app (F i) (app p s)) s) =
          fun i => app (F i) (app p s) := funext fun i => app_lam hs
      rwa [h8]

/-- A constant function represents the same element for all indices. -/
theorem constFn_eq {a b : V} (ha : I a) (hb : I b) (x : V) : r (constFn D x) a = r (constFn D x) b := by
  obtain ⟨d, p, q, -, hp, hq, hra, hrb⟩ := h.directed a b ha hb
  rw [← hra _ (isFn_constFn _ x), ← hrb _ (isFn_constFn _ x)]
  congr 1
  refine IsFn.ext (x := D) (isFn_lam _) (isFn_lam _) fun s hs => ?_
  rw [app_lam hs, app_lam hs, app_constFn (hp.app_mem hs), app_constFn (hq.app_mem hs)]

/-- The map that sends `x` to the element represented by the constant function with value `x` is an
elementary embedding of the universe in `M`. -/
theorem isEmbedding {a : V} (ha : I a) : IsEmbedding (fun x => r (constFn D x) a) M := by
  have hd : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DT fun c => r (f c) (g c) :=
    fun hf hg => h.def_r.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  refine ⟨hd (by prove_def) (.const a), h.def_M, h.trans, fun x => (h.mem _).2
    ⟨_, _, isFn_constFn _ x, ha, rfl⟩, fun φ c => ?_⟩
  have hdef : DP fun d : Fin 1 → V =>
      φ.Realize Empty.elim fun i => app (constFn D (c i)) (d 0) :=
    (DP.of_formula φ).subst (t := fun i d => app (constFn D (c i)) (d 0)) fun i => by prove_def
  rw [h.los φ _ a (fun i => isFn_constFn _ (c i)) ha]
  have h1 : ∀ s, s ∈ D → (fun i => app (constFn D (c i)) s) = c := fun s hs =>
    funext fun i => app_constFn hs
  constructor
  · intro h2
    obtain ⟨s, hs, h3⟩ := (h.uf a ha).lc_sep_exists hdef h2
    rwa [h1 s hs] at h3
  · exact fun h2 => (h.uf a ha).mono _ _ (h.uf a ha).lc_univ_mem
      (fun s hs => (mem_sep hdef).2 ⟨hs, by rwa [h1 s hs]⟩) fun s hs => ((mem_sep hdef).1 hs).1

/-- Łoś's theorem for a property that is given by one formula in all models. -/
theorem los_up {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (hP : UP P) (F : Fin m → V) {a : V}
    (hF : ∀ i, IsFn (F i) D) (ha : I a) :
    haveI := (h.isEmbedding ha).isZFC
    P ⟨classSub M⟩ (fun i => ⟨r (F i) a, (h.mem _).2 ⟨_, a, hF i, ha, rfl⟩⟩) ↔
      sep D (fun s => P ⟨V⟩ fun i => app (F i) s) ∈ U a := by
  have := (h.isEmbedding ha).isZFC
  obtain ⟨φ, hφ⟩ := hP
  have h1 : (fun s => P ⟨V⟩ fun i => app (F i) s) =
      fun s => φ.Realize Empty.elim fun i => app (F i) s := funext fun s => propext (hφ ⟨V⟩ _)
  rw [h1, ← h.los φ F a hF ha]
  exact (hφ ⟨classSub M⟩ _).trans (rC_iff φ fun i =>
    (⟨r (F i) a, (h.mem _).2 ⟨_, a, hF i, ha, rfl⟩⟩ : classSub M)).symm

end IsUltSys

end Woodin2019
