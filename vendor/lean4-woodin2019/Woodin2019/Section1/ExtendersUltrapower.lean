module

public import SetModel.SetTheory.Choice
public import SetModel.SetTheory.ClassReflection

/-!
# The ultrapower of a model by an ultrafilter on its subsets of a set (Section 1.4)

Let `W` be a model of ZFC, for instance an inner model `N` with the relation `∈`, let `X ∈ W`, and let `U`
be an ultrafilter on the subsets of `X` that belong to `W`. The family `U` need not belong to `W`. The
ultrapower `Ult₀(W, U)` is computed with the functions `F : X → W` that belong to `W`.

* `UFOn W X`: the ultrafilters on `P(X) ∩ W`.
* `UFOn.Ult`: the ultrapower `Ult₀(W, U)`, with `UFOn.cls f`, the class of the function `f`.
* `UFOn.los`: **Łoś's theorem**.
* `UFOn.emb`: the ultrapower embedding `j_U : W → Ult₀(W, U)`, which is elementary.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-- An ultrafilter on the set of the subsets of `X` that belong to the model `W`. -/
structure UFOn (W : Type u) [L.Structure W] [IsZF W] (X : W) where
  /-- The family of sets. -/
  U : Set W
  subset : ∀ A, A ∈ U → A ⊆ X
  empty_notMem : (∅ : W) ∉ U
  inter : ∀ A B, A ∈ U → B ∈ U → A ∩ B ∈ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ X → B ∈ U
  ultra : ∀ A, A ⊆ X → A ∈ U ∨ X \ A ∈ U

namespace UFOn

section ZF

variable {W : Type u} [L.Structure W] [IsZF W] {X : W} (D : UFOn W X) {n : ℕ}

theorem sep_mono {P Q : W → Prop} (h : sep X P ∈ D.U) (hPQ : ∀ z, z ∈ X → P z → Q z)
    (hP : DP fun c : Fin 1 → W => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → W => Q (c 0) := by prove_def) : sep X Q ∈ D.U := by
  refine D.mono _ _ h (fun z hz => ?_) fun z hz => ((mem_sep hQ).1 hz).1
  obtain ⟨h1, h2⟩ := (mem_sep hP).1 hz
  exact (mem_sep hQ).2 ⟨h1, hPQ z h1 h2⟩

theorem sep_and {P Q : W → Prop} (h : sep X P ∈ D.U) (h' : sep X Q ∈ D.U)
    (hP : DP fun c : Fin 1 → W => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → W => Q (c 0) := by prove_def) : sep X (fun z => P z ∧ Q z) ∈ D.U := by
  refine D.mono _ _ (D.inter _ _ h h') (fun z hz => ?_) fun z hz => ((mem_sep (hP.and hQ)).1 hz).1
  obtain ⟨h1, h2⟩ := mem_inter.1 hz
  exact (mem_sep (hP.and hQ)).2 ⟨((mem_sep hP).1 h1).1, ((mem_sep hP).1 h1).2, ((mem_sep hQ).1 h2).2⟩

theorem sep_not_iff {P : W → Prop} (hP : DP fun c : Fin 1 → W => P (c 0) := by prove_def) :
    sep X (fun z => ¬ P z) ∈ D.U ↔ sep X P ∉ D.U := by
  constructor
  · intro h h'
    refine D.empty_notMem ?_
    rw [← eq_empty_iff.2 fun z hz => ?_]
    exacts [D.sep_and h h' hP.not hP, ((mem_sep (hP.not.and hP)).1 hz).2.1 ((mem_sep (hP.not.and hP)).1 hz).2.2]
  · intro h
    have h1 := (D.ultra (sep X P) fun z hz => ((mem_sep hP).1 hz).1).resolve_left h
    refine D.mono _ _ h1 (fun z hz => ?_) fun z hz => ((mem_sep hP.not).1 hz).1
    obtain ⟨h2, h3⟩ := mem_sdiff.1 hz
    exact (mem_sep hP.not).2 ⟨h2, fun h4 => h3 ((mem_sep hP).2 ⟨h2, h4⟩)⟩

theorem sep_true {P : W → Prop} (h : ∀ z, z ∈ X → P z)
    (hP : DP fun c : Fin 1 → W => P (c 0) := by prove_def) : sep X P ∈ D.U := by
  by_contra h1
  refine D.empty_notMem ?_
  rw [← eq_empty_iff.2 fun z hz => ?_]
  exacts [(D.sep_not_iff hP).2 h1, ((mem_sep hP.not).1 hz).2 (h z ((mem_sep hP.not).1 hz).1)]

/-- The functions `F : X → W` that belong to `W`. -/
def Fnc (_ : UFOn W X) : Type u := {f : W // IsFn f X}

/-- Equality of functions almost everywhere. -/
def setoid : Setoid D.Fnc where
  r f g := sep X (fun z => app f.1 z = app g.1 z) ∈ D.U
  iseqv := by
    refine ⟨fun f => D.sep_true fun _ _ => rfl, fun h => D.sep_mono h fun _ _ h => h.symm, fun h h' => ?_⟩
    exact D.sep_mono (D.sep_and h h') fun _ _ h => h.1.trans h.2

/-- Running text of Section 1.4 (`txt:1.4-ult0`): the ultrapower `Ult₀(W, U)`, which is computed with the
functions `F : X → W` that belong to `W`. -/
def Ult : Type u := Quotient D.setoid

/-- The class of a function. -/
def cls (f : D.Fnc) : D.Ult := Quotient.mk D.setoid f

theorem cls_surjective : Function.Surjective D.cls := Quotient.mk_surjective

variable {D} in
theorem cls_eq {f g : D.Fnc} : D.cls f = D.cls g ↔ sep X (fun z => app f.1 z = app g.1 z) ∈ D.U :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Membership in the ultrapower. -/
def memUlt : D.Ult → D.Ult → Prop :=
  Quotient.lift₂ (fun f g => sep X (fun z => app f.1 z ∈ app g.1 z) ∈ D.U) <| by
    have key : ∀ f g f' g' : D.Fnc, D.setoid.r f f' → D.setoid.r g g' →
        sep X (fun z => app f.1 z ∈ app g.1 z) ∈ D.U → sep X (fun z => app f'.1 z ∈ app g'.1 z) ∈ D.U := by
      intro f g f' g' h h' h1
      exact D.sep_mono (D.sep_and (D.sep_and h h') h1) fun _ _ h => h.1.1 ▸ h.1.2 ▸ h.2
    exact fun f g f' g' h h' => propext
      ⟨key f g f' g' h h', key f' g' f g (D.setoid.symm h) (D.setoid.symm h')⟩

instance : L.Structure D.Ult where
  funMap f := f.elim
  RelMap | .mem => fun w => D.memUlt (w 0) (w 1)

variable {D} in
theorem cls_mem {f g : D.Fnc} : D.cls f ∈ D.cls g ↔ sep X (fun z => app f.1 z ∈ app g.1 z) ∈ D.U :=
  Iff.rfl

/-- The function on `X` with constant value `x`. -/
noncomputable def cst (x : W) : D.Fnc := ⟨lam X fun _ => x, isFn_lam _⟩

theorem app_cst (x : W) {z : W} (hz : z ∈ X) : app (D.cst x).1 z = x := app_lam hz

end ZF

section ZFC

variable {W : Type u} [L.Structure W] [IsZFC W] {X : W} (D : UFOn W X) {n : ℕ}

omit [IsZFC W] in
theorem lc_term_eq (t : L.Term (Empty ⊕ Fin n)) : ∃ i, t = Term.var (Sum.inr i) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact f.elim

theorem lc_dp_realize (φ : L.BoundedFormula Empty n) (f : Fin n → W) :
    DP fun c : Fin 1 → W => φ.Realize Empty.elim fun i => app (f i) (c 0) :=
  (DP.of_formula φ).subst (t := fun i (c : Fin 1 → W) => app (f i) (c 0)) fun i => by prove_def

/-- **Łoś's theorem** (`txt:1.4-ult0`) for the ultrapower `Ult₀(W, U)`: a formula holds at the classes of functions if
and only if it holds almost everywhere at the values of the functions. -/
theorem los (φ : L.BoundedFormula Empty n) (f : Fin n → D.Fnc) :
    φ.Realize Empty.elim (fun i => D.cls (f i)) ↔
      sep X (fun z => φ.Realize Empty.elim fun i => app (f i).1 z) ∈ D.U := by
  induction φ with
  | falsum =>
    refine ⟨fun h => h.elim, fun h => (D.empty_notMem ?_).elim⟩
    have h1 : sep X (fun _ => False) = (∅ : W) := eq_empty_iff.2 fun z hz =>
      ((mem_sep (DP.const False)).1 hz).2
    exact h1 ▸ h
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := lc_term_eq t₁
    obtain ⟨j, rfl⟩ := lc_term_eq t₂
    exact cls_eq
  | rel r ts =>
    cases r
    obtain ⟨i, hi⟩ := lc_term_eq (ts 0)
    obtain ⟨j, hj⟩ := lc_term_eq (ts 1)
    have h1 : ∀ {W : Type u} [L.Structure W] (w : Fin _ → W),
        (BoundedFormula.rel Rel.mem ts : L.BoundedFormula Empty _).Realize Empty.elim w ↔
          w i ∈ w j := by
      intro W _ w
      change Structure.RelMap (L := L) (M := W) Rel.mem _ ↔
        Structure.RelMap (L := L) (M := W) Rel.mem _
      refine iff_of_eq (congrArg _ (funext fun k => ?_))
      fin_cases k
      · change (ts 0).realize _ = _; rw [hi]; rfl
      · change (ts 1).realize _ = _; rw [hj]; rfl
    rw [h1]
    simp only [h1]
    exact cls_mem
  | imp φ ψ ih₁ ih₂ =>
    refine (BoundedFormula.realize_imp.trans (imp_congr (ih₁ f) (ih₂ f))).trans ?_
    have hφ := lc_dp_realize φ fun i => (f i).1
    have hψ := lc_dp_realize ψ fun i => (f i).1
    constructor
    · intro h
      by_cases h1 : sep X (fun z => φ.Realize Empty.elim fun i => app (f i).1 z) ∈ D.U
      · exact D.sep_mono (h h1) (fun z _ h _ => h) hψ (hφ.imp hψ)
      · exact D.sep_mono ((D.sep_not_iff hφ).2 h1) (fun z _ h h' => (h h').elim) hφ.not (hφ.imp hψ)
    · intro h h'
      exact D.sep_mono (D.sep_and h h' (hφ.imp hψ) hφ) (fun z _ h => h.1 h.2) ((hφ.imp hψ).and hφ) hψ
  | @all k φ ih =>
    have hsnoc : ∀ g : D.Fnc, (Fin.snoc (fun i => D.cls (f i)) (D.cls g) : Fin (k + 1) → D.Ult) =
        fun i => D.cls ((Fin.snoc f g : Fin (k + 1) → D.Fnc) i) := fun g => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hsnoc' : ∀ (g : D.Fnc) (x : W), (fun i => app ((Fin.snoc f g : Fin (k + 1) → D.Fnc) i).1 x) =
        Fin.snoc (fun i => app (f i).1 x) (app g.1 x) := fun g x => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hall := lc_dp_realize φ.all fun i => (f i).1
    have hsn := fun g : D.Fnc => (lc_dp_realize φ fun i => ((Fin.snoc f g : Fin (k + 1) → D.Fnc) i).1)
    rw [BoundedFormula.realize_all, D.cls_surjective.forall]
    simp only [hsnoc, ih]
    constructor
    · intro h
      by_contra hcon
      have h1 := (D.sep_not_iff hall).2 hcon
      -- choose counterexamples
      have hd : DP fun d : Fin 2 → W => (∀ y, φ.Realize Empty.elim
          (Fin.snoc (fun i => app (f i).1 (d 0)) y : Fin (k + 1) → W)) ∨
          ¬ φ.Realize Empty.elim (Fin.snoc (fun i => app (f i).1 (d 0)) (d 1) : Fin (k + 1) → W) := by
        refine DP.or ?_ (DP.not (((DP.of_formula φ).subst (t := Fin.snoc (α := fun _ => (Fin 2 → W) → W)
          (fun i d => app (f i).1 (d 0)) fun d => d 1) ?_).congr fun d => iff_of_eq (congrArg _ ?_)))
        · exact ((DP.of_formula φ.all).subst (t := fun i (d : Fin 2 → W) => app (f i).1 (d 0))
            fun i => by prove_def).congr fun d => BoundedFormula.realize_all.symm
        · refine Fin.lastCases ?_ fun i => ?_
          · simpa using DT.var (V := W) (1 : Fin 2)
          · simp only [Fin.snoc_castSucc]; prove_def
        · ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun x y => (∀ y, φ.Realize Empty.elim
        (Fin.snoc (fun i => app (f i).1 x) y : Fin (k + 1) → W)) ∨ ¬ φ.Realize Empty.elim
        (Fin.snoc (fun i => app (f i).1 x) y : Fin (k + 1) → W)) X (fun x hx => by
          by_cases h2 : ∀ y, φ.Realize Empty.elim (Fin.snoc (fun i => app (f i).1 x) y : Fin (k + 1) → W)
          · exact ⟨x, .inl h2⟩
          · push Not at h2
            obtain ⟨y, hy⟩ := h2
            exact ⟨y, .inr hy⟩) hd
      obtain ⟨G, rfl⟩ : ∃ G : D.Fnc, G.1 = g := ⟨⟨g, hg⟩, rfl⟩
      have h2 := D.sep_and (h G) h1 (hsn _) hall.not
      refine D.empty_notMem ?_
      rw [← eq_empty_iff.2 fun z hz => ?_]
      · exact h2
      · obtain ⟨hzX, h3, h4⟩ := (mem_sep ((hsn _).and hall.not)).1 hz
        rw [BoundedFormula.realize_all] at h4
        rw [hsnoc'] at h3
        exact (hg' z hzX).elim (fun h5 => h4 h5) fun h5 => h5 h3
    · intro h g
      refine D.sep_mono h (fun z _ h1 => ?_) hall (hsn g)
      rw [hsnoc']
      exact BoundedFormula.realize_all.1 h1 _

/-- The ultrapower embedding `j_U : W → Ult₀(W, U)`: the set `x` goes to the class of the function with
constant value `x`. -/
noncomputable def emb : W ↪ₑ[L] D.Ult where
  toFun x := D.cls (D.cst x)
  map_formula' n φ c := by
    have key : ∀ {W : Type u} [L.Structure W] (c : Fin n → W),
        (BoundedFormula.relabel Sum.inr φ : L.BoundedFormula Empty n).Realize Empty.elim c ↔
          φ.Realize c :=
      fun c => Formula.realize_relabel_sumInr φ
    refine (key _).symm.trans (Iff.trans ?_ (key _))
    refine (D.los _ fun i => D.cst (c i)).trans ?_
    have hd := lc_dp_realize (BoundedFormula.relabel Sum.inr φ : L.BoundedFormula Empty n)
      fun i => (D.cst (c i)).1
    have h1 : ∀ z, z ∈ X → (fun i => app (D.cst (c i)).1 z) = c := fun z hz =>
      funext fun i => D.app_cst (c i) hz
    constructor
    · intro h
      by_contra h2
      refine D.empty_notMem ?_
      rw [← eq_empty_iff.2 fun z hz => ?_]
      · exact h
      · obtain ⟨h3, h4⟩ := (mem_sep hd).1 hz
        rw [h1 z h3] at h4
        exact h2 h4
    · exact fun h => D.sep_true (fun z hz => by rw [h1 z hz]; exact h) hd

theorem emb_apply (x : W) : D.emb x = D.cls (D.cst x) := rfl

end ZFC

end UFOn

end Woodin2019
