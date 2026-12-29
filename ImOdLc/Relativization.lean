module

public import ImOdLc.PartialEmbeddings

/-!
# Relativizing formulas to a set

All quantifiers of a formula are restricted to the members of a set named by a free
variable. This expresses satisfaction in a set model inside a larger model, and yields the
restriction of an elementary embedding to a lower rank stage.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- The guard `x ∈ g` for the newest bound variable. -/
def boundGuard {β : Type} (g : β) (n : ℕ) : setLanguage.BoundedFormula β (n + 1) :=
  BoundedFormula.relabel (n := n + 1)
    (![Sum.inr (Fin.last n), Sum.inl g] : Fin 2 → β ⊕ Fin (n + 1)) (memFormula 0 1)

/-- Meaning of the guard. -/
theorem realize_boundGuard {A : Type*} [setLanguage.Structure A] {β : Type} (g : β) {n : ℕ}
    (w : β → A) (xs : Fin n → A) (y : A) :
    (boundGuard g n).Realize w (Fin.snoc xs y) ↔
      Structure.RelMap (L := setLanguage) MemSymbol.mem ![y, w g] := by
  unfold boundGuard
  rw [BoundedFormula.realize_relabel, Subsingleton.elim
    ((Fin.snoc (α := fun _ => A) xs y) ∘ Fin.natAdd (n + 1) : Fin 0 → A) default]
  refine (realize_memFormula _ _ _).trans ?_
  simp

/-- Restrict every quantifier to members of the set named by `g` . -/
def boundTo {α β : Type} (f : α → β) (g : β) :
    {n : ℕ} → setLanguage.BoundedFormula α n → setLanguage.BoundedFormula β n
  | _, .falsum => .falsum
  | _, .equal a b => .equal (a.relabel (Sum.map f id)) (b.relabel (Sum.map f id))
  | _, .rel R ts => .rel R fun i => (ts i).relabel (Sum.map f id)
  | _, .imp φ χ => .imp (boundTo f g φ) (boundTo f g χ)
  | n, .all φ => .all (.imp (boundGuard g n) (boundTo f g φ))

theorem realize_boundTo {A : Type*} [setLanguage.Structure A] (val : A → ZFSet.{u})
    (hval : Function.Injective val)
    (hmem : ∀ a b : A, Structure.RelMap (L := setLanguage) MemSymbol.mem ![a, b] ↔ val a ∈ val b)
    {α β : Type} (f : α → β) (g : β) {D : ZFSet.{u}} (up : ↥D → A)
    (hup : ∀ x, val (up x) = x.1) {n : ℕ}
    (φ : setLanguage.BoundedFormula α n) (v : α → ↥D) (w : β → A)
    (hD : ∀ a, val a ∈ val (w g) ↔ val a ∈ D)
    (hv : ∀ i, w (f i) = up (v i)) (xs : Fin n → ↥D) :
    (boundTo f g φ).Realize w (up ∘ xs) ↔ φ.Realize v xs := by
  have c : ∀ {n : ℕ} (xs : Fin n → ↥D) k,
      Sum.elim w (up ∘ xs) (Sum.map f id k) = up (Sum.elim v xs k) := by
    rintro _ _ (k | k); exacts [hv k, rfl]
  induction φ with
  | falsum => rfl
  | equal a b =>
    obtain ⟨a, rfl⟩ := term_eq_var a; obtain ⟨b, rfl⟩ := term_eq_var b
    change Sum.elim w (up ∘ xs) (Sum.map f id a) = Sum.elim w (up ∘ xs) (Sum.map f id b) ↔
      Sum.elim v xs a = Sum.elim v xs b
    rw [c, c]
    exact ⟨fun h => Subtype.ext (by rw [← hup, ← hup, h]), congrArg up⟩
  | rel R ts =>
    cases R
    obtain ⟨a, ha⟩ := term_eq_var (ts 0); obtain ⟨b, hb⟩ := term_eq_var (ts 1)
    change Structure.RelMap (L := setLanguage) MemSymbol.mem (fun i => ((ts i).relabel (Sum.map f id)).realize _) ↔
      ((ts 0).realize (Sum.elim v xs)).1 ∈ ((ts 1).realize (Sum.elim v xs)).1
    simp only [Term.realize_relabel]
    rw [show (fun i => (ts i).realize (Sum.elim w (up ∘ xs) ∘ Sum.map f id)) =
      ![up (Sum.elim v xs a), up (Sum.elim v xs b)] by
        funext i; match i with
        | 0 => simp only [ha]; exact c _ a
        | 1 => simp only [hb]; exact c _ b, hmem, hup, hup, ha, hb]
    rfl
  | imp φ χ ih1 ih2 => exact imp_congr (ih1 xs) (ih2 xs)
  | all φ ih =>
    simp only [boundTo, BoundedFormula.Realize, realize_boundGuard, hmem, hD]
    constructor
    · intro h x
      apply (ih _).1
      rw [Fin.comp_snoc]
      exact h _ (by rw [hup]; exact x.2)
    · intro h y hy
      obtain ⟨x, rfl⟩ : ∃ x, up x = y := ⟨⟨val y, hy⟩, hval (hup _)⟩
      have := (ih (Fin.snoc xs x)).2 (h x)
      rwa [Fin.comp_snoc] at this

/-- Satisfaction in the set named by `g`, evaluated inside the set `M` . -/
theorem realize_boundTo_set {M D : ZFSet.{u}} {α β : Type} (f : α → β) (g : β)
    (φ : SetFormula α) (a : β → ↥M) (v : α → ↥D) (hsub : D ⊆ M)
    (hD : ∀ x ∈ M, x ∈ (a g).1 ↔ x ∈ D) (hv : ∀ i, (a (f i)).1 = (v i).1) :
    Formula.Realize (boundTo f g φ) a ↔ φ.Realize v := by
  have := realize_boundTo (A := ↥M) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    f g (fun x : ↥D => ⟨x.1, hsub x.2⟩) (fun _ => rfl) φ v a (fun x => hD x.1 x.2)
    (fun i => Subtype.ext (hv i)) default
  rwa [Subsingleton.elim ((fun x : ↥D => (⟨x.1, hsub x.2⟩ : ↥M)) ∘ default) default] at this

/-- Satisfaction of `φ` in the set `a g`, expressed over the universe. -/
def InnerSat {α β : Type} (f : α → β) (g : β) (φ : SetFormula α) (a : β → ZFSet.{u}) : Prop :=
  CSat (asClass (a g)) φ (a ∘ f)

theorem vdef_innerSat {α β : Type} [Finite α] (f : α → β) (g : β) (φ : SetFormula α) :
    VDef (InnerSat.{u} f g φ) := by
  refine VDef.mk (Formula.iInf (fun i => memFormula (f i) g) ⊓ boundTo f g φ) fun a => ?_
  rw [Formula.realize_inf, Formula.realize_iInf]
  simp only [realize_memFormula]
  have core : ∀ ha : ∀ i, a (f i) ∈ a g,
      Formula.Realize (boundTo f g φ) (univElem ∘ a) ↔ InnerSat f g φ a := fun ha => by
    unfold InnerSat
    rw [csat_asClass' (a := a ∘ f) φ ha]
    have := realize_boundTo (A := ↥(UniverseClass : ZFClass.{u})) Subtype.val
      Subtype.val_injective (fun _ _ => Iff.rfl) f g (fun x : ↥(a g) => univElem x.1)
      (fun _ => rfl) φ (fun i => ⟨a (f i), ha i⟩) (univElem ∘ a) (fun _ => Iff.rfl)
      (fun _ => rfl) default
    rwa [Subsingleton.elim ((fun x : ↥(a g) => univElem x.1) ∘ default) default] at this
  exact ⟨fun ⟨ha, h⟩ => (core ha).1 h, fun h => ⟨h.1, (core h.1).2 h⟩⟩

/-- If `W ∈ X` is fixed by `j : X → M` and `M` is transitive, then `X ∩ W ≺ W` and
`j` restricts to an elementary embedding `X ∩ W → W` (used in the proof of Lemma 2.3 of
Aguilera–Bagaria–Lücke). -/
theorem SubEmb.exists_restrict {X M : ZFSet.{u}} (J : SubEmb X M) (hM : M.IsTransitive)
    {W : ZFSet.{u}} (hW : W ∈ X) (hfix : J.ap W = W) :
    ∃ I : SubEmb (X ∩ W) W, ∀ x ∈ X ∩ W, I.ap x = J.ap x := by
  have dX : X ∩ W ⊆ X := fun _ h => (ZFSet.mem_inter.1 h).1
  have dW : X ∩ W ⊆ W := fun _ h => (ZFSet.mem_inter.1 h).2
  have wM : W ⊆ M := hM _ (J.subset hW)
  have img : ∀ x ∈ X ∩ W, J.ap x ∈ W := fun x hx => by
    have := (J.mem_iff (dX hx) hW).2 (dW hx); rwa [hfix] at this
  have key : ∀ (n : ℕ) (φ : SetFormula (Fin n)) (a : Fin n → ↥(X ∩ W)),
      (φ.Realize (fun i => (⟨J.ap (a i).1, img _ (a i).2⟩ : ↥W)) ↔ φ.Realize a) ∧
      (φ.Realize (fun i => (⟨(a i).1, dW (a i).2⟩ : ↥W)) ↔ φ.Realize a) := by
    intro n φ a
    let ψ : SetFormula (Option (Fin n)) := boundTo some none φ
    let b : Option (Fin n) → ↥X := assign ⟨W, hW⟩ fun i => ⟨(a i).1, dX (a i).2⟩
    have k0 : ψ.Realize b ↔ φ.Realize a :=
      realize_boundTo_set some none φ b a dX (fun x hx => ⟨fun h => ZFSet.mem_inter.2 ⟨hx, h⟩,
        fun h => dW h⟩) fun _ => rfl
    have k1 := realize_boundTo_set some none φ (J.emb ∘ b)
      (fun i => (⟨J.ap (a i).1, img _ (a i).2⟩ : ↥W)) wM
      (fun x _ => by rw [show ((J.emb ∘ b) none).1 = W from (J.ap_eq hW).symm.trans hfix])
      fun i => (J.ap_eq (dX (a i).2)).symm
    have k2 := realize_boundTo_set some none φ (J.sub.inclusion ∘ b)
      (fun i => (⟨(a i).1, dW (a i).2⟩ : ↥W)) wM (fun _ _ => Iff.rfl) fun _ => rfl
    exact ⟨k1.symm.trans ((J.emb.map_formula ψ b).trans k0),
      k2.symm.trans ((ElemEmbedding.map_satisfies J.sub.inclusion ψ b).trans k0)⟩
  exact ⟨⟨⟨dW, fun n φ a => (key n φ a).2⟩,
    ⟨fun x => ⟨J.ap x.1, img _ x.2⟩, fun n φ a => (key n φ a).1⟩⟩,
    fun x hx => embApp_of_mem _ hx⟩

/-! ## Combinators for predicates definable over the universe -/

namespace VDef
variable {α β : Type} {P Q : (α → ZFSet.{u}) → Prop}

theorem and (h : VDef P) (k : VDef Q) : VDef fun a => P a ∧ Q a := UniformDef.and h k
theorem or (h : VDef P) (k : VDef Q) : VDef fun a => P a ∨ Q a := UniformDef.or h k
theorem imp (h : VDef P) (k : VDef Q) : VDef fun a => P a → Q a := UniformDef.imp h k
theorem iff (h : VDef P) (k : VDef Q) : VDef fun a => P a ↔ Q a := UniformDef.iff h k
theorem neg (h : VDef P) : VDef fun a => ¬ P a := UniformDef.neg h
theorem mem (i j : α) : VDef.{u} fun a => a i ∈ a j := UniformDef.mem i j
theorem eq (i j : α) : VDef.{u} fun a => a i = a j := UniformDef.eq i j
theorem tru : VDef.{u} (α := α) fun _ => True := UniformDef.truth
theorem sub {R : (β → ZFSet.{u}) → Prop} (f : β → α) (h : VDef R) : VDef fun a => R (a ∘ f) :=
  UniformDef.relabel (R := fun _ a => R a) h f
theorem exi {R : (α → ZFSet.{u}) → ZFSet.{u} → Prop}
    (h : VDef fun b : α ⊕ Unit → ZFSet.{u} => R (fun i => b (.inl i)) (b (.inr ()))) :
    VDef fun a => ∃ x, R a x :=
  (VDef.of (UniformDef.exists_of (𝒞 := InV) (Q := fun _ => R) h)).congr' fun _ => by simp
theorem all {R : (α → ZFSet.{u}) → ZFSet.{u} → Prop}
    (h : VDef fun b : α ⊕ Unit → ZFSet.{u} => R (fun i => b (.inl i)) (b (.inr ()))) :
    VDef fun a => ∀ x, R a x :=
  (VDef.of (UniformDef.forall_of (𝒞 := InV) (Q := fun _ => R) h)).congr' fun _ => by simp

end VDef
theorem VDef.allFin {α : Type} {n : ℕ} {R : Fin n → (α → ZFSet.{u}) → Prop}
    (h : ∀ i, VDef (R i)) : VDef fun a => ∀ i, R i a := by
  choose φ hφ using fun i => (h i).formula
  exact VDef.mk (Formula.iInf φ) fun a => by simp only [Formula.realize_iInf, hφ]
/-- Existential quantification over a finite block of variables. -/
theorem VDef.exs {α β : Type} [Finite β] {R : (α ⊕ β → ZFSet.{u}) → Prop} (h : VDef R) :
    VDef fun a => ∃ w : β → ZFSet.{u}, R (Sum.elim a w) := by
  obtain ⟨φ, hφ⟩ := h.formula
  refine VDef.mk (Formula.iExs β φ) fun a => ?_
  have e : ∀ w : β → ZFSet.{u}, Sum.elim (univElem ∘ a) (univElem ∘ w) =
      univElem ∘ Sum.elim a w := fun w => by funext i; cases i <;> rfl
  rw [Formula.realize_iExs]
  exact ⟨fun ⟨w, hw⟩ => ⟨fun i => (w i).1, (hφ _).1 (by rw [← e]; exact hw)⟩,
    fun ⟨w, hw⟩ => ⟨univElem ∘ w, by rw [e]; exact (hφ _).2 hw⟩⟩

end ImOdLc
