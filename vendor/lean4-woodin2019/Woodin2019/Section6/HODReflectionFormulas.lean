module

public import Woodin2019.Section6.HODReflection
public import Woodin2019.Section6.HODExtendible
public import Woodin2019.Section6.ClassMaps
public import Woodin2019.Section6.CorrectnessGround

/-!
# The class HOD and `Σ₃`-elementary levels

Let `V_λ ≺_{Σ₃} V`. This file gives the levels of the formulas that the proofs of Theorems 6.33 and 6.34
apply in `V_λ`. A predicate has a level if one formula of this level defines it in all models of ZF.

* `S1.s2`, `S2.and`, `S2.or`, `S2.not_p2`, `P2.neg`, `P2.and`, `S2.and_p2`, `S3.ex` and the lemmas next to
  them: the closure properties of the levels `Σ₁`, `Π₁`, `Σ₂`, `Π₂` and `Σ₃`.
* `IsSigma3Elem.exists_mem`: if `V_λ ≺_{Σ₃} V` and a `Σ₃` relation with parameters in `V_λ` holds for some
  set, then it holds for some element of `V_λ`.
* `S2.hD`: the class HOD is `Σ₂`.
* `P1.isReg`, `S2.eq_cofOmega`, `S2.isStatPart`: regular cardinals and partitions of `{α < κ | cof(α) = ω}` into
  stationary sets.
* `S3.no_measure`: the relation "there is no normal fine ultrafilter `U` on `P_δ(l)` with `P_δ(l) ∩ HOD ∈ U` and
  `U ∩ HOD ∈ HOD`" is `Σ₃`. This is the reason for the level `Σ₃` in the choice of `λ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open SetModel

namespace Woodin2019

universe u

variable {n m : ℕ} {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop}

/-! ### Closure properties of the levels of formulas -/

theorem _root_.SetModel.P1.of_neg (h : S1 fun A c => ¬ P A c) : P1 P := by
  obtain ⟨R, hR, h1⟩ := h.exists_d0
  exact P1.congr (P1.all (P := fun A c t => ¬ R A c t) (D0.p1 hR.not)) fun A c => by
    rw [← not_iff_not, h1]; push Not; rfl

theorem _root_.SetModel.P1.neg (h : P1 P) : S1 fun A c => ¬ P A c := by
  obtain ⟨φ, hφ, h⟩ := h
  refine S1.congr (P := fun A c => ¬ φ.Realize Empty.elim c) ?_ fun A c => not_congr (h A c)
  clear h
  induction hφ with
  | @delta0 n φ h => exact S1.of_d0 (D0.not ⟨φ, h, fun _ _ => Iff.rfl⟩)
  | @all n φ _ ih =>
    refine (S1.ex (P := fun A c x => ¬ φ.Realize Empty.elim (Fin.snoc c x))
      ((ih (P := fun _ _ => True)).congr fun A c => by rw [Fin.snoc_init_self])).congr fun A c => ?_
    rw [BoundedFormula.realize_all]; push Not; rfl

theorem _root_.SetModel.S1.not_p1 (h : S1 P) : P1 fun A c => ¬ P A c :=
  .of_neg (h.congr fun _ _ => not_not)

theorem _root_.SetModel.S1.s2 (h : S1 P) : S2 P := by
  obtain ⟨R, hR, h1⟩ := h.exists_d0
  exact S2.congr (S2.ex (P := fun A c t => R A c t) (P1.s2 (D0.p1 hR))) h1

theorem _root_.SetModel.P1.and (h : P1 P) (h' : P1 Q) : P1 fun A c => P A c ∧ Q A c :=
  .of_neg ((h.neg.or h'.neg).congr fun _ _ => not_and_or)

theorem _root_.SetModel.P1.or (h : P1 P) (h' : P1 Q) : P1 fun A c => P A c ∨ Q A c :=
  .of_neg ((h.neg.and h'.neg).congr fun _ _ => not_or)

theorem _root_.SetModel.P1.rename (h : P1 P) (g : Fin n → Fin m) : P1 fun A (c : Fin m → A) => P A (c ∘ g) :=
  .of_neg (h.neg.rename g)

theorem _root_.SetModel.P1.closed₁ {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hP : P1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) (r : Fin n → Fin m) (j : Fin m) :
    P1 fun A (c : Fin m → A) => P A (fun i => c (r i)) (c j) :=
  .of_neg (S1.closed₁ (P := fun A c x => ¬ P A c x) hP.neg r j)

/-- A `Σ₂` relation is given by a `Π₁` relation and one unbounded quantifier. -/
theorem _root_.SetModel.S2.exists_p1 (h : S2 P) : ∃ R : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop,
    (P1 fun A (c : Fin (n + 1) → A) => R A (Fin.init c) (c (Fin.last n))) ∧ ∀ A c, P A c ↔ ∃ t, R A c t := by
  obtain ⟨φ, hφ, h⟩ := h
  suffices H : ∃ R : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop,
      (P1 fun A (c : Fin (n + 1) → A) => R A (Fin.init c) (c (Fin.last n))) ∧
        ∀ A c, φ.Realize Empty.elim c ↔ ∃ t, R A c t
      from let ⟨R, hR, h'⟩ := H; ⟨R, hR, fun A c => (h A c).trans (h' A c)⟩
  clear h
  induction hφ with
  | @pi1 n φ hφ =>
    exact ⟨fun A c _ => φ.Realize Empty.elim c, P1.rename ⟨φ, hφ, fun _ _ => Iff.rfl⟩ Fin.castSucc,
      fun A c => ⟨fun h => ⟨∅, h⟩, fun ⟨_, h⟩ => h⟩⟩
  | @ex n φ _ ih =>
    obtain ⟨R, hR, h⟩ := ih (P := fun _ _ => True)
    refine ⟨fun A c t => ∃ x, x ∈ t ∧ ∃ y, y ∈ t ∧ R A (Fin.snoc c x) y, .of_neg ?_, fun A c => ?_⟩
    · refine S1.congr (P := fun A c => ∀ x, x ∈ c (Fin.last n) → ∀ y, y ∈ c (Fin.last n) →
        ¬ R A (Fin.snoc (Fin.init c) x) y) (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ ?_))
          fun A c => by push Not; rfl
      refine (S1.rename hR.neg
        (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last (n + 1)).castSucc :
          Fin (n + 1) → Fin (n + 3)) (Fin.last (n + 2)))).congr fun A c => not_congr ?_
      refine iff_of_eq (congrArg₂ _ (funext fun i => ?_) (by simp))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init_def]
    · rw [BoundedFormula.realize_ex]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := (h A _).1 hx
        exact ⟨upair x y, x, by simp, y, by simp, hy⟩
      · rintro ⟨t, x, -, y, -, hy⟩; exact ⟨x, (h A _).2 ⟨y, hy⟩⟩

theorem _root_.SetModel.S2.of_ex {R : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hR : P1 fun A (c : Fin (n + 1) → A) => R A (Fin.init c) (c (Fin.last n)))
    (h : ∀ A c, P A c ↔ ∃ t, R A c t) : S2 P :=
  (S2.ex hR.s2).congr h

theorem _root_.SetModel.S2.rename (h : S2 P) (g : Fin n → Fin m) : S2 fun A (c : Fin m → A) => P A (c ∘ g) := by
  obtain ⟨R, hR, h⟩ := h.exists_p1
  exact .of_ex (R := fun A c t => R A (c ∘ g) t) (hR.closed₁ (fun i => (g i).castSucc) (Fin.last m))
    fun A c => h A _

theorem _root_.SetModel.S2.and (h : S2 P) (h' : S2 Q) : S2 fun A c => P A c ∧ Q A c := by
  obtain ⟨R, hR, h⟩ := h.exists_p1
  obtain ⟨R', hR', h'⟩ := h'.exists_p1
  refine S2.congr (P := fun A c => ∃ x, ∃ y, R A c x ∧ R' A c y) (.ex (.ex (P1.s2 (.and
    (hR.closed₁ (fun i => i.castSucc.castSucc) (Fin.last n).castSucc)
    (hR'.closed₁ (fun i => i.castSucc.castSucc) (Fin.last (n + 1))))))) fun A c => ?_
  rw [h, h']
  exact ⟨fun ⟨⟨x, hx⟩, y, hy⟩ => ⟨x, y, hx, hy⟩, fun ⟨x, y, hx, hy⟩ => ⟨⟨x, hx⟩, y, hy⟩⟩

theorem _root_.SetModel.S2.or (h : S2 P) (h' : S2 Q) : S2 fun A c => P A c ∨ Q A c := by
  obtain ⟨R, hR, h⟩ := h.exists_p1
  obtain ⟨R', hR', h'⟩ := h'.exists_p1
  refine .of_ex (R := fun A c t => R A c t ∨ R' A c t) (.or hR hR') fun A c => ?_
  rw [h, h', exists_or]

theorem _root_.SetModel.P2.congr (h : P2 P) (h1 : ∀ A c, Q A c ↔ P A c) : P2 Q :=
  let ⟨φ, hφ, h⟩ := h; ⟨φ, hφ, fun A c => (h1 A c).trans (h A c)⟩

/-- The negation of a `Σ₂` relation is `Π₂`. -/
theorem _root_.SetModel.S2.not_p2 (h : S2 P) : P2 fun A c => ¬ P A c := by
  obtain ⟨R, hR, h⟩ := h.exists_p1
  exact (P2.all (P := fun A c t => ¬ R A c t) (.of_s1 hR.neg)).congr fun A c => by rw [h]; push Not; rfl

/-- The negation of a `Π₂` relation is `Σ₂`. -/
theorem _root_.SetModel.P2.neg (h : P2 P) : S2 fun A c => ¬ P A c := by
  obtain ⟨φ, hφ, h⟩ := h
  refine S2.congr (P := fun A c => ¬ φ.Realize Empty.elim c) ?_ fun A c => not_congr (h A c)
  clear h
  induction hφ with
  | @sigma1 n φ h => exact (S1.not_p1 (P := fun A c => φ.Realize Empty.elim c) ⟨φ, h, fun _ _ => Iff.rfl⟩).s2
  | @all n φ _ ih =>
    refine (S2.ex (P := fun A c x => ¬ φ.Realize Empty.elim (Fin.snoc c x))
      ((ih (P := fun _ _ => True)).congr fun A c => by rw [Fin.snoc_init_self])).congr fun A c => ?_
    rw [BoundedFormula.realize_all]; push Not; rfl

theorem _root_.SetModel.P2.of_neg (h : S2 fun A c => ¬ P A c) : P2 P := h.not_p2.congr fun _ _ => not_not.symm

theorem _root_.SetModel.P2.and (h : P2 P) (h' : P2 Q) : P2 fun A c => P A c ∧ Q A c :=
  .of_neg ((h.neg.or h'.neg).congr fun _ _ => not_and_or)

theorem _root_.SetModel.P1.p2 (h : P1 P) : P2 P := .of_neg h.neg.s2

theorem _root_.SetModel.S1.p2 (h : S1 P) : P2 P := .of_s1 h

theorem _root_.SetModel.D1.s2 (h : D1 P) : S2 P := h.pos.s2

theorem _root_.SetModel.D1.p1 (h : D1 P) : P1 P := .of_neg h.neg

/-- One `Σ₃` formula defines the predicate in all models. -/
def S3 (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n,
    IsSigma3 φ ∧ ∀ (A : ZModel.{u}) (c : Fin n → A), P A c ↔ φ.Realize Empty.elim c

theorem S3.congr (h : S3 P) (h1 : ∀ A c, Q A c ↔ P A c) : S3 Q :=
  let ⟨φ, hφ, h⟩ := h; ⟨φ, hφ, fun A c => (h1 A c).trans (h A c)⟩

theorem _root_.SetModel.S2.s3 (h : S2 P) : S3 P := let ⟨φ, hφ, h⟩ := h; ⟨φ, hφ.isSigma3, h⟩

theorem _root_.SetModel.P2.s3 (h : P2 P) : S3 P := let ⟨φ, hφ, h⟩ := h; ⟨φ, .pi2 hφ, h⟩

theorem S3.ex {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (h : S3 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : S3 fun A c => ∃ x, P A c x := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨∃' φ, hφ.ex, fun A c => ?_⟩
  rw [BoundedFormula.realize_ex]
  exact exists_congr fun x => by rw [← h]; simp

theorem _root_.SetModel.S2.and_p2 (h : S2 P) (h' : P2 Q) : S3 fun A c => P A c ∧ Q A c := by
  obtain ⟨R, hR, h⟩ := h.exists_p1
  refine S3.congr (S3.ex (P := fun A c t => R A c t ∧ Q A c) (P2.s3 (.and hR.p2
    (P2.of_neg (h'.neg.rename Fin.castSucc))))) fun A c => ?_
  rw [h, exists_and_right]

/-! ### Witnesses of `Σ₃` statements -/

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Let `V_λ ≺_{Σ₃} V`. If a `Σ₃` relation with parameters in `V_λ` holds for some set, then it holds for some
element of `V_λ`. -/
theorem IsSigma3Elem.exists_mem {lam : V} (h : IsSigma3Elem lam)
    {P : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hP : S3 P) {c : Fin n → V} (hc : ∀ i, c i ∈ Vs lam)
    (hx : ∃ x, P ⟨V⟩ (Fin.snoc c x)) : ∃ x, x ∈ Vs lam ∧ P ⟨V⟩ (Fin.snoc c x) := by
  obtain ⟨φ, hφ, h1⟩ := hP
  obtain ⟨x, hx⟩ := hx
  obtain ⟨x, hx, h2⟩ := rIn_ex.1 ((h.2 _ hφ.ex c hc).2 (BoundedFormula.realize_ex.2 ⟨x, (h1 _ _).1 hx⟩))
  exact ⟨x, hx, (h1 _ _).2 ((h.2 _ hφ _ (snoc_mem hc hx)).1 h2)⟩

/-- If `V_λ ≺_{Σ₃} V`, then `λ` is a limit ordinal. -/
theorem IsSigma3Elem.isLim {lam : V} (h : IsSigma3Elem lam) : IsLim lam := by
  have h0 : ∃ x, x ∈ Vs lam := by
    obtain ⟨x, hx, -⟩ := h.exists_mem (n := 0) (P := fun _ c => c 0 = c 0)
      (D1.s2 (by prove_s1)).s3 (c := ![]) (fun i => i.elim0) ⟨∅, rfl⟩
    exact ⟨x, hx⟩
  refine ⟨h.1, ?_, fun α hα => ?_⟩
  · obtain ⟨x, hx⟩ := h0
    exact ⟨_, (mem_Vs h.1).1 hx⟩
  · obtain ⟨x, hx, h1⟩ := h.exists_mem (n := 1) (P := fun _ c => c 1 = succ (c 0))
      (D1.s2 (by prove_s1)).s3 (c := ![α])
      (fun i => by fin_cases i; exact (ord_mem_Vs_iff h.1 (h.1.mem hα)).2 hα) ⟨succ α, rfl⟩
    change x = succ α at h1
    exact (ord_mem_Vs_iff h.1 (h.1.mem hα).succ).1 (h1 ▸ hx)

/-! ### Levels of the cumulative hierarchy -/

/-- The set `V_α`, computed by recursion in the set `H`, for `H = V_Θ` with a limit ordinal `Θ ≥ α`. -/
noncomputable def vsIn (H α : V) : V :=
  recV (fun α g => bigU α fun β => SetModel.sep H fun x => x ⊆ app g β) α

theorem S1T.vsIn {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) :
    S1T fun A c => vsIn (f A c) (g A c) := by
  have h3 := hf.comp_init.comp_init.comp_init
  unfold Woodin2019.vsIn; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.vsIn ?_ ?_)

theorem vsIn_eq {Θ α : V} (hΘ : IsLim Θ) (hα : α ∈ Θ) : vsIn (Vs Θ) α = Vs α := by
  refine IsOrd.induction (P := fun α => α ∈ Θ → vsIn (Vs Θ) α = Vs α) (fun α _ ih hα => ?_) (hΘ.1.mem hα)
    (by unfold vsIn; prove_def) hα
  have h := recV_eq (H := fun α g : V => bigU α fun β => SetModel.sep (Vs Θ) fun x => x ⊆ app g β) α
  refine SetModel.ext fun x => ?_
  rw [vsIn, h, mem_bigU, mem_Vs']
  refine exists_congr fun β => and_congr_right fun hβ => ?_
  have hβΘ := hΘ.1.trans hβ hα
  rw [mem_sep, app_lam hβ, show recV _ β = Vs β from ih β hβ hβΘ]
  exact and_iff_right_of_imp fun hx => mem_Vs_of_subset hx (Vs_mem_Vs hΘ hβΘ)

/-- A `Σ₁` relation between the parameters, a limit ordinal `Θ` and the set `V_Θ` gives a `Σ₂` relation
between the parameters. -/
theorem S2.of_Vs {P : ∀ A : ZModel.{u}, (Fin n → A) → A → A → Prop}
    (h : S1 fun A (c : Fin (n + 2) → A) =>
      P A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) :
    S2 fun A c => ∃ Θ H, (IsLim Θ ∧ H = Vs Θ) ∧ P A c Θ H :=
  .ex (P := fun A c Θ => ∃ H, (IsLim Θ ∧ H = Vs Θ) ∧ P A c Θ H) (.ex (.and
    (S2.eq_Vs (f := fun _ c => Fin.init c (Fin.last n)) (g := fun _ c => c (Fin.last (n + 1)))
      ⟨(Fin.last n).castSucc, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) h.s2))

/-! ### HOD -/

/-- Every element of the transitive closure of `{z}` is definable from an ordinal over some `V_α` with `α < Θ`,
where `H = V_Θ`. -/
def HDIn (H Θ z : V) : Prop := ∀ x, x ∈ tc (upair z z) → ∃ α, α ∈ Θ ∧ ∃ β, β ∈ vsIn H α ∧ IsOrd β ∧
  ∃ e, e ∈ Vs (omega : V) ∧ ∅ ∈ vsIn H α ∧ x ∈ vsIn H α ∧
    ∀ y, y ∈ vsIn H α → (y = x ↔ snoc (snoc (snoc ∅ ∅) β) y ∈ Sat (vsIn H α) e)

theorem D1.hDIn {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    D1 fun A c => HDIn (f A c) (g A c) (h A c) := by
  have h1 := hg.comp_init
  have h2 := hf.comp_init.comp_init
  have h4 := h2.comp_init.comp_init
  have h5 := h4.comp_init
  unfold HDIn; prove_s1

theorem hDIn_iff {Θ z : V} (hΘ : IsLim Θ) : HDIn (Vs Θ) Θ z ↔
    ∀ x, x ∈ tc (upair z z) → ∃ α β n, α ∈ Θ ∧ IsOrd α ∧ IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n ∅ x := by
  refine forall₂_congr fun x _ => ?_
  constructor
  · rintro ⟨α, hα, β, hβ, hβO, e, he, h1, h2, h3⟩
    rw [vsIn_eq hΘ hα] at hβ h1 h2 h3
    obtain ⟨n, hn, rfl⟩ := exists_hfe he
    exact ⟨α, β, n, hα, hΘ.1.mem hα, hβO, hn, h1, h2, hβ, h3⟩
  · rintro ⟨α, β, n, hα, -, hβO, hn, h1, h2, hβ, h3⟩
    refine ⟨α, hα, β, ?_, hβO, hfe n, hfe_mem hn, ?_⟩ <;> rw [vsIn_eq hΘ hα]
    · exact hβ
    · exact ⟨h1, h2, h3⟩

theorem hD_iff_exists {z : V} : HD ∅ z ↔ ∃ Θ H, (IsLim Θ ∧ H = Vs Θ) ∧ HDIn H Θ z := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_collection (F := fun x α => IsOrd α ∧ ∃ β n, IsOrd β ∧ n ∈ (omega : V) ∧
      IsDefAt α β n ∅ x) (tc (upair z z)) (fun x hx => by
        obtain ⟨α, β, n, h1, h2, h3, h4⟩ := h x hx
        exact ⟨α, h1, β, n, h2, h3, h4⟩) (by prove_def)
    obtain ⟨Θ, hΘ, h1⟩ := cr_exists_isLim (isOrd_rk t)
    refine ⟨Θ, _, ⟨hΘ, rfl⟩, (hDIn_iff hΘ).2 fun x hx => ?_⟩
    obtain ⟨α, hα, hαO, β, n, hβ, hn, h2⟩ := ht x hx
    exact ⟨α, β, n, hΘ.1.trans (rk_ord hαO ▸ rk_mem hα) h1, hαO, hβ, hn, h2⟩
  · rintro ⟨Θ, H, ⟨hΘ, rfl⟩, h⟩ x hx
    obtain ⟨α, β, n, -, h1, h2, h3, h4⟩ := (hDIn_iff hΘ).1 h x hx
    exact ⟨α, β, n, h1, h2, h3, h4⟩

/-- **The class HOD is `Σ₂`.** One `Σ₂` formula defines HOD in all models of ZF. -/
theorem S2.hD : S2 fun A (c : Fin 1 → A) => HD ∅ (c 0) :=
  (S2.of_Vs (P := fun A c Θ H => HDIn H Θ (c 0)) (D1.hDIn (by prove_s1) (by prove_s1) (by prove_s1)).pos).congr
    fun _ _ => hD_iff_exists

/-! ### Regular cardinals and stationary sets -/

theorem D1.isInj {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    D1 fun A c => IsInj (f A c) (g A c) (h A c) := by
  have h1 := hf.comp_init.comp_init
  have h2 := hg.comp_init
  refine (by prove_s1 : D1 fun A c => IsFunc (f A c) (g A c) (h A c) ∧ ∀ a, a ∈ g A c → ∀ b, b ∈ g A c →
    app (f A c) a = app (f A c) b → a = b).congr fun A c => ?_
  exact and_congr_right fun _ => ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.D1.isInj ?_ ?_ ?_)

theorem D1.isClub {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) :
    D1 fun A c => IsClubIn (f A c) (g A c) := by
  have h1 := hf.comp_init
  have h2 := h1.comp_init
  unfold IsClubIn; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.D1.isClub ?_ ?_)

theorem D1.isLim {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) : D1 fun A c => IsLim (f A c) := by
  have h1 := hf.comp_init
  refine (by prove_s1 : D1 fun A c => IsOrd (f A c) ∧ (∃ β, β ∈ f A c ∧ β = β) ∧ ∀ β, β ∈ f A c →
    succ β ∈ f A c).congr fun A c => ?_
  unfold IsLim; simp

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.D1.isLim ?_)

theorem P1.isReg : P1 fun A (c : Fin 1 → A) => IsReg (c 0) := by
  refine P1.congr (P := fun A c => IsLim (c 0) ∧ ∀ α, ∀ f, α ∈ c 0 → IsFunc f α (c 0) →
    ∃ β, β ∈ c 0 ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β) (.and (D1.p1 (by prove_s1)) (.all (.all (D1.p1 (by prove_s1)))))
    fun A c => ?_
  exact and_congr_right fun _ => ⟨fun h α f hα hf => h α hα f hf, fun h α hα f hf => h α f hα hf⟩

theorem P1.isStatPart : P1 fun A (c : Fin 4 → A) => IsStatPart (c 0) (c 1) (c 2) (c 3) := by
  refine P1.congr (P := fun A c => (IsFn (c 0) (c 1) ∧ (∀ α, α ∈ c 1 → app (c 0) α ⊆ c 3) ∧
    (∀ α, α ∈ c 1 → ∀ β, β ∈ c 1 → ¬ α = β → ∀ x, x ∈ app (c 0) α → ¬ x ∈ app (c 0) β) ∧
      ∀ x, x ∈ c 3 → ∃ α, α ∈ c 1 ∧ x ∈ app (c 0) α) ∧
    ∀ α, ∀ C, α ∈ c 1 → IsClubIn C (c 2) → ∃ x, x ∈ app (c 0) α ∧ x ∈ C)
    (.and (D1.p1 (by prove_s1)) (.all (.all (D1.p1 (by prove_s1))))) fun A c => ?_
  rw [isStatPart_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2, fun α hα β hβ hne x hx hx' =>
      eq_empty_iff.1 (h4 α β hα hβ hne) x (mem_inter.2 ⟨hx, hx'⟩), h5⟩, fun α C hα hC => h3 α hα C hC⟩
  · rintro ⟨⟨h1, h2, h4, h5⟩, h3⟩
    exact ⟨h1, h2, fun α hα C hC => h3 α C hα hC, fun α β hα hβ hne => eq_empty_iff.2 fun x hx =>
      h4 α hα β hβ hne x (mem_inter.1 hx).1 (mem_inter.1 hx).2, h5⟩

theorem S2.eq_cofOmega : S2 fun (A : ZModel.{u}) (c : Fin 2 → A) => c 0 = cofOmega (c 1) := by
  have h1 : S1 fun A (c : Fin 3 → A) => ∅ ∈ c 2 ∧ ∃ a, ∃ f, IsInj f a omega ∧ a ⊆ c 2 ∧ ∀ β, β ∈ c 2 →
      ∃ η, η ∈ a ∧ β ∈ η := .and (D1.pos (by prove_s1)) (.ex (.ex (D1.pos (by prove_s1))))
  have h2 : ∀ (A : ZModel.{u}) (δ α : A), α ∈ cofOmega δ ↔ α ∈ δ ∧ ∅ ∈ α ∧ ∃ a, ∃ f, IsInj f a omega ∧ a ⊆ α ∧
      ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η := fun A δ α => by
    rw [mem_cofOmega]
    simp only [LeC, exists_and_right]
  refine S2.congr (P := fun A c => (c 0 ⊆ c 1 ∧ ∀ α, α ∈ c 0 → ∅ ∈ α ∧ ∃ a, ∃ f, IsInj f a omega ∧ a ⊆ α ∧
    ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η) ∧ ∀ α, α ∈ c 1 → α ∈ c 0 ∨ ¬ (∅ ∈ α ∧ ∃ a, ∃ f, IsInj f a omega ∧ a ⊆ α ∧
    ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η)) (.and (S1.s2 (.and (D1.pos (by prove_s1)) (.ball ⟨0, fun _ _ => rfl⟩ h1)))
    (P1.s2 (.of_neg (S1.congr (P := fun A c => ∃ α, α ∈ c 1 ∧ ¬ α ∈ c 0 ∧ ∅ ∈ α ∧ ∃ a, ∃ f,
      IsInj f a omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η)
        (.ex (.and (D1.pos (by prove_s1)) (.and (D1.pos (by prove_s1)) h1)))
        fun A c => by push Not; rfl)))) fun A c => ?_
  constructor
  · intro h
    rw [h]
    refine ⟨⟨fun α hα => ((h2 A _ _).1 hα).1, fun α hα => ((h2 A _ _).1 hα).2⟩, fun α hα => ?_⟩
    exact or_iff_not_imp_right.2 fun h3 => (h2 A _ _).2 ⟨hα, not_not.1 h3⟩
  · rintro ⟨⟨h3, h4⟩, h5⟩
    refine SetModel.ext fun α => ⟨fun hα => (h2 A _ _).2 ⟨h3 α hα, h4 α hα⟩, fun hα => ?_⟩
    obtain ⟨h6, h7⟩ := (h2 A _ _).1 hα
    exact (h5 α h6).resolve_right fun h8 => h8 h7

/-- The relation "`T` is a partition of `{α < κ | cof(α) = ω}` into `ρ` many stationary sets" is `Σ₂`. -/
theorem S2.isStatPart : S2 fun A (c : Fin 3 → A) => IsStatPart (c 0) (c 1) (c 2) (cofOmega (c 2)) :=
  (S2.ex (P := fun A c S => S = cofOmega (c 2) ∧ IsStatPart (c 0) (c 1) (c 2) S)
    (.and (S2.eq_cofOmega.rename ![3, 2]) (P1.s2 (P1.isStatPart.rename ![0, 1, 2, 3])))).congr
      fun A c => by simp

/-! ### Normal fine ultrafilters and HOD -/

/-- The set `P_δ(l)`, computed in the set `v`. -/
noncomputable def pkIn (v δ l : V) : V :=
  SetModel.sep v fun x => x ⊆ l ∧ ∃ β, β ∈ δ ∧ ∃ f, f ∈ v ∧ IsInj f x β

theorem S1T.pkIn {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    S1T fun A c => pkIn (f A c) (g A c) (h A c) := by
  have h1 := hh.comp_init
  have h2 := hg.comp_init
  have h3 := hf.comp_init.comp_init
  unfold Woodin2019.pkIn; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.pkIn ?_ ?_ ?_)

theorem pkIn_eq {Θ δ l : V} (hΘ : IsLim Θ) (hl : l ∈ Θ) (hδ : δ ∈ Θ) : pkIn (Vs Θ) δ l = Pk δ l := by
  refine SetModel.ext fun x => ?_
  rw [pkIn, mem_sep (by prove_def), mem_Pk]
  constructor
  · rintro ⟨-, h1, β, hβ, f, -, hf⟩
    exact ⟨h1, β, hβ, f, hf⟩
  · rintro ⟨h1, β, hβ, f, hf⟩
    have hx := mem_Vs_of_subset h1 (ord_mem_Vs hΘ hl)
    exact ⟨hx, h1, β, hβ, f, mem_Vs_of_subset hf.1.1 (prod_mem_Vs hΘ hx (ord_mem_Vs hΘ (hΘ.1.trans hβ hδ))), hf⟩

/-- `U` is a `δ`-complete normal fine ultrafilter on `P_δ(l)` with `P_δ(l) ∩ h ∈ U` and `U ∩ h ∈ h`, as far
as the set `v` tells. -/
def MeasIn (v h δ l U : V) : Prop :=
  (∀ A, A ∈ U → A ⊆ pkIn v δ l) ∧ ¬ ∅ ∈ U ∧
    (∀ A, A ∈ U → ∀ B, B ∈ v → A ⊆ B → B ⊆ pkIn v δ l → B ∈ U) ∧
    (∀ A, A ∈ v → A ⊆ pkIn v δ l → A ∈ U ∨ pkIn v δ l \ A ∈ U) ∧
    (∀ α, α ∈ δ → ∀ f, f ∈ v → IsFunc f α U →
      SetModel.sep (pkIn v δ l) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U) ∧
    (∀ x, x ∈ l → SetModel.sep (pkIn v δ l) (fun s => x ∈ s) ∈ U) ∧
    (∀ f, f ∈ v → IsFunc f (pkIn v δ l) l → SetModel.sep (pkIn v δ l) (fun s => app f s ∈ s) ∈ U →
      ∃ x, x ∈ l ∧ SetModel.sep (pkIn v δ l) (fun s => app f s = x) ∈ U) ∧
    pkIn v δ l ∩ h ∈ U ∧ U ∩ h ∈ h

theorem D1.measIn {v h d l w : ∀ A : ZModel.{u}, (Fin n → A) → A} (hv : S1T v) (hh : S1T h) (hd : S1T d)
    (hl : S1T l) (hw : S1T w) : D1 fun A c => MeasIn (v A c) (h A c) (d A c) (l A c) (w A c) := by
  have hv1 := hv.comp_init
  have hv2 := hv1.comp_init
  have hv3 := hv2.comp_init
  have hd1 := hd.comp_init
  have hd2 := hd1.comp_init
  have hl1 := hl.comp_init
  have hl2 := hl1.comp_init
  have hw1 := hw.comp_init
  have hw2 := hw1.comp_init
  unfold MeasIn
  refine .and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))))) <;> prove_s1

theorem measIn_iff {Θ h δ l U : V} (hΘ : IsLim Θ) (hl : l ∈ Θ) (hδl : δ ∈ l)
    (hh : ∀ x, x ∈ h ↔ x ∈ Vs Θ ∧ HD ∅ x) (hU : U ∈ Vs Θ) : MeasIn (Vs Θ) h δ l U ↔
      IsNormalMeasure U δ l ∧ SetModel.sep (Pk δ l) (HD ∅) ∈ U ∧ HD ∅ (SetModel.sep U (HD ∅)) := by
  have hδ := hΘ.1.trans hδl hl
  have hV := isTrans_Vs hΘ.1
  have hlV := ord_mem_Vs hΘ hl
  have hP : Pk δ l ∈ Vs Θ := mem_Vs_of_subset (fun x hx => mem_power.2 (mem_Pk.1 hx).1) (power_mem_Vs hΘ hlV)
  have h1 : Pk δ l ∩ h = SetModel.sep (Pk δ l) (HD ∅) := SetModel.ext fun x => by
    rw [mem_inter, hh, mem_sep (by prove_def)]
    exact and_congr_right fun hx => and_iff_right (hV _ hP _ hx)
  have h2 : U ∩ h = SetModel.sep U (HD ∅) := SetModel.ext fun x => by
    rw [mem_inter, hh, mem_sep (by prove_def)]
    exact and_congr_right fun hx => and_iff_right (hV _ hU _ hx)
  have h3 : U ∩ h ∈ Vs Θ := mem_Vs_of_subset (fun x hx => (mem_inter.1 hx).1) hU
  unfold MeasIn
  rw [pkIn_eq hΘ hl hδ, h1, hh, and_iff_right h3, h2]
  constructor
  · rintro ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨⟨h4, h5, fun A B hA hAB hB => h6 A hA B (mem_Vs_of_subset hB hP) hAB hB,
      fun A hA => h7 A (mem_Vs_of_subset hA hP) hA, fun α f hα hf => h8 α hα f ?_ hf, h9,
      fun f hf hfs => ?_⟩, h11⟩
    · exact mem_Vs_of_subset hf.1 (prod_mem_Vs hΘ (ord_mem_Vs hΘ (hΘ.1.trans hα hδ)) hU)
    · obtain ⟨x, -, hx⟩ := h10 f (mem_Vs_of_subset hf.1 (prod_mem_Vs hΘ hP hlV)) hf hfs
      exact ⟨x, hx⟩
  · rintro ⟨⟨h4, h5, h6, h7, h8, h9, h10⟩, h11⟩
    refine ⟨h4, h5, fun A hA B _ hAB hB => h6 A B hA hAB hB, fun A _ hA => h7 A hA,
      fun α hα f _ hf => h8 α f hα hf, h9, fun f _ hf hfs => ?_, h11⟩
    obtain ⟨x, hx⟩ := h10 f hf hfs
    refine ⟨x, ?_, hx⟩
    by_contra hxl
    refine h5 ?_
    convert hx using 1
    refine (eq_empty_iff.2 fun s hs => hxl ?_).symm
    obtain ⟨h12, h13⟩ := (mem_sep (by prove_def)).1 hs
    exact h13 ▸ hf.app_mem h12

/-- The failure of the conclusion of Theorem 6.33 at an ordinal `l > δ`: there is no normal fine ultrafilter
`U` on `P_δ(l)` with `P_δ(l) ∩ HOD ∈ U` and `U ∩ HOD ∈ HOD`. This relation between `δ` and `l` is `Σ₃`. -/
theorem S3.no_measure : S3 fun (A : ZModel.{u}) (c : Fin 2 → A) => (IsOrd (c 1) ∧ c 0 ∈ c 1) ∧
    ¬ ∃ U, IsNormalMeasure U (c 0) (c 1) ∧ SetModel.sep (Pk (c 0) (c 1)) (HD ∅) ∈ U ∧
      HD ∅ (SetModel.sep U (HD ∅)) := by
  have h1 : S2 fun (A : ZModel.{u}) (c : Fin 5 → A) => ((IsLim (c 2) ∧ c 3 = Vs (c 2)) ∧ HD ∅ (c 4)) ∧
      (IsOrd (c 1) ∧ c 1 ∈ c 2 ∧ c 0 ∈ c 1 ∧ c 4 ⊆ c 3 ∧
        ∀ U, U ∈ c 3 → ¬ MeasIn (c 3) (c 4) (c 0) (c 1) U) := by
    refine .and (.and (S2.eq_Vs ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩) (S2.hD.rename ![4])) (D1.s2 ?_)
    refine .and (by prove_s1) (.and (by prove_s1) (.and (by prove_s1) (.and (by prove_s1) (.ball ?_ (.not
      (Woodin2019.D1.measIn ?_ ?_ ?_ ?_ ?_)))))) <;> prove_s1
  have h2 : P2 fun (A : ZModel.{u}) (c : Fin 5 → A) => ∀ x, x ∈ c 3 → HD ∅ x → x ∈ c 4 := by
    refine .of_neg (S2.congr (P := fun A c => ∃ x, (x ∈ c 3 ∧ ¬ x ∈ c 4) ∧ HD ∅ x)
      (.ex (.and (D1.s2 (by prove_s1)) (S2.hD.rename ![5]))) fun A c => ?_)
    push Not
    exact exists_congr fun x => by tauto
  refine S3.congr (P := fun (A : ZModel.{u}) (c : Fin 2 → A) => ∃ Θ v h : A, (((IsLim Θ ∧ v = Vs Θ) ∧ HD ∅ h) ∧
    (IsOrd (c 1) ∧ c 1 ∈ Θ ∧ c 0 ∈ c 1 ∧ h ⊆ v ∧ ∀ U, U ∈ v → ¬ MeasIn v h (c 0) (c 1) U)) ∧
      ∀ x, x ∈ v → HD ∅ x → x ∈ h) (.ex (.ex (.ex (h1.and_p2 h2)))) fun A c => ?_
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    obtain ⟨Θ, hΘ, hl⟩ := cr_exists_isLim h3
    have hm : ∀ x, x ∈ SetModel.sep (Vs Θ) (HD ∅) ↔ x ∈ Vs Θ ∧ HD ∅ x := fun x => mem_sep (by prove_def)
    refine ⟨Θ, Vs Θ, SetModel.sep (Vs Θ) (HD ∅), ⟨⟨⟨hΘ, rfl⟩, .of_subset (IsOD.op₁ (F := fun _ x =>
      SetModel.sep (Vs x) (HD ∅)) (by prove_up) (.ord hΘ.1)) fun x hx => ((hm x).1 hx).2⟩, h3, hl, h4,
      fun x hx => ((hm x).1 hx).1, fun U hU h6 => h5 ⟨U, (measIn_iff hΘ hl h4 hm hU).1 h6⟩⟩,
      fun x h6 h7 => (hm x).2 ⟨h6, h7⟩⟩
  · rintro ⟨Θ, _, h, ⟨⟨⟨hΘ, rfl⟩, hh⟩, h3, hl, h4, h5, h6⟩, h7⟩
    refine ⟨⟨h3, h4⟩, fun ⟨U, hU⟩ => ?_⟩
    have hUV : U ∈ Vs Θ := mem_Vs_of_subset (fun x hx => mem_power.2 (hU.1.subset x hx)) (power_mem_Vs hΘ
      (mem_Vs_of_subset (fun x hx => mem_power.2 (mem_Pk.1 hx).1) (power_mem_Vs hΘ (ord_mem_Vs hΘ hl))))
    exact h6 U hUV ((measIn_iff hΘ hl h4 (fun x => ⟨fun hx => ⟨h5 x hx, hh.mem hx⟩, fun hx => h7 x hx.1 hx.2⟩)
      hUV).2 hU)

end Woodin2019
