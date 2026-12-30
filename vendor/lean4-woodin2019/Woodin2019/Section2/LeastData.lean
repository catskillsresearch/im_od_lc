module

public import Woodin2019.Section2.Continuum

/-!
# The wellordering of the reals by their least data (Section 2)

Let `V = Ultimate-L`. By the proof of Theorem 2.7(1) there is, for every real `x`, a universally Baire set `E`
that codes `x`: the coding formula of `SetModel.Determinacy.CodedModels` holds for `E` and `x`. Then `x` is
defined, from ordinals `α, ξ < β` and `m < ω`, in the level `L_β(P)` of the constructible hierarchy over a closed
family `P`, and `P` is coded by `E` and a real.

* `UbData Q x β P α ξ m`: the tuple `(β, P, α, ξ, m)` defines `x`, where `P` is coded by an element of `Q` and a
  real.
* `UbLex`: the lexicographic order of these tuples, for the inclusion of the families `P`.
* `UbBefore E x y`: the family `Q = Fam E` is the least one with an element that codes `x`, no smaller family has
  an element that codes `y`, and if `y` is coded in `Q` too, then some data of `x` for `Q` precede all the data
  of `y` for `Q`.
* `ub_exists_least_real`: every nonempty set of reals has an element that is before all others.
* `ubWO V`: the set of the pairs `(x, y)` of reals such that `UbBefore E x y` for some universally Baire set `E`.
  `ub_isWellOn_ubWO`: it is a wellordering of `ℝ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-- The tuple `(β, P, α, ξ, m)` defines the real `x`, and the family `P` is coded by an element of `Q` and a
real. -/
def UbData (Q x β P α ξ m : V) : Prop :=
  (∃ E, E ∈ Q ∧ ∃ p, p ∈ Rl V ∧ P = codedFam E p) ∧ LvDat P β α ξ m x

@[defn] protected theorem DP.ubData {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => UbData (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by
  unfold Woodin2019.UbData; prove_def

/-- The set `E` of reals codes the real `x`. -/
def UbCodes (E x : V) : Prop := codedFormula.{u}.Real E ![x]

@[defn] protected theorem DP.ubCodes {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => UbCodes (f c) (g c) :=
  (DP.real codedFormula.{u} hf (t := ![g]) fun i => by fin_cases i; exact hg).congr fun c =>
    iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))

/-- The lexicographic order of the tuples `(β, P, α, ξ, m)`. -/
def UbLex (β P α ξ m β' P' α' ξ' m' : V) : Prop :=
  β ∈ β' ∨ β = β' ∧ ((P ⊆ P' ∧ P ≠ P') ∨ P = P' ∧ (α ∈ α' ∨ α = α' ∧ (ξ ∈ ξ' ∨ ξ = ξ' ∧ m ∈ m')))

theorem UbLex.asymm {β P α ξ m β' P' α' ξ' m' : V} (h : UbLex β P α ξ m β' P' α' ξ' m') :
    ¬ UbLex β' P' α' ξ' m' β P α ξ m := by
  have key : ∀ {A B : Prop} {x y : V}, (x ∈ y ∨ x = y ∧ A) → (y ∈ x ∨ y = x ∧ B) → A ∧ B := by
    rintro A B x y (h | ⟨rfl, h⟩) (h' | ⟨h1, h'⟩)
    · exact (mem_asymm h h').elim
    · exact (mem_irrefl _ (h1 ▸ h)).elim
    · exact (mem_irrefl _ h').elim
    · exact ⟨h, h'⟩
  intro h'
  obtain ⟨h1, h2⟩ := key h h'
  rcases h1 with ⟨h1, h3⟩ | ⟨rfl, h1⟩
  · rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact h3 (Subset.antisymm h1 h2)
    · exact h3 h2.symm
  · rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h2 rfl
    · obtain ⟨h1, h2⟩ := key h1 h2
      obtain ⟨h1, h2⟩ := key h1 h2
      exact mem_asymm h1 h2

/-- The family `Fam E` is the least one with an element that codes `x`, no smaller family has an element that
codes `y`, and if an element of `Fam E` codes `y`, then some data of `x` precede all the data of `y`. -/
def UbBefore (E x y : V) : Prop :=
  UbCodes E x ∧ (∀ E', E' ∈ Fam E → UbCodes E' x → E ∈ Fam E') ∧ (∀ E', E' ∈ Fam E → UbCodes E' y → E ∈ Fam E') ∧
    ∃ β P α ξ m, UbData (Fam E) x β P α ξ m ∧ ((∀ E', E' ∈ Fam E → ¬ UbCodes E' y) ∨
      ∀ β' P' α' ξ' m', UbData (Fam E) y β' P' α' ξ' m' → UbLex β P α ξ m β' P' α' ξ' m')

@[defn] protected theorem DP.ubBefore {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => UbBefore (f₁ c) (f₂ c) (f₃ c) := by
  unfold Woodin2019.UbBefore Woodin2019.UbLex; prove_def

variable (V) in
/-- The pairs `(x, y)` of reals such that the least data of `x` precede those of `y`. -/
noncomputable def ubWO : V :=
  sep (prod (Rl V) (Rl V)) fun z => ∃ x y, z = opair x y ∧ ∃ E, IsUB E ∧ UbBefore E x y

theorem mem_ubWO {x y : V} :
    opair x y ∈ ubWO V ↔ x ∈ Rl V ∧ y ∈ Rl V ∧ ∃ E, IsUB E ∧ UbBefore E x y := by
  rw [ubWO, mem_sep, opair_mem_prod, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ⟨x, y, rfl, h⟩⟩
  rintro ⟨x', y', h, h1⟩
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h
  exact h1

end Defs

variable [IsZFC V] {E x y : V}

/-- Every real is coded by a universally Baire set, if `V = Ultimate-L`. -/
theorem ub_exists_ubCodes (hU : IsUltimateL V) (hx : x ∈ Rl V) : ∃ E, IsUB E ∧ UbCodes E x := by
  obtain ⟨S, _, _, _, e, d, hd⟩ := ub_exists_countable ![x]
  have h1 : UP.{u} fun A (c : Fin 1 → A) => c 0 ∈ Rl A := by prove_up
  have h2 : UP.{u} fun A (c : Fin 1 → A) => ∃ E, IsUB E ∧ codedFormula.{u}.Real E c :=
    .ex (.and (by prove_up) ((UP.real codedFormula.{u} (f := fun _ c => c (Fin.last 1))
      (t := fun i _ c => c i.castSucc) (by prove_up) fun i => .var _).congr fun _ _ => Iff.rfl))
  have hd' : (fun i => e (d i)) = ![x] := funext hd
  have h3 := (h1.map_iff e d).1 (by rw [hd']; exact hx)
  obtain ⟨E, hE, h4⟩ := ub_exists_coded (ub_isUltimateL_of_emb e hU) h3
  have h6 := (h2.map_iff e d).2 ⟨E, hE, by
    rwa [show d = ![d 0] from funext fun i => by fin_cases i; rfl]⟩
  rwa [hd'] at h6

/-- The elements of the least closed family with the universally Baire element `E` are universally Baire. -/
theorem ub_isUB_of_mem_Fam {E' : V} (hE : IsUB E) (h : E' ∈ Fam E) : IsUB E' := by
  obtain ⟨f, hf, rfl | rfl⟩ := mem_Fam.1 h
  · exact hE.pre hf.isCts
  · exact hE.compl.pre hf.isCts

theorem ub_isClFam_Fam (hE : IsUB E) : IsClFam (Fam E) ∧ ∀ B, B ∈ Fam E → IsUB B :=
  ⟨isClFam_Fam hE.1, fun _ => ub_isUB_of_mem_Fam hE⟩

/-- The families in the data for universally Baire codes consist of universally Baire sets. -/
theorem UbData.isClFam (hW : ManyWoodin V) (hE : IsUB E) {β P α ξ m : V}
    (h : UbData (Fam E) x β P α ξ m) : IsClFam P ∧ ∀ B, B ∈ P → IsUB B := by
  obtain ⟨⟨E', hE', p, hp, rfl⟩, h⟩ := h
  have hE1 := ub_isUB_of_mem_Fam hE hE'
  refine ⟨h.1, fun B hB => theorem2_4_1 hW hE1 (h.1.sub B hB) (InL.mem ?_ hB)⟩
  obtain ⟨p, rfl⟩ := InL.exists_real E' hp
  have hR : InL.emb (opair E' (Rl V)) (Rl _) = Rl V := InL.coe_Rl E'
  have hp' : p ∈ Rl (classSub (InL (opair E' (Rl V)))) := by
    have h1 : InL.emb (opair E' (Rl V)) p ∈ InL.emb (opair E' (Rl V)) (Rl _) :=
      (iff_of_eq (congrArg (_ ∈ ·) hR)).2 hp
    exact (InL.emb (opair E' (Rl V))).mem_iff.1 h1
  have h1 := (InL.emb (opair E' (Rl V))).map_codedFam hR (E := InL.set E') hp'
  exact h1 ▸ Subtype.property (codedFam (InL.set E') p)

theorem UbCodes.exists_data (hx : x ∈ Rl V) {E' : V} (hE : E' ∈ Fam E) (h : UbCodes E' x) :
    ∃ β P α ξ m, UbData (Fam E) x β P α ξ m := by
  obtain ⟨p, hp, β, α, ξ, m, h1⟩ := exists_dat_of_codedFormula hx h
  exact ⟨β, _, α, ξ, m, ⟨E', hE, p, hp, rfl⟩, h1⟩

theorem ub_fam_eq_of_mem {E E' : V} (hE : IsUB E) (h : E' ∈ Fam E) (h' : E ∈ Fam E') : Fam E' = Fam E :=
  Subset.antisymm ((ub_isClFam_Fam hE).1.fam_subset h)
    ((ub_isClFam_Fam (ub_isUB_of_mem_Fam hE h)).1.fam_subset h')

/-- **Every nonempty set of reals has an element that is before all others.** -/
theorem ub_exists_least_real (hU : IsUltimateL V) {S : V} (hS : S ⊆ Rl V) (h0 : ∃ x, x ∈ S) :
    ∃ x, x ∈ S ∧ ∀ y, y ∈ S → y ≠ x → ∃ E, IsUB E ∧ UbBefore E x y := by
  have hW := hU.manyWoodin
  -- the least family with an element that codes some real of `S`
  obtain ⟨Q, hQ, hQ1⟩ := ub_exists_least_clFam hW
    (S := sep (power (power (Rl V))) fun Q => ∃ E, IsUB E ∧ (∃ x, x ∈ S ∧ UbCodes E x) ∧ Q = Fam E)
    (fun Q hQ => by
      obtain ⟨-, E, hE, -, rfl⟩ := (mem_sep).1 hQ
      exact ub_isClFam_Fam hE)
    (by
      obtain ⟨x, hx⟩ := h0
      obtain ⟨E, hE, h1⟩ := ub_exists_ubCodes hU (hS x hx)
      exact ⟨Fam E, (mem_sep).2 ⟨mem_power.2 fun B hB => mem_power.2 ((ub_isClFam_Fam hE).1.sub B hB),
        E, hE, ⟨x, hx, h1⟩, rfl⟩⟩)
  obtain ⟨-, E, hE, ⟨x₁, hx₁, h1⟩, rfl⟩ := (mem_sep).1 hQ
  have hmin : ∀ x E', x ∈ S → E' ∈ Fam E → UbCodes E' x → E ∈ Fam E' := fun x E' hx hE' h => by
    have hE1 := ub_isUB_of_mem_Fam hE hE'
    exact hQ1 (Fam E') ((mem_sep).2 ⟨mem_power.2 fun B hB => mem_power.2 ((ub_isClFam_Fam hE1).1.sub B hB),
      E', hE1, ⟨x, hx, h⟩, rfl⟩) E (mem_Fam_self hE.1)
  -- the least data of the reals of `S` that are coded there
  obtain ⟨β₁, P₁, α₁, ξ₁, m₁, h2⟩ := h1.exists_data (hS _ hx₁) (mem_Fam_self hE.1)
  have hT₁ : x₁ ∈ S ∧ ∃ E', E' ∈ Fam E ∧ UbCodes E' x₁ := ⟨hx₁, E, mem_Fam_self hE.1, h1⟩
  obtain ⟨β, hβO, ⟨x₂, P₂, α₂, ξ₂, m₂, hT₂, h3⟩, hβ⟩ := h2.2.2.1.exists_least
    (P := fun β => ∃ x P α ξ m, (x ∈ S ∧ ∃ E', E' ∈ Fam E ∧ UbCodes E' x) ∧ UbData (Fam E) x β P α ξ m)
    ⟨x₁, P₁, α₁, ξ₁, m₁, hT₁, h2⟩
  obtain ⟨P, hP, hP1⟩ := ub_exists_least_clFam hW
    (S := sep (power (power (Rl V))) fun P => ∃ x α ξ m,
      (x ∈ S ∧ ∃ E', E' ∈ Fam E ∧ UbCodes E' x) ∧ UbData (Fam E) x β P α ξ m)
    (fun P hP => by
      obtain ⟨-, x, α, ξ, m, -, h⟩ := (mem_sep).1 hP
      exact h.isClFam hW hE)
    ⟨P₂, (mem_sep).2 ⟨mem_power.2 fun B hB => mem_power.2 ((h3.isClFam hW hE).1.sub B hB),
      x₂, α₂, ξ₂, m₂, hT₂, h3⟩⟩
  obtain ⟨-, x₃, α₃, ξ₃, m₃, hT₃, h4⟩ := (mem_sep).1 hP
  obtain ⟨α, -, ⟨x₄, ξ₄, m₄, hT₄, h5⟩, hα⟩ := (hβO.mem h4.2.2.2.1).exists_least
    (P := fun α => ∃ x ξ m, (x ∈ S ∧ ∃ E', E' ∈ Fam E ∧ UbCodes E' x) ∧ UbData (Fam E) x β P α ξ m)
    ⟨x₃, ξ₃, m₃, hT₃, h4⟩
  obtain ⟨ξ, -, ⟨x₅, m₅, hT₅, h6⟩, hξ⟩ := (hβO.mem h5.2.2.2.2.1).exists_least
    (P := fun ξ => ∃ x m, (x ∈ S ∧ ∃ E', E' ∈ Fam E ∧ UbCodes E' x) ∧ UbData (Fam E) x β P α ξ m)
    ⟨x₄, m₄, hT₄, h5⟩
  obtain ⟨m, -, ⟨x, hT, h7⟩, hm⟩ := (isOrd_of_mem_omega h6.2.2.2.2.2.1).exists_least
    (P := fun m => ∃ x, (x ∈ S ∧ ∃ E', E' ∈ Fam E ∧ UbCodes E' x) ∧ UbData (Fam E) x β P α ξ m)
    ⟨x₅, hT₅, h6⟩
  have hlt : ∀ {a b : V}, IsOrd a → IsOrd b → a ∉ b → b ∈ a ∨ b = a := fun {a b} ha hb h =>
    (hb.trichotomy ha).elim .inl fun h1 => h1.elim .inr fun h1 => (h h1).elim
  obtain ⟨hxS, E', hE', h8⟩ := hT
  have hF := ub_fam_eq_of_mem hE hE' (hmin x E' hxS hE' h8)
  refine ⟨x, hxS, fun y hy hne => ⟨E', ub_isUB_of_mem_Fam hE hE', h8, ?_⟩⟩
  have h9 : ∀ z, z ∈ S → ∀ E₁, E₁ ∈ Fam E' → UbCodes E₁ z → E' ∈ Fam E₁ := fun z hz E₁ hE₁ h => by
    rw [hF] at hE₁
    rw [ub_fam_eq_of_mem hE hE₁ (hmin z E₁ hz hE₁ h)]; exact hE'
  refine ⟨h9 x hxS, h9 y hy, β, P, α, ξ, m, ?_⟩
  rw [hF]
  refine ⟨h7, or_iff_not_imp_left.2 fun h10 β' P' α' ξ' m' h11 => ?_⟩
  push Not at h10
  have hT' : y ∈ S ∧ ∃ E', E' ∈ Fam E ∧ UbCodes E' y := ⟨hy, h10⟩
  have hβ'O := h11.2.2.1
  rcases hlt hβ'O hβO fun h => hβ β' h ⟨y, P', α', ξ', m', hT', h11⟩ with h | rfl
  · exact .inl h
  refine .inr ⟨rfl, ?_⟩
  have h12 : P ⊆ P' := hP1 P' ((mem_sep).2 ⟨mem_power.2 fun B hB =>
    mem_power.2 ((h11.isClFam hW hE).1.sub B hB), y, α', ξ', m', hT', h11⟩)
  by_cases h13 : P = P'
  swap
  · exact .inl ⟨h12, h13⟩
  subst h13
  refine .inr ⟨rfl, ?_⟩
  rcases hlt (hβO.mem h11.2.2.2.1) (hβO.mem h7.2.2.2.1)
    fun h => hα α' h ⟨y, ξ', m', hT', h11⟩ with h | rfl
  · exact .inl h
  refine .inr ⟨rfl, ?_⟩
  rcases hlt (hβO.mem h11.2.2.2.2.1) (hβO.mem h7.2.2.2.2.1)
    fun h => hξ ξ' h ⟨y, m', hT', h11⟩ with h | rfl
  · exact .inl h
  refine .inr ⟨rfl, ?_⟩
  rcases hlt (isOrd_of_mem_omega h11.2.2.2.2.2.1) (isOrd_of_mem_omega h7.2.2.2.2.2.1)
    fun h => hm m' h ⟨y, hT', h11⟩ with h | rfl
  · exact h
  · exact (hne (h11.2.unique h7.2)).elim

/-- The relation "the least data of `x` precede those of `y`" is asymmetric. -/
theorem ub_before_asymm (hW : ManyWoodin V) {E F : V} (hE : IsUB E) (hF : IsUB F) (h : UbBefore E x y) :
    ¬ UbBefore F y x := fun h' => by
  have h1 : Fam E = Fam F := by
    rcases ub_clFam_comparable hW (ub_isClFam_Fam hE) (ub_isClFam_Fam hF) with h1 | h1
    · have h2 := h1 E (mem_Fam_self hE.1)
      exact ub_fam_eq_of_mem hF h2 (h'.2.2.1 E h2 h.1)
    · have h2 := h1 F (mem_Fam_self hF.1)
      exact (ub_fam_eq_of_mem hE h2 (h.2.2.1 F h2 h'.1)).symm
  obtain ⟨h2, -, -, β, P, α, ξ, m, h3, h4⟩ := h
  obtain ⟨h2', -, -, β', P', α', ξ', m', h3', h4'⟩ := h'
  rw [← h1] at h3' h4'
  have h5 := h4.resolve_left (fun h => h F (h1 ▸ mem_Fam_self hF.1) h2') _ _ _ _ _ h3'
  exact h5.asymm (h4'.resolve_left (fun h => h E (mem_Fam_self hE.1) h2) _ _ _ _ _ h3)

/-- **The reals are well-ordered by their least data** if `V = Ultimate-L`. -/
theorem ub_isWellOn_ubWO (hU : IsUltimateL V) : IsWellOn (ubWO V) (Rl V) := by
  have hW := hU.manyWoodin
  have ha : ∀ {x y : V}, opair x y ∈ ubWO V → opair y x ∉ ubWO V := fun h h' => by
    obtain ⟨-, -, E, hE, h⟩ := mem_ubWO.1 h
    obtain ⟨-, -, F, hF, h'⟩ := mem_ubWO.1 h'
    exact ub_before_asymm hW hE hF h h'
  have hl : ∀ S, S ⊆ Rl V → (∃ x, x ∈ S) → ∃ x, x ∈ S ∧ ∀ y, y ∈ S → y ≠ x → opair x y ∈ ubWO V :=
    fun S hS h0 => by
      obtain ⟨x, hx, h⟩ := ub_exists_least_real hU hS h0
      exact ⟨x, hx, fun y hy hne => mem_ubWO.2 ⟨hS x hx, hS y hy, h y hy hne⟩⟩
  refine ⟨fun x hx y hy z hz hxy hyz => ?_, fun x hx y hy => ?_, fun B hB h0 => ?_⟩
  · have hne : x ≠ y := by rintro rfl; exact ha hxy hxy
    have hne' : y ≠ z := by rintro rfl; exact ha hyz hyz
    obtain ⟨w, hw, h⟩ := hl (upair x x ∪ upair y z)
      (fun w hw => by
        rcases mem_union.1 hw with hw | hw <;> rcases mem_upair.1 hw with rfl | rfl <;> assumption)
      ⟨x, mem_union.2 (.inl (mem_upair.2 (.inl rfl)))⟩
    have h1 := h x (mem_union.2 (.inl (mem_upair.2 (.inl rfl))))
    have h2 := h y (mem_union.2 (.inr (mem_upair.2 (.inl rfl))))
    have h3 := h z (mem_union.2 (.inr (mem_upair.2 (.inr rfl))))
    have h4 : w = x := by
      rcases mem_union.1 hw with hw | hw
      · exact (mem_upair.1 hw).elim id id
      rcases mem_upair.1 hw with rfl | rfl
      · exact (ha hxy (h1 hne)).elim
      · exact (ha hyz (h2 hne')).elim
    subst h4
    refine h3 ?_
    rintro rfl
    exact ha hxy hyz
  · by_cases hne : x = y
    · exact .inr (.inl hne)
    obtain ⟨w, hw, h⟩ := hl (upair x y)
      (fun w hw => by rcases mem_upair.1 hw with rfl | rfl <;> assumption) ⟨x, mem_upair.2 (.inl rfl)⟩
    rcases mem_upair.1 hw with rfl | rfl
    · exact .inl (h y (mem_upair.2 (.inr rfl)) (Ne.symm hne))
    · exact .inr (.inr (h x (mem_upair.2 (.inl rfl)) hne))
  · obtain ⟨x, hx, h⟩ := hl B hB h0
    refine ⟨x, hx, fun y hy h1 => ?_⟩
    by_cases hne : y = x
    · subst hne; exact ha h1 h1
    · exact ha h1 (h y hy hne)

end Woodin2019
