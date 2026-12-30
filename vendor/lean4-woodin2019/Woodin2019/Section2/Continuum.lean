module

public import Woodin2019.Basic.Cardinals
public import Woodin2019.Section1.ConstructibleOrder
public import Woodin2019.Section2.CodedReals

/-!
# The reals of the models `HOD^{L(A, ℝ)}` and the continuum hypothesis

Suppose that there is a proper class of Woodin cardinals.

* `ub_inL_or`: of two universally Baire sets `E` and `F`, one belongs to `L(·, ℝ)` of the other.
* `ub_isHODL_mono`: if `E ∈ L(F, ℝ)`, then the reals of `HOD^{L(E, ℝ)}` are in `HOD^{L(F, ℝ)}`.
* `ub_countable_hodl`: `HOD^{L(E, ℝ)}` has countably many reals.
* `ub_exists_isHODL`: if `V = Ultimate-L`, then every real belongs to `HOD^{L(E, ℝ)}` for some
  universally Baire set `E`.
* `ub_ch`: so, if `V = Ultimate-L`, the set of the reals is the union of a chain of countable sets,
  and CH holds.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {A E F x : V}

/-- The set of the sets of reals of `L(E, ℝ)`. -/
noncomputable def ubPw (E : V) : V := sep (power (Rl V)) (InL (opair E (Rl V)))

theorem mem_ubPw {B : V} : B ∈ ubPw E ↔ B ⊆ Rl V ∧ InL (opair E (Rl V)) B := by
  rw [ubPw, mem_sep, mem_power]

theorem ub_emb_ubPw (E : V) :
    InL.emb (opair E (Rl V)) (power (Rl (classSub (InL (opair E (Rl V)))))) = ubPw E := by
  have hR : InL.emb (opair E (Rl V)) (Rl _) = Rl V := InL.coe_Rl E
  refine (InL.emb (opair E (Rl V))).eq_of fun B => ?_
  rw [mem_ubPw]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨B, h2⟩, mem_power.2 ((InL.emb (opair E (Rl V))).subset_iff.1 (hR.symm ▸ h1)), rfl⟩
  · rintro ⟨B, h1, rfl⟩
    have h2 := (InL.emb (opair E (Rl V))).subset_iff.2 (mem_power.1 h1)
    exact ⟨by rwa [hR] at h2, B.property⟩

theorem inL_ubPw (E : V) : InL (opair E (Rl V)) (ubPw E) := by
  rw [← ub_emb_ubPw E]; exact Subtype.property _

theorem isClFam_ubPw (E : V) : IsClFam (ubPw E) := by
  rw [← ub_emb_ubPw E, (InL.emb (opair E (Rl V))).isClFam_iff (InL.coe_Rl E)]
  exact isClFam_power

/-- If `E` belongs to `L(F, ℝ)`, then `L(E, ℝ)` is contained in `L(F, ℝ)`. -/
theorem ub_inL_trans (h : InL (opair F (Rl V)) E) {z : V} (hz : InL (opair E (Rl V)) z) :
    InL (opair F (Rl V)) z := (InL.opair_mem h (inL_right _ _)).trans hz

/-- **Two universally Baire sets.** One of them belongs to `L(·, ℝ)` of the other. -/
theorem ub_inL_or (hW : ManyWoodin V) (hE : IsUB E) (hF : IsUB F) :
    InL (opair F (Rl V)) E ∨ InL (opair E (Rl V)) F := by
  have h1 : ∀ {E : V}, IsUB E → E ∈ ubPw E := fun hE => mem_ubPw.2 ⟨hE.1, inL_left _ _⟩
  have h2 : ∀ {E : V}, IsUB E → IsClFam (ubPw E) ∧ ∀ B, B ∈ ubPw E → IsUB B := fun hE =>
    ⟨isClFam_ubPw _, fun B hB => theorem2_4_1 hW hE (mem_ubPw.1 hB).1 (mem_ubPw.1 hB).2⟩
  exact (ub_clFam_comparable hW (h2 hE) (h2 hF)).imp (fun h => (mem_ubPw.1 (h E (h1 hE))).2)
    fun h => (mem_ubPw.1 (h F (h1 hF))).2

/-- If `E ∈ L(F, ℝ)` for a universally Baire set `F`, then the reals of `HOD^{L(E, ℝ)}` belong to
`HOD^{L(F, ℝ)}`. A real of `HOD^{L(E, ℝ)}` is definable from ordinals in a level over the family of all
sets of reals of `L(E, ℝ)`, and this family is ordinal definable in `L(F, ℝ)`. -/
theorem ub_isHODL_mono (hW : ManyWoodin V) (hE : E ⊆ Rl V) (hF : IsUB F)
    (h : InL (opair F (Rl V)) E) (hx : x ∈ Rl V) (h1 : IsHODL (opair E (Rl V)) x) :
    IsHODL (opair F (Rl V)) x := by
  have hR : InL.emb (opair E (Rl V)) (Rl _) = Rl V := InL.coe_Rl E
  obtain ⟨x, rfl⟩ := InL.exists_real E hx
  have hER : InL.set E ⊆ Rl (classSub (InL (opair E (Rl V)))) :=
    (InL.emb (opair E (Rl V))).subset_iff.1 (hR.symm ▸ hE)
  obtain ⟨β, α, ξ, m, h2⟩ := exists_lvDat hER (InL.forall_set E) ((isHODL_iff x).1 h1).isOD
  have h3 := ((InL.emb (opair E (Rl V))).lvDat_iff hR).2 h2
  rw [ub_emb_ubPw] at h3
  exact ub_isHODL_of_lvDat hW hF hx h3 (ub_inL_trans h (inL_ubPw E))

/-- **The reals of `HOD^{L(E, ℝ)}` are countable**, because AD holds in `L(E, ℝ)`. -/
theorem ub_countable_hodl (hW : ManyWoodin V) (hE : IsUB E) :
    sep (Rl V) (IsHODL (opair E (Rl V))) ≼ᶜ omega := by
  have hR : InL.emb (opair E (Rl V)) (Rl _) = Rl V := InL.coe_Rl E
  have h1 : sep (Rl (classSub (InL (opair E (Rl V))))) (HD ∅) ≼ᶜ omega := by
    refine (leC_of_subset fun x hx => ?_).trans ((ub_ad hW hE).countable_HD_power
      ((prod_leC (.refl omega) (.refl omega)).trans omega_prod_leC) ∅)
    obtain ⟨h1, h2⟩ := (mem_sep).1 hx
    exact (mem_sep).2 ⟨mem_power.2 (mem_Rl.1 h1).1, h2⟩
  have h2 := (InL.emb (opair E (Rl V))).leC h1
  rw [EndEmb.map_omega] at h2
  refine (leC_of_subset fun x hx => ?_).trans h2
  obtain ⟨h3, h4⟩ := (mem_sep).1 hx
  obtain ⟨x, rfl⟩ := InL.exists_real E h3
  exact (InL.emb (opair E (Rl V))).mem_iff.2 ((mem_sep).2
    ⟨(InL.emb (opair E (Rl V))).mem_iff.1 (hR.symm ▸ h3), (isHODL_iff x).1 h4⟩)

/-- **Every real belongs to `HOD^{L(E, ℝ)}`** for some universally Baire set `E`, if `V = Ultimate-L`.
-/
theorem ub_exists_isHODL (hU : IsUltimateL V) (hx : x ∈ Rl V) :
    ∃ E : V, IsUB E ∧ IsHODL (opair E (Rl V)) x := by
  obtain ⟨E, hE, p, hp, β, α, ξ, m, h⟩ := ub_exists_lvDat hU hx
  refine ⟨E, hE, ub_isHODL_of_lvDat hU.manyWoodin hE hx h ?_⟩
  obtain ⟨p, rfl⟩ := InL.exists_real E hp
  have hR : InL.emb (opair E (Rl V)) (Rl _) = Rl V := InL.coe_Rl E
  have hp' : p ∈ Rl (classSub (InL (opair E (Rl V)))) := by
    have h1 : InL.emb (opair E (Rl V)) p ∈ InL.emb (opair E (Rl V)) (Rl _) :=
      (iff_of_eq (congrArg (_ ∈ ·) hR)).2 hp
    exact (InL.emb (opair E (Rl V))).mem_iff.1 h1
  have h1 := (InL.emb (opair E (Rl V))).map_codedFam hR (E := InL.set E) hp'
  exact h1 ▸ Subtype.property (codedFam (InL.set E) p)

/-- **The continuum hypothesis** holds if `V = Ultimate-L`: the set of the reals has size at most
`ω₁`. Otherwise take `ω₁` many reals `x_α`, and universally Baire sets `B_α` with
`x_α ∈ HOD^{L(B_α, ℝ)}`. If a real `y` belongs to `HOD^{L(E, ℝ)}`, then this model does not contain
all the reals `x_α`, so that `E ∈ L(B_α, ℝ)` for some `α`, and `y` is one of the countably many reals
of `HOD^{L(B_α, ℝ)}`. -/
theorem ub_ch (hU : IsUltimateL V) : Rl V ≼ᶜ cardSucc omega := by
  have hW := hU.manyWoodin
  have hω1 := isOmega1_cardSucc (V := V)
  rcases leC_total (Rl V) (cardSucc omega) with h | ⟨j, hj⟩
  · exact h
  obtain ⟨b, -, hb⟩ := exists_fn (R := fun α B => IsUB B ∧ IsHODL (opair B (Rl V)) (app j α))
    (cardSucc (omega : V)) fun α hα => ub_exists_isHODL hU (hj.1.app_mem hα)
  have hωle : (omega : V) ≼ᶜ cardSucc omega := leC_of_subset (hω1.1.1 _ ((hω1.2 _).2 ⟨isOrd_omega,
    .refl _⟩))
  refine (leC_of_subset fun y hy => ?_).trans (bigU_leC_card hωle (.refl (cardSucc omega))
    (F := fun α => sep (Rl V) (IsHODL (opair (app b α) (Rl V)))) (by prove_def)
      fun α hα => (ub_countable_hodl hW (hb α hα).1).trans hωle)
  obtain ⟨E, hE, h1⟩ := ub_exists_isHODL hU hy
  obtain ⟨α, hα, h2⟩ : ∃ α, α ∈ cardSucc (omega : V) ∧ ¬ IsHODL (opair E (Rl V)) (app j α) := by
    by_contra hcon
    push Not at hcon
    refine mem_irrefl (cardSucc (omega : V)) ((hω1.2 _).2 ⟨hω1.1, LeC.trans ?_
      (ub_countable_hodl hW hE)⟩)
    exact leC_of (F := app j) (fun α hα => (mem_sep).2 ⟨hj.1.app_mem hα, hcon α hα⟩)
      fun a b ha hb h => hj.2 a b ha hb h
  refine (mem_bigU).2 ⟨α, hα, (mem_sep).2 ⟨hy, ub_isHODL_mono hW hE.1 (hb α hα).1 ?_ hy h1⟩⟩
  refine (ub_inL_or hW hE (hb α hα).1).resolve_right fun h3 => h2 ?_
  exact ub_isHODL_mono hW (hb α hα).1.1 hE h3 (hj.1.app_mem hα) (hb α hα).2

/-- An injection of the reals into `ω₁` gives a bijection. -/
theorem ub_bij_of_leC (h : Rl V ≼ᶜ cardSucc omega) :
    ∃ f : V, IsBij f (cardSucc omega) (Rl V) := by
  obtain ⟨i, hi⟩ := h
  have hω1 := isOmega1_cardSucc (V := V)
  have hm : ∀ x y, opair x y ∈ sep (prod (Rl V) (Rl V)) (fun p => app i (pfst p) ∈ app i (psnd p)) ↔
      (x ∈ Rl V ∧ y ∈ Rl V) ∧ app i x ∈ app i y := fun x y => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have h1 : IsWellOn (sep (prod (Rl V) (Rl V)) fun p => app i (pfst p) ∈ app i (psnd p)) (Rl V) := by
    refine isWellOn_lex (F := app i) (G := fun _ => ∅) (by prove_def) (by prove_def)
      (fun x hx => ⟨hω1.1.mem (hi.1.app_mem hx), isOrd_empty⟩)
      (fun x y hx hy h _ => hi.2 x y hx hy h) fun x y hx hy => ?_
    rw [hm, and_iff_right ⟨hx, hy⟩]
    exact ⟨fun h => .inl h, fun h => h.resolve_right fun h => notMem_empty _ h.2⟩
  have h2 : ∀ y, y ∈ Rl V → sep (Rl V) (fun x => opair x y ∈
      sep (prod (Rl V) (Rl V)) fun p => app i (pfst p) ∈ app i (psnd p)) ≼ᶜ omega := fun y hy =>
    (leC_of (F := app i) (y := app i y) (fun x hx => ((hm x y).1 ((mem_sep).1 hx).2).2)
      fun a b ha hb h => hi.2 a b ((mem_sep).1 ha).1 ((mem_sep).1 hb).1 h).trans
      ((hω1.2 _).1 (hi.1.app_mem hy)).2
  obtain ⟨f, hf, -⟩ := exists_bij_omega1 h1 h2 not_Rl_leC_omega
  exact ⟨f, hf⟩

end Woodin2019
