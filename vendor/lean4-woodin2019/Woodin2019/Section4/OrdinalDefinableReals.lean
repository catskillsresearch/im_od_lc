module

public import Woodin2019.Section2.UltimateL
public import Woodin2019.Section4.Interpretation
public import SetModel.HODWoodin.DegreeModels
public import SetModel.Suslin.LargestSuslin
public import Woodin2019.Section4.UncodedReal

/-!
# The axiom of choice in `L(Γ^∞, ℝ)` under `V = Ultimate-L` (Section 4)

Let `V = Ultimate-L`, and let `N = L(Γ^∞, ℝ)`.

* `ub_isOD_lGam_real`: every real is ordinal definable from `Γ^∞` in `N`. By Theorem 2.7(1) a real is
  defined from ordinals in a level over the family `P(ℝ) ∩ L(A, ℝ)` for a universally Baire set `A`.
  This family belongs to `N`, and such families are well-ordered by the inclusion.
* `ub_exists_isWellOn_lGam`: so there is a wellordering of `ℝ` in `N`.
* `ub_definableFromReals`: every universally Baire set `A` is ordinal definable from a real in the model
  `L(B, ℝ)` of a universally Baire set `B`. Some real `x` is not ordinal definable in `L(A, ℝ)`, and a
  universally Baire set `E` codes a definition of `x`. By the basis theorem for real formulas
  (`ub_exists_isOD_coded`) there is such a set `F` that is ordinal definable from `x` in `L(E, ℝ)`. It is
  not in `L(A, ℝ)`, so `A` is a continuous preimage of the complement of `F`, by Wadge's lemma.
* `ub_isZFC_lGam`: so there is a wellordering of `Γ^∞` in `N`, and the axiom of choice holds in `N`.

## References

* J. R. Steel, *The derived model theorem*, Logic Colloquium 2006, Lemma 8.2(2) (Lemma 7.2(2) of the author's version),
  for models of AD⁺.
* J. R. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 2(2).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-! ### `L(X)` in two models with the same ordinals -/

section Abs

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

/-- Let the models `W ⊆ U` have the same ordinals, and let the class `L(X')` of `U` be `L(X)` for some
`X ∈ W`. Then this class is isomorphic to the class `L(X)` of `W`. -/
noncomputable def ubInLEquiv (e : EndEmb W U) (he : ∀ α : U, IsOrd α → ∃ β, e β = α) {X : W} {X' : U}
    (hX : ∀ u, InL X' u ↔ InL (e X) u) : classSub (InL X) ≃[L] classSub (InL X') :=
  equivOfMem (Equiv.ofBijective (fun x => ⟨e x, (hX _).2 ((e.inL_iff he).2 x.property)⟩)
    ⟨fun x y h => Subtype.ext (e.eq_iff.1 (congrArg Subtype.val h)), fun y => by
      obtain ⟨z, hz⟩ := e.exists_of_inL he ((hX _).1 y.property)
      exact ⟨⟨z, (e.inL_iff he).1 (hz ▸ (hX _).1 y.property)⟩, Subtype.ext hz.symm⟩⟩)
    fun x y => by
      rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]; exact e.mem_iff

theorem coe_ubInLEquiv (e : EndEmb W U) (he : ∀ α : U, IsOrd α → ∃ β, e β = α) {X : W} {X' : U}
    (hX : ∀ u, InL X' u ↔ InL (e X) u) (x : classSub (InL X)) :
    (ubInLEquiv e he hX x : U) = e x := rfl

/-- Ordinal definability in `L(X)` from `y` gives ordinal definability from `X` and `y`. -/
theorem ub_isOD_of_inL {X : W} {y z : classSub (InL X)} (h : IsOD y z) :
    IsOD (opair X (y : W)) (z : W) := by
  obtain ⟨α, β, n, hα, hβ, hn, h1⟩ := h
  have ho : ∀ {γ : classSub (InL X)}, IsOrd γ → IsOD (opair X (y : W)) (γ : W) := fun h =>
    .ord ((InL.emb X).isOrd_iff.2 h)
  refine IsOD.of_UP (Φ := fun _ c z => relP (InL (c 0)) (fun _ d => IsDefAt (d 2) (d 3) (d 4) (d 0) (d 1))
    ![c 1, z, c 2, c 3, c 4]) (UP.relP (N := fun _ X x => InL X x) (n := 6) (k := 5) (by prove_up)
      (Φ := fun _ d => IsDefAt (d 2) (d 3) (d 4) (d 0) (d 1)) (by prove_up)
      (p := fun _ c => c 0) (.var 0) (w := fun i _ c => ![c 1, c 5, c 2, c 3, c 4] i)
        fun i => by fin_cases i <;> exact .var _)
    (c := ![X, y, α, β, n]) (fun i => ?_) fun z' => ?_
  · fin_cases i
    · exact .of_opair_left (.self X)
    · exact .of_opair_right (.self _)
    · exact ho hα
    · exact ho hβ
    · exact ho (isOrd_of_mem_omega hn)
  · constructor
    · rintro ⟨h2, h3⟩
      exact congrArg Subtype.val (h3.unique h1)
    · rintro rfl
      refine ⟨fun i => ?_, h1⟩
      fin_cases i <;> exact Subtype.property _

end Abs

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Families of universally Baire sets in `L(Γ^∞, ℝ)` -/

/-- A real of `HOD^{L(E, ℝ)}` is defined from ordinals in a level over the family of the sets of reals of
`L(E, ℝ)`. -/
theorem ub_exists_lvDat_ubPw {E x : V} (hE : E ⊆ Rl V) (hx : x ∈ Rl V)
    (h : IsHODL (opair E (Rl V)) x) : ∃ β α ξ m, LvDat (ubPw E) β α ξ m x := by
  have hR : InL.emb (opair E (Rl V)) (Rl _) = Rl V := InL.coe_Rl E
  obtain ⟨x, rfl⟩ := InL.exists_real E hx
  have hER : InL.set E ⊆ Rl (classSub (InL (opair E (Rl V)))) :=
    (InL.emb (opair E (Rl V))).subset_iff.1 (hR.symm ▸ hE)
  obtain ⟨β, α, ξ, m, h2⟩ := exists_lvDat hER (InL.forall_set E) ((isHODL_iff x).1 h).isOD
  have h3 := ((InL.emb (opair E (Rl V))).lvDat_iff hR).2 h2
  rw [ub_emb_ubPw] at h3
  exact ⟨_, _, _, _, h3⟩

variable (V) in
/-- The set `Γ^∞` as an element of `L(Γ^∞, ℝ)`. -/
noncomputable def ubG : classSub (LGam V) := ⟨uBs V, inL_right _ _⟩

variable (V) in
/-- The inclusion of `L(Γ^∞, ℝ)` in `V`. -/
noncomputable def ubGEmb : EndEmb (classSub (LGam V)) V := InL.emb (opair (Rl V) (uBs V))

theorem ubGEmb_apply (x : classSub (LGam V)) : ubGEmb V x = x := rfl

theorem ubGEmb_Rl : ubGEmb V (Rl _) = Rl V := Seal.coe_Rl_uBs

theorem ubGEmb_G : ubGEmb V (ubG V) = uBs V := rfl

theorem ubGEmb_ord (α : V) (hα : IsOrd α) : ∃ β, ubGEmb V β = α := InL.exists_ord _ hα

theorem lGam_ubPw {E : V} (hE : IsUB E) : LGam V (ubPw E) :=
  (InL.opair_mem ((inL_right _ _).mem (mem_uBs.2 hE)) (inL_left _ _)).trans (inL_ubPw E)

/-- **A closed family of universally Baire sets is ordinal definable from `Γ^∞`** in `L(Γ^∞, ℝ)`, because
these families are well-ordered by the inclusion. -/
theorem ub_isOD_clFam_lGam (hW : ManyWoodin V) {P : classSub (LGam V)} (hP : IsClFam P)
    (hPG : P ⊆ ubG V) : IsOD (ubG V) P := by
  have hF : ∀ S : classSub (LGam V), (∀ P, P ∈ S → IsClFam P ∧ P ⊆ ubG V) → (∃ P, P ∈ S) →
      ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P' := fun S hS ⟨P, hP⟩ => by
    obtain ⟨Q, hQ, h1⟩ := ub_exists_least_clFam hW (S := ubGEmb V S) (fun Q hQ => by
      obtain ⟨Q, hQ', rfl⟩ := (ubGEmb V).mem_map.1 hQ
      refine ⟨((ubGEmb V).isClFam_iff ubGEmb_Rl).2 (hS Q hQ').1, fun B hB => mem_uBs.1 ?_⟩
      exact (ubGEmb V).subset_iff.2 (hS Q hQ').2 B hB) ⟨_, (ubGEmb V).mem_iff.2 hP⟩
    obtain ⟨Q, hQ', rfl⟩ := (ubGEmb V).mem_map.1 hQ
    exact ⟨Q, hQ', fun P' hP' => (ubGEmb V).subset_iff.1 (h1 _ ((ubGEmb V).mem_iff.2 hP'))⟩
  generalize ubG V = G at hPG hF ⊢
  by_contra hcon
  have hm : ∀ P, P ∈ sep (power (power (Rl (classSub (LGam V)))))
      (fun P => (IsClFam P ∧ P ⊆ G) ∧ ¬ IsOD G P) ↔ (IsClFam P ∧ P ⊆ G) ∧ ¬ IsOD G P := fun P => by
    rw [mem_sep, and_iff_right_iff_imp]
    exact fun h => mem_power.2 fun B hB => mem_power.2 (h.1.1.sub B hB)
  obtain ⟨P₀, h0, h1⟩ := hF _ (fun P hP => ((hm P).1 hP).1) ⟨P, (hm P).2 ⟨⟨hP, hPG⟩, hcon⟩⟩
  refine ((hm P₀).1 h0).2 (IsOD.of_UP (Φ := fun _ c y => ((IsClFam y ∧ y ⊆ c 0) ∧ ¬ IsOD (c 0) y) ∧
    ∀ y', (IsClFam y' ∧ y' ⊆ c 0) ∧ ¬ IsOD (c 0) y' → y ⊆ y') (by prove_up) (c := ![G])
      (fun i => by fin_cases i; exact .self G) fun y => ?_)
  constructor
  · rintro ⟨h2, h3⟩
    exact SetModel.Subset.antisymm (h3 P₀ ((hm P₀).1 h0)) (h1 y ((hm y).2 h2))
  · rintro rfl
    exact ⟨(hm _).1 h0, fun y' hy' => h1 y' ((hm y').2 hy')⟩

/-- The family of the sets of reals of `L(E, ℝ)` is ordinal definable from `Γ^∞` in `L(Γ^∞, ℝ)`. -/
theorem ub_isOD_ubPw (hW : ManyWoodin V) {E : V} (hE : IsUB E) :
    ∃ P, ubGEmb V P = ubPw E ∧ IsOD (ubG V) P := by
  obtain ⟨P, hP⟩ : ∃ P, ubGEmb V P = ubPw E := ⟨⟨ubPw E, lGam_ubPw hE⟩, rfl⟩
  refine ⟨P, hP, ub_isOD_clFam_lGam hW (((ubGEmb V).isClFam_iff ubGEmb_Rl).1 ?_)
    ((ubGEmb V).subset_iff.1 fun B hB => ?_)⟩
  · rw [hP]; exact isClFam_ubPw E
  · rw [hP] at hB
    obtain ⟨h1, h2⟩ := mem_ubPw.1 hB
    exact mem_uBs.2 (theorem2_4_1 hW hE h1 h2)

/-- **Every real is ordinal definable from `Γ^∞` in `L(Γ^∞, ℝ)`** if `V = Ultimate-L`. -/
theorem ub_isOD_lGam_real (hU : IsUltimateL V) {x : classSub (LGam V)} (hx : x ∈ Rl (classSub (LGam V))) :
    IsOD (ubG V) x := by
  have hx' : ubGEmb V x ∈ Rl V := (ubGEmb V).mem_Rl_iff.2 hx
  obtain ⟨E, hE, h1⟩ := theorem2_7_1 hU hx'
  obtain ⟨β, α, ξ, m, h⟩ := ub_exists_lvDat_ubPw hE.1 hx' h1
  have hβ := h.2.1
  obtain ⟨β, rfl⟩ := ubGEmb_ord _ hβ
  obtain ⟨α, rfl⟩ := ubGEmb_ord _ (hβ.mem h.2.2.1)
  obtain ⟨ξ, rfl⟩ := ubGEmb_ord _ (hβ.mem h.2.2.2.1)
  obtain ⟨m, rfl⟩ := ubGEmb_ord _ (isOrd_of_mem_omega h.2.2.2.2.1)
  obtain ⟨P, h2, hP⟩ := ub_isOD_ubPw hU.manyWoodin hE
  rw [← h2, (ubGEmb V).lvDat_iff ubGEmb_Rl] at h
  have hβ' := h.2.1
  refine IsOD.trans (Q := opair P (opair β (opair α (opair ξ m)))) ?_ ?_
  · exact hP.opair ((IsOD.ord hβ').opair ((IsOD.ord (hβ'.mem h.2.2.1)).opair
      ((IsOD.ord (hβ'.mem h.2.2.2.1)).opair (.ord (isOrd_of_mem_omega h.2.2.2.2.1)))))
  · refine IsOD.of_UP (Φ := fun _ c y => LvDat (pfst (c 0)) (pfst (psnd (c 0)))
      (pfst (psnd (psnd (c 0)))) (pfst (psnd (psnd (psnd (c 0)))))
        (psnd (psnd (psnd (psnd (c 0))))) y) (by prove_up)
        (c := ![opair P (opair β (opair α (opair ξ m)))]) (fun i => by fin_cases i; exact .self _)
        fun y => ?_
    simp only [Matrix.cons_val_zero, pfst_opair, psnd_opair]
    exact ⟨fun h1 => h1.unique h, fun h1 => h1 ▸ h⟩

/-- In `L(Γ^∞, ℝ)` the set of the reals injects into an ordinal, if `V = Ultimate-L`. -/
theorem ub_rl_leC_ord (hU : IsUltimateL V) :
    ∃ α : classSub (LGam V), IsOrd α ∧ Rl (classSub (LGam V)) ≼ᶜ α :=
  exists_leC_ord_of_isOD fun _ hx => ub_isOD_lGam_real hU hx

/-- **There is a wellordering of `ℝ` in `L(Γ^∞, ℝ)`** if `V = Ultimate-L`. -/
theorem ub_exists_isWellOn_lGam (hU : IsUltimateL V) :
    ∃ R : classSub (LGam V), IsWellOn R (Rl (classSub (LGam V))) :=
  let ⟨_, hα, h⟩ := ub_rl_leC_ord hU
  exists_isWellOn hα h

/-! ### The axiom of choice in `L(Γ^∞, ℝ)` -/

variable (V) in
/-- Every universally Baire set is ordinal definable from a real in the model `L(B, ℝ)` of a universally
Baire set `B`. -/
def UbDefinableFromReals : Prop := ∀ A : V, IsUB A → ∃ B : V, IsUB B ∧
  ∃ (y : V) (h : InL (opair B (Rl V)) y) (h' : InL (opair B (Rl V)) A), y ∈ Rl V ∧
    IsOD (⟨y, h⟩ : classSub (InL (opair B (Rl V)))) ⟨A, h'⟩

/-- Real formulas are absolute between two models with the same reals. -/
theorem ub_real_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    (hR : e (Rl W) = Rl U) {E : W} : ∀ {n : ℕ} (φ : RF n) (c : Fin n → W),
      φ.Real (e E) (fun i => e (c i)) ↔ φ.Real E c
  | _, .falsum, _ => Iff.rfl
  | _, .mem _, _ => e.mem_iff
  | _, .jn _ _ _, _ => by simp only [RF.Real, ← e.map_evn, ← e.map_odd, e.eq_iff]
  | _, .sec _ _ _, _ => by simp only [RF.Real, sc, ← e.map_empty, ← e.map_app, ← e.map_row, e.eq_iff]
  | _, .val _ _ _, _ => by simp only [RF.Real, ← e.map_empty, ← e.map_app, e.eq_iff]
  | _, .suc _ _, _ => by simp only [RF.Real, ← e.map_empty, ← e.map_app, ← e.map_succ, e.eq_iff]
  | _, .imp φ ψ, c => imp_congr (ub_real_iff e hR φ c) (ub_real_iff e hR ψ c)
  | n, .all φ, c => by
    have hs : ∀ y : W, (Fin.snoc (fun j => e (c j)) (e y) : Fin (n + 1) → U) =
        fun j => e ((Fin.snoc c y : Fin (n + 1) → W) j) := fun y => funext fun j =>
      Fin.lastCases (by simp) (fun j => by simp) j
    constructor
    · intro h y hy
      have h1 := h (e y) (hR ▸ e.mem_iff.2 hy)
      rw [hs] at h1
      exact (ub_real_iff e hR φ _).1 h1
    · intro h y hy
      rw [← hR] at hy
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      rw [hs]
      exact (ub_real_iff e hR φ _).2 (h y hy')

/-- Some real is not ordinal definable in `L(A, ℝ)`, for a universally Baire set `A`. -/
theorem ub_exists_not_isHODL (hW : ManyWoodin V) {A : V} (hA : IsUB A) :
    ∃ x, x ∈ Rl V ∧ ¬ IsHODL (opair A (Rl V)) x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨α, hα, h⟩ := exists_leC_ord_of_isOD (P := ∅)
    (S := Rl (classSub (InL (opair A (Rl V))))) fun x hx =>
      ((isHODL_iff x).1 (hcon _ ((InL.emb (opair A (Rl V))).mem_Rl_iff.2 hx))).isOD
  exact not_Rl_leC_omega ((ub_ad hW hA).countable_of_leC_ord (.refl _) hα h)

/-- **The basis theorem for the coding formula.** If a real `x` is coded by a set of reals of `L(E, ℝ)`, for
a universally Baire set `E`, then it is coded by a set of reals that is ordinal definable from `x` in
`L(E, ℝ)`. -/
theorem ub_exists_isOD_coded [Countable V] (hW : ManyWoodin V) {E : V} (hE : IsUB E)
    {x : classSub (InL (opair E (Rl V)))}
    (hx : x ∈ Rl (classSub (InL (opair E (Rl V)))))
    (h : ∃ F, F ⊆ Rl (classSub (InL (opair E (Rl V)))) ∧ codedFormula.{u}.Real F ![x]) :
    ∃ F, F ⊆ Rl (classSub (InL (opair E (Rl V)))) ∧ IsOD x F ∧ codedFormula.{u}.Real F ![x] := by
  have had := ub_ad hW hE
  have hdc := InL.dc hE.1
  obtain ⟨h𝒟, hR⟩ := ub_reflectsGood hW hE
  obtain ⟨E₀, hE₀, h1⟩ := hR _ x hx h
  obtain ⟨κ, T, hκ, hT, h2⟩ := hR.exists_normed_tree h𝒟 (hdc _) hx hE₀.1 h1
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := classSub (InL (opair E (Rl V))))
  have hκθ := hθ.mem_of_isImR hκ.isOrd hκ.isImR
  have hI := had.isImR_ult_FinSeq h𝒟 hκ
  obtain ⟨ν, hν, h3⟩ := had.exists_sys_of_tree hdc hθ hκθ hκ.1 hI hT
  have h4 : proj T κ = repl (SS ν) fd := SetModel.ext fun y => by
    rw [h3, mem_repl]; exact exists_congr fun z => and_congr_right fun _ => eq_comm
  obtain ⟨ν', -, hνo, h5⟩ := had.exists_isOD_sys_real (P := x) hdc hθ hκθ hκ.1 hI _ hx (.self x)
    hν (h4 ▸ h2)
  refine ⟨_, fun y hy => ?_, .op₁ (F := fun _ ν => repl (SS ν) fd) (by prove_up) hνo, h5⟩
  obtain ⟨z, -, rfl⟩ := (mem_repl).1 hy
  exact fd_mem z

/-- **Every universally Baire set is ordinal definable from a real** in the model `L(B, ℝ)` of a
universally Baire set `B`, if `V = Ultimate-L` and `V` is countable. -/
theorem ub_exists_isOD_real_ctbl [Countable V] (hU : IsUltimateL V) {A : V} (hA : IsUB A) :
    ∃ B : V, IsUB B ∧ ∃ (y : V) (h : InL (opair B (Rl V)) y) (h' : InL (opair B (Rl V)) A), y ∈ Rl V ∧
      IsOD (⟨y, h⟩ : classSub (InL (opair B (Rl V)))) ⟨A, h'⟩ := by
  have hW := hU.manyWoodin
  obtain ⟨x, hx, h1⟩ := ub_exists_not_isHODL hW hA
  obtain ⟨E, hE, h2⟩ := ub_exists_coded hU hx
  let e := InL.emb (opair E (Rl V))
  have hR : e (Rl _) = Rl V := InL.coe_Rl E
  obtain ⟨x, rfl⟩ := InL.exists_real E hx
  have hx' := e.mem_Rl_iff.1 hx
  have hER : InL.set E ⊆ Rl (classSub (InL (opair E (Rl V)))) := e.subset_iff.1 (hR.symm ▸ hE.1)
  have hc : (fun i => e ((![x] : Fin 1 → _) i)) = ![e x] := funext fun i => by fin_cases i; rfl
  obtain ⟨F, hF, h3, h4⟩ := ub_exists_isOD_coded hW hE hx' ⟨InL.set E, hER, by
    rw [← ub_real_iff e hR, hc]; exact h2⟩
  rw [← ub_real_iff e hR, hc] at h4
  have hF' : e F ⊆ Rl V := fun z hz =>
    (iff_of_eq (congrArg (z ∈ ·) hR)).1 (e.subset_iff.2 hF z hz)
  have hFU : IsUB (e F) := theorem2_4_1 hW hE hF' F.2
  rcases hFU.wadge hW hA with ⟨f, hf, h5⟩ | ⟨f, hf, h5⟩
  · -- the set `F` is in `L(A, ℝ)`, so `x` is ordinal definable there
    refine (h1 ?_).elim
    let i := InL.emb (opair A (Rl V))
    have hRi : i (Rl _) = Rl V := InL.coe_Rl A
    obtain ⟨g, -, hg⟩ := i.exists_isCts hRi hf
    have h6 : InL (opair A (Rl V)) (e F) := by
      have : i (SetModel.pre (Rl _) g (InL.set A)) = e F := by
        rw [h5, i.map_pre, hRi, hg]; rfl
      exact this ▸ Subtype.property _
    obtain ⟨p, hp, β, α, ξ, m, h7⟩ := exists_dat_of_codedFormula hx h4
    refine ub_isHODL_of_lvDat hW hA hx h7 ?_
    obtain ⟨p, rfl⟩ := InL.exists_real A hp
    have h8 := i.map_codedFam hRi (E := ⟨e F, h6⟩) (i.mem_Rl_iff.1 hp)
    exact h8 ▸ Subtype.property _
  · -- the set `A` is a continuous preimage of the complement of `F`
    obtain ⟨c, hc, h6⟩ := exists_code_cts hf
    obtain ⟨c, rfl⟩ := InL.exists_real E hc
    have hc' := e.mem_Rl_iff.1 hc
    let A' : classSub (InL (opair E (Rl V))) := sep (Rl _) fun z => cf c z ∉ F
    have h7 : e A' = A := SetModel.ext fun z => by
      rw [e.map_sep (P' := fun z => cf (e c) z ∉ e F) fun z _ => by rw [← e.map_cf, e.mem_iff], mem_sep,
        hR, h5, mem_pre, mem_sdiff]
      refine and_congr_right fun hz => ?_
      rw [h6 z hz, and_iff_right (hf.1.app_mem hz)]
    have h8 : IsOD (jn x c) A' := by
      have h9 : IsOD (jn x c) x := by
        have := IsOD.op₁ (F := fun _ y => evn y) (by prove_up) (.self (jn x c))
        rwa [evn_jn hx' hc'] at this
      have h10 : IsOD (jn x c) c := by
        have := IsOD.op₁ (F := fun _ y => odd y) (by prove_up) (.self (jn x c))
        rwa [odd_jn hx' hc'] at this
      exact IsOD.op₂ (F := fun A c F => SetModel.sep (Rl A) fun z => cf c z ∉ F) (by prove_up) h10
        (h9.trans h3)
    have h9 := jn_mem hx' hc'
    refine ⟨E, hE, e (jn x c), Subtype.property _, h7 ▸ Subtype.property _, e.mem_Rl_iff.2 h9, ?_⟩
    have h10 : A' = ⟨A, h7 ▸ Subtype.property _⟩ := Subtype.ext h7
    exact h10 ▸ h8

/-- **Every universally Baire set is ordinal definable from a real** in the model `L(B, ℝ)` of a
universally Baire set `B`, if `V = Ultimate-L`. -/
theorem ub_definableFromReals (hU : IsUltimateL V) : UbDefinableFromReals V := by
  obtain ⟨S, _, _, _, e, -, -⟩ := ub_exists_countable (default : Fin 0 → V)
  let Φ : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop := fun _ d => IsOD (d 0) (d 1)
  have hΦ : UP Φ := by change UP fun A (d : Fin 2 → A) => IsOD (d 0) (d 1); prove_up
  have key : ∀ (W : Type u) [L.Structure W] [IsZFC W], UbDefinableFromReals W ↔
      ∀ A : W, IsUB A → ∃ B : W, IsUB B ∧ ∃ y, y ∈ Rl W ∧ relP (InL (opair B (Rl W))) Φ ![y, A] :=
    fun W _ _ => by
    refine forall₂_congr fun A _ => exists_congr fun B => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, h, h', hy, h1⟩
      exact ⟨y, hy, fun i => by fin_cases i <;> assumption, h1⟩
    · rintro ⟨y, hy, h, h1⟩
      exact ⟨y, h 0, h 1, hy, h1⟩
  have hUP : UP.{u} fun A (_ : Fin 0 → A) => ∀ a : A, IsUB a → ∃ B : A, IsUB B ∧ ∃ y, y ∈ Rl A ∧
      relP (InL (opair B (Rl A))) Φ ![y, a] := by
    refine .all (P := fun A _ a => IsUB a → ∃ B : A, IsUB B ∧ ∃ y, y ∈ Rl A ∧
      relP (InL (opair B (Rl A))) Φ ![y, a]) (.imp (by prove_up) (.ex (P := fun A c B => IsUB B ∧
        ∃ y, y ∈ Rl A ∧ relP (InL (opair B (Rl A))) Φ ![y, c 0]) (.and (by prove_up) (.ex (P := fun A c y =>
          y ∈ Rl A ∧ relP (InL (opair (c 1) (Rl A))) Φ ![y, c 0]) (.and (by prove_up) (UP.relP_InL hΦ
            (by prove_up) fun i => by fin_cases i <;> exact .var _))))))
  exact (key V).2 ((hUP.map_iff e (default : Fin 0 → S)).2 ((key S).1 fun A hA =>
    ub_exists_isOD_real_ctbl (ub_isUltimateL_of_emb e hU) hA))

/-- **Every universally Baire set is ordinal definable from `Γ^∞`** in `L(Γ^∞, ℝ)`, if
`V = Ultimate-L`. -/
theorem ub_isOD_lGam_of_mem (hU : IsUltimateL V) {A : classSub (LGam V)} (hA : A ∈ ubG V) :
    IsOD (ubG V) A := by
  obtain ⟨B, hB, y, h1, h2, hy, h3⟩ := ub_definableFromReals hU _ (mem_uBs.1 ((ubGEmb V).mem_iff.2 hA))
  obtain ⟨y, rfl⟩ : ∃ y', ubGEmb V y' = y := ⟨⟨y, (inL_left _ _).mem hy⟩, rfl⟩
  have hy' := ub_isOD_lGam_real hU ((ubGEmb V).mem_Rl_iff.1 hy)
  obtain ⟨P, hP, hP'⟩ := ub_isOD_ubPw hU.manyWoodin hB
  have hX : ∀ u, InL (opair B (Rl V)) u ↔ InL (ubGEmb V P) u := fun u => by
    rw [hP]
    have h4 : ∀ {C : V}, C ⊆ Rl V → InL (opair B (Rl V)) C → InL (ubPw B) C := fun h5 h6 =>
      (inL_self _).mem (mem_ubPw.2 ⟨h5, h6⟩)
    exact ⟨(InL.opair_mem (h4 hB.1 (inL_left _ _)) (h4 (SetModel.Subset.refl _) (inL_right _ _))).trans,
      (inL_ubPw B).trans⟩
  let q := ubInLEquiv (ubGEmb V) ubGEmb_ord hX
  obtain ⟨y', hy1⟩ := q.surjective ⟨_, h1⟩
  obtain ⟨A', hA1⟩ := q.surjective ⟨_, h2⟩
  have hq : ∀ {x : classSub (InL P)} {z : classSub (LGam V)} {h : InL (opair B (Rl V)) (ubGEmb V z)},
      q x = ⟨ubGEmb V z, h⟩ → (x : classSub (LGam V)) = z := fun h => by
    have h4 := congrArg Subtype.val h
    rw [coe_ubInLEquiv] at h4
    exact (ubGEmb V).eq_iff.1 h4
  have hy2 := hq hy1
  have hA2 := hq hA1
  have hUP : UP.{u} fun A (c : Fin 2 → A) => IsOD (c 0) (c 1) := by prove_up
  have h5 : IsOD y' A' := (hUP.map_iff q.toElementaryEmbedding ![y', A']).1 (by
    change IsOD (q y') (q A')
    rw [hy1, hA1]; exact h3)
  have h6 := ub_isOD_of_inL h5
  rw [hy2, hA2] at h6
  exact (hP'.opair hy').trans h6

/-- **The axiom of choice holds in `L(Γ^∞, ℝ)`** if `V = Ultimate-L`. -/
theorem ub_isZFC_lGam (hU : IsUltimateL V) : IsZFC (classSub (LGam V)) := by
  have hG : HD (ubG V) (ubG V) := .of_subset (.self _) fun A hA => by
    refine .of_subset (ub_isOD_lGam_of_mem hU hA) fun x hx => ?_
    have hx' : x ∈ Rl (classSub (LGam V)) := (ubGEmb V).mem_Rl_iff.1
      ((mem_uBs.1 ((ubGEmb V).mem_iff.2 hA)).1 _ ((ubGEmb V).mem_iff.2 hx))
    exact (isOD_iff_HD hx').1 (ub_isOD_lGam_real hU hx')
  have hR : HD (ubG V) (Rl (classSub (LGam V))) := .of_subset
    (IsOD.of_UT (f := fun A (_ : Fin 0 → A) => Rl A) (by prove_up) (c := ![]) fun i => i.elim0)
    fun x hx => (isOD_iff_HD hx).1 (ub_isOD_lGam_real hU hx)
  refine isZFC_of_forall_HD (P := ubG V) (HD.of_forall_inL (InL.forall_base _) ?_)
  have h1 : InL.base (opair (Rl V) (uBs V)) = opair (Rl (classSub (LGam V))) (ubG V) :=
    (ubGEmb V).eq_iff.1 (by rw [(ubGEmb V).map_opair, ubGEmb_Rl, ubGEmb_G]; rfl)
  exact h1 ▸ hR.opair hG

end Woodin2019
