module

public import Woodin2019.Section4.NotSealed
public import Woodin2019.Section4.UncodedReal
public import Woodin2019.Section2.CountableTransfer
public import Woodin2019.Section2.LargerModel

/-!
# The reals under `V = Ultimate-L`

Let `V = Ultimate-L` hold in a model of ZFC.

* `ub_reflectsGood`: for a universally Baire set `A`, the class of the sets of reals that are Suslin
  and co-Suslin in `L(A, ℝ)` is closed under real formulas and uniformization, and reflects the real
  formulas that hold for some set of reals of `L(A, ℝ)`.
* `ub_not_hasUncoded`, `ub_exists_coded`: every real `x` satisfies the coding formula of
  `SetModel.Determinacy.CodedModels` for some universally Baire set. If some real did not, then a
  `Σ₂`-sentence would say so, and it would hold in `HOD^{L(A, ℝ)}` for some universally Baire set `A`,
  which is false because the reals of `HOD^{L(A, ℝ)}` are coded there.
* `ub_exists_lvDat`: so `x` is defined, from ordinals, in a level of the constructible hierarchy over a
  closed family of universally Baire sets.
* `ub_isHODL_of_lvDat`: such a real belongs to `HOD^{L(E, ℝ)}`, because the closed families of
  `L(E, ℝ)` are well-ordered by the inclusion.

## References

* G. Goldberg, D. Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD* (arXiv:2505.01393),
  Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {A E x : V}

/-- AD holds in `L(A, ℝ)` for a universally Baire set `A`. -/
theorem ub_ad (hW : ManyWoodin V) (hA : IsUB A) : AD (classSub (InL (opair A (Rl V)))) := by
  obtain ⟨B, -, h, he⟩ := ub_exists_larger hW hA
  refine EndEmb.ad (clsEmb h fun _ _ hx hy => hx.mem hy) (fun x hx => ?_) he.ad
  rw [← he.rl] at hx
  obtain ⟨y, -, h1⟩ := EndEmb.mem_map _ |>.1 hx
  exact ⟨y, h1.symm⟩

/-- **The reflection theorem** for `L(A, ℝ)`: the Suslin and co-Suslin sets of `L(A, ℝ)` are a good
class that reflects the real formulas. -/
theorem ub_reflectsGood [Countable V] (hW : ManyWoodin V) (hA : IsUB A) :
    IsGood (SCS (V := classSub (InL (opair A (Rl V))))) ∧
      ReflectsGood (SCS (V := classSub (InL (opair A (Rl V))))) := by
  have had := ub_ad hW hA
  obtain ⟨B, -, h, h1⟩ := ub_exists_larger hW hA
  obtain ⟨S⟩ := AD.nonempty_suslinTop had (InL.dc hA.1) h1
    (had.exists_not_isSuslin (A := InL.set A) fun E _ => InL.isODR hA.1 E)
  exact ⟨isGood_SCS had (InL.dc hA.1 _) S.unif,
    reflectsGood_SCS (fun α hα => (hW α hα).imp fun _ h => ⟨h.2.1, h.1⟩) hA.1 had
      (S.exists_isGT had)⟩

/-- Under `V = Ultimate-L`, the sentence of `HasUncoded` is false: it is a `Σ₂`-sentence, and it is
false in `HOD^{L(A, ℝ)}` for each universally Baire set `A`. -/
theorem ub_not_hasUncoded [Countable V] (hU : IsUltimateL V) : ¬ HasUncoded V := fun hV => by
  have hW := hU.manyWoodin
  obtain ⟨σ, hσ, h1⟩ := exists_reflected.{u}
  obtain ⟨A, hA, h2⟩ := hU.reflects σ hσ ((h1 ⟨V⟩).2 hV)
  -- the model `HOD` of `L(A, ℝ)`
  have h3 : HM (∅ : classSub (InL (opair A (Rl V)))) ⊨ σ :=
    (StrongHomClass.realize_sentence (hodlEquiv (opair A (Rl V))) σ).2 h2
  obtain ⟨γ, hγ, hω, h4, x, hx, h5⟩ := (h1 ⟨HM (∅ : classSub (InL (opair A (Rl V))))⟩).1 h3
  -- a set of reals of `L(A, ℝ)` that codes `x`, in the good class
  have hAR : InL.set A ⊆ Rl (classSub (InL (opair A (Rl V)))) :=
    (InL.emb (opair A (Rl V))).subset_iff.1 (by
      rw [InL.emb_apply, InL.emb_apply, InL.coe_Rl]; exact hA.1)
  have hx' := (HM.emb (∅ : classSub (InL (opair A (Rl V))))).mem_Rl_iff.2 hx
  obtain ⟨h𝒟, h6⟩ := ub_reflectsGood hW hA
  have h8 := h6 codedFormula.{u} x hx' (exists_real_coded hAR (InL.forall_set A) hx' x.2.isOD)
  -- the ordinal `Θ`
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := classSub (InL (opair A (Rl V))))
  obtain ⟨θ, rfl⟩ := HM.exists_ord ∅ hθ.1
  have h9 : γ ⊆ θ := fun α hα => by
    obtain ⟨κ, hκ, hακ, D, hD⟩ := h4 α hα
    exact SetModel.coe_mem_coe.1 (InL.isModMeas_subset_theta hW hA.1
      (fun B hB h => theorem2_4_1 hW hA hB h) hθ (hγ.1.mem hκ) hD _ (SetModel.coe_mem_coe.2 hακ))
  obtain ⟨E, hE, h10, h11⟩ := (basisUB (ub_ad hW hA) (InL.dc hA.1) h𝒟 h6
    fun _ hE => hE.1).exists_real_hod h𝒟 codedFormula.{u} hx h8 hγ hω hθ h9
  exact h5 E hE h10 h11

/-- **Every real is coded by a universally Baire set** if `V = Ultimate-L`. -/
theorem ub_exists_coded [Countable V] (hU : IsUltimateL V) (hx : x ∈ Rl V) :
    ∃ E, IsUB E ∧ codedFormula.{u}.Real E ![x] := by
  by_contra hcon
  push Not at hcon
  refine ub_not_hasUncoded hU ?_
  obtain ⟨b, hb⟩ := exists_collection (F := fun E β => IsOrd β ∧ (UBBelow β E → IsUB E))
    (power (Rl V)) fun E hE => exists_ubBelow (mem_power.1 hE)
  have hβ₀ : IsOrd (sUnion (sep b IsOrd)) := isOrd_sUnion fun α hα => ((mem_sep).1 hα).2
  obtain ⟨γ, h2, hγ⟩ := hU.manyWoodin _ (hβ₀.union isOrd_omega)
  have hl : IsLim γ := hγ.1.1.1
  have h3 : sUnion (sep b IsOrd) ⊆ γ := fun z hz => hl.1.1 _ h2 z (mem_union.2 (.inl hz))
  have hω : (omega : V) ∈ γ := (isOrd_omega.mem_or_subset hl.1).resolve_right fun h =>
    mem_irrefl _ (mem_union.2 (.inr (h _ h2)))
  refine ⟨γ, hl, hω, fun α hα => hγ.exists_isModMeas hα, x, hx, fun E hE h4 => hcon E ?_⟩
  obtain ⟨β, hβ, h6, h7⟩ := hb E (mem_power.2 hE)
  have h8 : Vs β ⊆ Vs γ :=
    Vs_mono h6 hl.1 fun z hz => h3 z (mem_sUnion.2 ⟨β, (mem_sep).2 ⟨hβ, h6⟩, hz⟩)
  exact h7 fun X τ f hX hτ hf => h4 X τ f (h8 _ hX) (h8 _ hτ) (h8 _ hf)

/-- **Every real is defined over a family of universally Baire sets** if `V = Ultimate-L`: it is
definable from ordinals in a level of the constructible hierarchy over a closed family that is coded
by a universally Baire set and a real. -/
theorem ub_exists_lvDat (hU : IsUltimateL V) (hx : x ∈ Rl V) :
    ∃ E, IsUB E ∧ ∃ p, p ∈ Rl V ∧ ∃ β α ξ m, LvDat (codedFam E p) β α ξ m x := by
  obtain ⟨S, _, _, _, e, d, hd⟩ := ub_exists_countable ![x]
  have h1 : UP.{u} fun A (c : Fin 1 → A) => c 0 ∈ Rl A := by prove_up
  have h2 : UP.{u} fun A (c : Fin 1 → A) => ∃ E, IsUB E ∧ ∃ p, p ∈ Rl A ∧
      ∃ β α ξ m, LvDat (codedFam E p) β α ξ m (c 0) := by
    unfold SetModel.codedFam SetModel.crl; prove_up
  have hd' : (fun i => e (d i)) = ![x] := funext hd
  have h3 := (h1.map_iff e d).1 (by rw [hd']; exact hx)
  obtain ⟨E, hE, h4⟩ := ub_exists_coded (ub_isUltimateL_of_emb e hU) h3
  obtain ⟨p, hp, h5⟩ := exists_dat_of_codedFormula h3 h4
  have h6 := (h2.map_iff e d).2 ⟨E, hE, p, hp, h5⟩
  rwa [hd'] at h6

/-! ### The closed families of universally Baire sets -/

/-- **A nonempty set of closed families of universally Baire sets has a least element.** -/
theorem ub_exists_least_clFam (hW : ManyWoodin V) {S : V}
    (hS : ∀ P, P ∈ S → IsClFam P ∧ ∀ B, B ∈ P → IsUB B) (h0 : ∃ P, P ∈ S) :
    ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P' := by
  refine ub_transfer (P := fun A c => ManyWoodin A →
    (∀ P, P ∈ c 0 → IsClFam P ∧ ∀ B, B ∈ P → IsUB B) → (∃ P, P ∈ c 0) →
      ∃ P, P ∈ c 0 ∧ ∀ P', P' ∈ c 0 → P ⊆ P') ?_ ?_ ![S] hW hS h0
  · exact UP.manyWoodin.imp (by prove_up)
  · intro W _ _ _ c hW hS h0
    exact exists_least_isClFam hW hS h0

/-- The closed families of universally Baire sets are comparable. -/
theorem ub_clFam_comparable (hW : ManyWoodin V) {P P' : V}
    (hP : IsClFam P ∧ ∀ B, B ∈ P → IsUB B) (hP' : IsClFam P' ∧ ∀ B, B ∈ P' → IsUB B) :
    P ⊆ P' ∨ P' ⊆ P := by
  obtain ⟨Q, hQ, h1⟩ := ub_exists_least_clFam hW (S := upair P P')
    (fun Q hQ => (mem_upair.1 hQ).elim (fun h => h ▸ hP) fun h => h ▸ hP')
    ⟨P, mem_upair.2 (.inl rfl)⟩
  rcases mem_upair.1 hQ with rfl | rfl
  · exact .inl (h1 _ (mem_upair.2 (.inr rfl)))
  · exact .inr (h1 _ (mem_upair.2 (.inl rfl)))

/-- The closed families of `L(E, ℝ)` are ordinal definable there, for a universally Baire set `E`. -/
theorem ub_isOD_clFam (hW : ManyWoodin V) (hE : IsUB E)
    {P : classSub (InL (opair E (Rl V)))} (hP : IsClFam P) : IsOD ∅ P := by
  have hR : InL.emb (opair E (Rl V)) (Rl _) = Rl V := InL.coe_Rl E
  refine hP.isOD fun S hS h0 => ?_
  have hS' : ∀ Q, Q ∈ (S : V) → IsClFam Q ∧ ∀ B, B ∈ Q → IsUB B := fun Q hQ => by
    obtain ⟨Q, hQ', rfl⟩ := (InL.emb (opair E (Rl V))).mem_map.1 hQ
    have h2 := ((InL.emb (opair E (Rl V))).isClFam_iff hR).2 (hS Q hQ')
    exact ⟨h2, fun B hB => theorem2_4_1 hW hE (h2.sub B hB) (Q.property.mem hB)⟩
  obtain ⟨P, hP⟩ := h0
  obtain ⟨Q, hQ, h1⟩ := ub_exists_least_clFam hW hS' ⟨P, SetModel.coe_mem_coe.2 hP⟩
  obtain ⟨Q, hQ', rfl⟩ := (InL.emb (opair E (Rl V))).mem_map.1 hQ
  exact ⟨Q, hQ', fun P' hP' =>
    (InL.emb (opair E (Rl V))).subset_iff.1 (h1 _ (SetModel.coe_mem_coe.2 hP'))⟩

/-- A real that is defined from ordinals in a level of the hierarchy over a closed family of
`L(E, ℝ)` belongs to `HOD^{L(E, ℝ)}`. -/
theorem ub_isHODL_of_lvDat (hW : ManyWoodin V) (hE : IsUB E) (hx : x ∈ Rl V) {P β α ξ m : V}
    (h : LvDat P β α ξ m x) (hP : InL (opair E (Rl V)) P) : IsHODL (opair E (Rl V)) x := by
  have hR : InL.emb (opair E (Rl V)) (Rl _) = Rl V := InL.coe_Rl E
  have hβ := h.2.1
  obtain ⟨β, rfl⟩ := InL.exists_ord (opair E (Rl V)) hβ
  obtain ⟨α, rfl⟩ := InL.exists_ord (opair E (Rl V)) (hβ.mem h.2.2.1)
  obtain ⟨ξ, rfl⟩ := InL.exists_ord (opair E (Rl V)) (hβ.mem h.2.2.2.1)
  obtain ⟨m, rfl⟩ := InL.exists_ord (opair E (Rl V)) (isOrd_of_mem_omega h.2.2.2.2.1)
  obtain ⟨x, rfl⟩ := InL.exists_real E hx
  obtain ⟨P, rfl⟩ : ∃ P', InL.emb (opair E (Rl V)) P' = P := ⟨⟨P, hP⟩, rfl⟩
  rw [(InL.emb (opair E (Rl V))).lvDat_iff hR] at h
  have hx' : x ∈ Rl (classSub (InL (opair E (Rl V)))) :=
    (InL.emb (opair E (Rl V))).mem_iff.1 (hR.symm ▸ hx)
  have ho : ∀ α, IsOrd ((InL.emb (opair E (Rl V))) α) → IsOD ∅ α := fun α hα =>
    .ord ((InL.emb (opair E (Rl V))).isOrd_iff.1 hα)
  refine (isHODL_iff x).2 ((isOD_iff_HD hx').1 ?_)
  refine IsOD.trans (Q := opair P (opair β (opair α (opair ξ m)))) ?_ ?_
  · refine (ub_isOD_clFam hW hE h.1).opair ((ho β hβ).opair ?_)
    have h1 := (InL.emb (opair E (Rl V))).isOrd_iff.1 hβ
    exact (IsOD.ord (h1.mem h.2.2.1)).opair ((IsOD.ord (h1.mem h.2.2.2.1)).opair
      (.ord (isOrd_of_mem_omega h.2.2.2.2.1)))
  · refine IsOD.of_UP (Φ := fun _ c y => LvDat (pfst (c 0)) (pfst (psnd (c 0)))
      (pfst (psnd (psnd (c 0)))) (pfst (psnd (psnd (psnd (c 0)))))
        (psnd (psnd (psnd (psnd (c 0))))) y) (by prove_up)
        (c := ![opair P (opair β (opair α (opair ξ m)))]) (fun i => by fin_cases i; exact .self _)
        fun y => ?_
    simp only [Matrix.cons_val_zero, pfst_opair, psnd_opair]
    exact ⟨fun h1 => h1.unique h, fun h1 => h1 ▸ h⟩

end Woodin2019
