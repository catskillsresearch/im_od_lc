module

public import Woodin2019.Section6.CorrectnessModel
public import Woodin2019.Section6.CorrectnessNames

/-!
# The model `N(ℝ_G)[H]` (Theorem 6.67)

Let `N` be a weak extender model of `δ` is supercompact with the `δ`-genericity property, let
`G ⊆ Coll(ω, <δ)` be `V`-generic, and let `H ⊆ Coll(ω₁, ℝ_G)` be `V[G]`-generic. Here `ω₁` and the forcing notion
are computed in `V[G]`.

* `crClosed_crMemb`: `N(ℝ_G)` contains the `ω`-sequences of its elements that belong to `V[G]`.
* `exists_crColM`: the forcing notion `Coll(ω₁, ℝ_G)` belongs to `N(ℝ_G)`.
* `crMH hN G H`: the class `N(ℝ_G)[H]` of `V[G][H]`; `isZF_crMH`, `isZFC_crMH`: it is a model of ZFC.
* `crMHemb`: its embedding in `V[G][H]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V}
  (hN : IsWeakExtenderModel N δ) (G : Generic (levyCol δ)) [IsZFC (classSub N)]

/-- The class `N(ℝ_G)` contains the `ω`-sequences of its elements that belong to `V[G]`. -/
theorem crClosed_crMemb : haveI := isZF_crM hN G; CrClosed (crMemb hN G) := by
  have := isZF_crM hN G
  intro F hF hv
  have h1 : crM hN G F := crM_of_seq hN G hF fun n hn => by
    obtain ⟨y, hy⟩ := hv n hn
    rw [hy]; exact y.property
  exact ⟨⟨F, h1⟩, rfl⟩

/-- The class `N(ℝ_G)` contains the ordinals of `V[G]`. -/
theorem crMemb_ord {α : G.Ext} (hα : IsOrd α) : ∃ β, crMemb hN G β = α := by
  have := isZF_crM hN G
  obtain ⟨β, hβ⟩ := crInner_ord hN.toIsInnerModel G α hα
  exact ⟨crNM hN G β, by rw [crNM_spec, hβ]⟩

/-- The set `ℝ_G` as an element of `N(ℝ_G)`. -/
noncomputable def crRlM : classSub (crM hN G) := ⟨Rl G.Ext, crAdj_self _ _⟩

omit [Countable V] in
theorem crMemb_crRlM : crMemb hN G (crRlM hN G) = Rl G.Ext := rfl

variable {κ : G.Ext}

/-- The forcing notion `Coll(ω₁, ℝ_G)` of `V[G]` belongs to `N(ℝ_G)`. -/
theorem exists_crColM (hκ : IsOmega1 κ) : haveI := isZF_crM hN G;
    ∃ κ' : classSub (crM hN G), crMemb hN G κ' = κ ∧
      crCol κ (Rl G.Ext) = (crMemb hN G).mapF (crCol κ' (crRlM hN G)) := by
  have := isZF_crM hN G
  obtain ⟨κ', rfl⟩ := crMemb_ord hN G hκ.1
  have h1 := crCol_eq_mapF (X := crRlM hN G) (crClosed_crMemb hN G) hκ
  rw [crMemb_crRlM] at h1
  exact ⟨κ', rfl, h1⟩

/-- The class `N(ℝ_G)[H]` of `V[G][H]`. -/
def crMH (H : Generic (crCol κ (Rl G.Ext))) (x : H.Ext) : Prop :=
  haveI := isZF_crM hN G
  crGen (crMemb hN G) H x

theorem isZF_crMH (hκ : IsOmega1 κ) (H : Generic (crCol κ (Rl G.Ext))) : IsZF (classSub (crMH hN G H)) := by
  have := isZF_crM hN G
  obtain ⟨κ', -, h⟩ := exists_crColM hN G hκ
  exact isZF_crGen h H

/-- Every set of a model of ZFC is well-orderable. -/
theorem cr_wellOrderable {A : Type u} [L.Structure A] [IsZFC A] (x : A) : WellOrderable x := by
  obtain ⟨β, hβ, h1, -⟩ := exists_card x
  exact ⟨β, hβ.1, h1⟩

/-- Every generic extension of `N(ℝ_G)` by `Coll(ω₁, ℝ_G)` satisfies the axiom of choice: the generic filter gives
a well-order of `ℝ_G`, and every element of `N(ℝ_G)` belongs to `L(Z, ℝ_G)` for a set `Z ∈ N`. -/
theorem isZFC_crColM_ext {κ' : classSub (crM hN G)} (hκ : IsOmega1 (crMemb hN G κ')) :
    haveI := isZF_crM hN G; ∀ H : Generic (crCol κ' (crRlM hN G)), IsZFC H.Ext := by
  have := isZF_crM hN G
  intro H
  have hl : IsLim κ' := (crMemb hN G).isLim_iff.1 hκ.smallCard.1.1
  have hR : ∀ {y}, y ∈ crRlM hN G ↔ y ∈ Rl (classSub (crM hN G)) := fun {y} => by
    rw [← (crMemb hN G).mem_iff, crMemb_crRlM, mem_Rl, mem_Rl]; exact (crMemb hN G).isReal_iff
  refine isZFC_ext (Y := crRlM hN G) (T := crNM hN G (tc (prod omega omega)))
    ((crNM hN G).isTrans_iff.2 (isTrans_tc _)) ((cr_wellOrderable _).map _) (fun y hy z hz => ?_)
    (fun y => ?_) H ?_
  · rw [(crNM hN G).map_tc, (crNM hN G).map_prod, (crNM hN G).map_omega]
    exact subset_tc _ z ((mem_Rl.1 (hR.1 hy)).1 z hz)
  · obtain ⟨α, hα, h⟩ := y.property
    refine ⟨crNM hN G (Vs α), (crNM hN G).isTrans_iff.2 (isTrans_Vs hα), (cr_wellOrderable _).map _, ?_⟩
    refine ((crMemb hN G).inL_iff fun α hα => crMemb_ord hN G hα).1 ?_
    rw [(crMemb hN G).map_opair, crNM_spec, crMemb_crRlM]; exact h
  · obtain ⟨k, -, hk⟩ := crCol_onto hl ⟨_, hR.2 (mem_Rl.2 ((isFn_lam (F := fun _ => (∅ : classSub (crM hN G)))
      omega).isFunc fun n hn => by rw [app_lam hn]; exact empty_mem_omega))⟩ H
    refine wellOrderable_of_surj (.of_ord (H.chkEmb.isOrd_iff.2 hl.1)) (F := app k) (by prove_def) fun y hy => ?_
    obtain ⟨a, ha, h⟩ := hk y hy; exact ⟨a, ha, h.symm⟩

/-- The class `N(ℝ_G)[H]` is a model of ZFC. -/
theorem isZFC_crMH (hκ : IsOmega1 κ) (H : Generic (crCol κ (Rl G.Ext))) :
    IsZFC (classSub (crMH hN G H)) := by
  have := isZF_crM hN G
  obtain ⟨κ', rfl, h⟩ := exists_crColM hN G hκ
  obtain ⟨H₀, E, -, -, -, hE⟩ := exists_crPull h H
  have := isZFC_crColM_ext hN G hκ H₀
  unfold crMH
  rw [← hE]; exact IsZFC.of_equiv (crRangeEquiv E)

/-- The embedding of `N(ℝ_G)[H]` in `V[G][H]`. -/
noncomputable def crMHemb (hκ : IsOmega1 κ) (H : Generic (crCol κ (Rl G.Ext))) :
    EndEmb (classSub (crMH hN G H)) H.Ext :=
  haveI := isZF_crM hN G
  classEmb fun _ _ h hy => (exists_crColM hN G hκ).elim fun _ h' => crGen.mem h'.2 h hy

end Woodin2019
