module

public import SetModel.Embeddings.PredicateSatisfaction
public import SetModel.Determinacy.ContinuouslyIllfounded
public import SetModel.Reflection.WoodinModelTrees
public import SetModel.StationaryTower.ImageOfTrees
public import SetModel.StationaryTower.SmallTowers

/-!
# The countable tower and `V_{ω+1}` (Section 4)

Let `δ` be a Woodin cardinal and `J` a generic filter on the countable tower `ℚ_{<δ}`. The generic
ultrapower `j : V → M ⊆ V[J]` is the identity on `V_{ω+1}`, and `M` contains every subset of `V_ω` of
`V[J]`, since it is closed under countable sequences.

* `pr_isElemSub_tower`: `V_{ω+1}` is an elementary submodel of the set `V_{ω+1}` of `V[J]`.
* `pr_exists_generic_tower`: for a forcing notion in `V_δ` there is a `V`-generic filter in `V[J]` that
  contains a given condition.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {hl : IsLim δ}

/-- An element of `V_{ω+1}` is a subset of `V_ω`. -/
theorem pr_mem_Vs_succ_omega {x : V} : x ∈ Vs (succ (omega : V)) ↔ x ⊆ Vs (omega : V) := by
  rw [Vs_succ isOrd_omega, mem_power]

section Collapse

variable {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}
  (hπ : J.IsCollapse (.countable hl) π)

include hπ

/-- The generic ultrapower is the identity on `V_{ω+1}`. -/
theorem pr_j_Vs_succ_omega {x : V} (hx : x ∈ Vs (succ (omega : V))) :
    π ((J.uf (.countable hl)).j x) = J.chkEmb x := by
  have h1 := pr_mem_Vs_succ_omega.1 hx
  refine SetModel.ext fun z => ?_
  rw [hπ.mem_j_countable ((leC_of_subset h1).trans Vs_omega_leC), J.chkEmb.mem_map]
  exact exists_congr fun y => and_congr_right fun hy => by rw [hπ.j_Vs_omega (h1 y hy)]

/-- The generic ultrapower contains the set `V_{ω+1}` of `V[J]`. -/
theorem pr_map_Vs_succ_omega (hδ : HasStrongEmb δ) :
    π ((J.uf (.countable hl)).j (Vs (succ omega))) = Vs (succ omega) := by
  have h1 : (J.uf (.countable hl)).j (Vs (succ omega)) = Vs (succ omega) :=
    (up_j_iff (P := fun _ c => c 0 = Vs (succ omega)) (by prove_up) (J.uf _) ![Vs (succ omega)]).2 rfl
  have hω : succ (omega : J.Ext) = hπ.emb (succ omega) := by rw [hπ.emb.map_succ, hπ.emb.map_omega]
  have h2 : ∀ a, π a ∈ Vs (succ (omega : J.Ext)) ↔
      a ∈ Vs (succ (omega : (J.uf (.countable hl)).Ult)) := fun a => by
    rw [hω]
    exact hπ.emb.mem_Vs_iff isOrd_omega.succ
  rw [h1]
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨a, rfl⟩ := hπ.trans _ _ hx
    exact (h2 a).2 ((hπ.mem_iff _ _).1 hx)
  · have h3 := pr_mem_Vs_succ_omega.1 hx
    obtain ⟨a, rfl⟩ := hπ.exists_eq_of_countable hl hδ ((leC_of_subset h3).trans Vs_omega_leC)
      fun z hz => by
        have h4 := h3 z hz
        rw [← J.chkEmb.map_Vs_omega] at h4
        obtain ⟨y, hy, rfl⟩ := J.chkEmb.mem_map.1 h4
        exact ⟨_, hπ.j_Vs_omega hy⟩
    exact (hπ.mem_iff _ _).2 ((h2 a).1 hx)

/-- The generic ultrapower is the identity on the finite sequences of elements of `V_{ω+1}`. -/
theorem pr_j_finSeq {s : V} (hs : s ∈ FinSeq (Vs (succ (omega : V)))) :
    π ((J.uf (.countable hl)).j s) = J.chkEmb s := by
  obtain ⟨n, hn, h1⟩ := mem_FinSeq.1 hs
  refine hπ.j_fin hn h1 (J.chkEmb.isFn_iff.2 h1.isFn) fun i hi => ?_
  rw [← J.chkEmb.map_app, pr_j_Vs_succ_omega hπ (h1.app_mem hi)]

end Collapse

/-- **Elementarity of the countable tower.** If `J` is generic for the countable tower at a Woodin cardinal,
then `V_{ω+1}` is an elementary submodel of the set `V_{ω+1}` of `V[J]`: this set is `j(V_{ω+1})` for the
generic ultrapower `j`. -/
theorem pr_isElemSub_tower (hδ : HasStrongEmb δ) (J : Generic (towerQ δ hl)) :
    IsElemSub (J.chkEmb (Vs (succ omega))) (Vs (succ omega)) := by
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hl hδ
  have hω : succ (omega : J.Ext) = J.chkEmb (succ omega) := by rw [J.chkEmb.map_succ, J.chkEmb.map_omega]
  refine ⟨fun x hx => ?_, fun c hc s hs => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := J.chkEmb.mem_map.1 hx
    rw [hω]
    exact (J.chkEmb.mem_Vs_iff isOrd_omega.succ).2 hy
  · rw [← J.chkEmb.map_Vs_omega] at hc
    obtain ⟨c, hc, rfl⟩ := J.chkEmb.mem_map.1 hc
    rw [← J.chkEmb.map_FinSeq] at hs
    obtain ⟨s, hs, rfl⟩ := J.chkEmb.mem_map.1 hs
    rw [← J.chkEmb.map_Sat, J.chkEmb.mem_iff]
    have h1 := up_j_iff (P := fun _ c => c 0 ∈ Sat (c 1) (c 2)) (by prove_up) (J.uf (.countable hl))
      ![s, Vs (succ omega), c]
    refine h1.symm.trans (hπ.emb.mem_iff.symm.trans ?_)
    change hπ.emb _ ∈ hπ.emb (Sat _ _) ↔ _
    rw [hπ.emb.map_Sat]
    change π ((J.uf (.countable hl)).j s) ∈ Sat (π ((J.uf (.countable hl)).j (Vs (succ omega))))
      (π ((J.uf (.countable hl)).j c)) ↔ _
    rw [pr_j_finSeq hπ (J.chkEmb.mem_iff.1 hs), pr_map_Vs_succ_omega hπ hδ,
      hπ.j_Vs_omega (J.chkEmb.mem_iff.1 hc)]

/-- Every forcing notion in `V_δ` has a generic filter in the extension `V[J]` by the countable tower at
the Woodin cardinal `δ`, because its power set is countable in `V[J]`. -/
theorem pr_exists_generic_tower (hδ : HasStrongEmb δ) (J : Generic (towerQ δ hl)) {𝕎 : ForcingNotion V}
    (hQ : 𝕎.P ∈ Vs δ) {q : V} (hq : q ∈ 𝕎.P) :
    ∃ (h : Generic 𝕎) (E : EndEmb h.Ext J.Ext), q ∈ h ∧ ∀ x, E (h.chkEmb x) = J.chkEmb x := by
  obtain ⟨s, hs, h1⟩ := exists_genIn (J.chkEmb.isPoset_iff.2 𝕎.isPoset) (J.chk_leC_omega hδ hQ)
    (J.chk_leC_omega hδ (power_mem_Vs hl hQ)) (J.chkEmb.mem_iff.2 hq)
  obtain ⟨h, h2⟩ := J.chkEmb.genIn_iff.1 h1
  have h3 : ∀ p, J.chkEmb p ∈ s ↔ p ∈ h := fun p => (h2 _).trans
    ⟨fun ⟨p', h4, h5⟩ => J.chkEmb.inj h5 ▸ h4, fun h4 => ⟨p, h4, rfl⟩⟩
  exact ⟨h, Generic.evEmb J.chkEmb h3, (h3 q).1 hs, fun x => Generic.evEmb_chk J.chkEmb h3 x⟩

end Woodin2019
