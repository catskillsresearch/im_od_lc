module

public import Woodin2019.Section4.TowersGround
public import Woodin2019.Section6.ExtenderModelsSmall

/-!
# Small forcing preserves supercompact cardinals (Section 4)

* `se_isForcingExt_grd`: a generic extension `V[G]` is a forcing extension of the inner model `V`, in the
  sense of the classes of `V[G]`.
* `se_isSupercompact_chk`: a supercompact cardinal `δ` is supercompact in the extensions by forcing notions
  in `V_δ` (Lévy and Solovay). The normal measures of `V` generate normal measures of the extension.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V}

/-- A generic extension is a forcing extension of the class of the sets of the ground model. -/
theorem se_isForcingExt_grd (G : Generic ℙ) :
    IsForcingExt (crRange G.chkEmb) (G.chkEmb ℙ.P) (G.chkEmb ℙ.R) G.gen where
  mem_P := ⟨_, rfl⟩
  mem_R := ⟨_, rfl⟩
  isPoset := G.chkEmb.isPoset_iff.2 ℙ.isPoset
  generic := by
    have hg : ∀ {x}, x ∈ G.gen ↔ ∃ p, p ∈ G ∧ x = G.chkEmb p := G.mem_gen
    refine ⟨fun x hx => ?_, fun p q hp hpq => ?_, fun p q hp hq => ?_, fun D hD hDP h => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hg.1 hx
      exact G.chkEmb.mem_iff.2 (G.mem_P hp)
    · obtain ⟨p, hp', rfl⟩ := hg.1 hp
      obtain ⟨q, -, rfl⟩ := G.chkEmb.mem_map.1 hpq.2.1
      exact hg.2 ⟨q, G.up hp' (G.chkEmb.le_iff.1 hpq), rfl⟩
    · obtain ⟨p, hp', rfl⟩ := hg.1 hp
      obtain ⟨q, hq', rfl⟩ := hg.1 hq
      obtain ⟨r, hr, h1, h2⟩ := G.dir hp' hq'
      exact ⟨_, hg.2 ⟨r, hr, rfl⟩, G.chkEmb.le_iff.2 h1, G.chkEmb.le_iff.2 h2⟩
    · obtain ⟨D, rfl⟩ := hD
      obtain ⟨d, hd, hdD⟩ := G.meets D fun p hp => by
        obtain ⟨q, hq, h1⟩ := h _ (G.chkEmb.mem_iff.2 hp)
        obtain ⟨q, hq', rfl⟩ := G.chkEmb.mem_map.1 hq
        exact ⟨q, hq', G.chkEmb.le_iff.1 h1⟩
      exact ⟨_, hg.2 ⟨d, hdD, rfl⟩, G.chkEmb.mem_iff.2 hd⟩
  exists_name := fun x => by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    exact ⟨G.chkEmb a, ⟨a, rfl⟩, (G.ev_gen a).symm⟩

/-- **Small forcing preserves supercompact cardinals** (Lévy and Solovay). -/
theorem se_isSupercompact_chk (G : Generic ℙ) {δ : V} (hδ : IsSupercompact δ) (hP : ℙ.P ∈ Vs δ) :
    IsSupercompact (G.chkEmb δ) := by
  have hN := tw_isInnerModel_grd G
  have : IsZFC (classSub (crRange G.chkEmb)) := hN.zfc
  let i : V ↪ₑ[L] classSub (crRange G.chkEmb) := (crRangeEquiv G.chkEmb).toElementaryEmbedding
  have h1 : IsSupercompact (i δ) := (UP.isSupercompact.map_iff i ![δ]).2 hδ
  exact ((se_isForcingExt_grd G).isWeakExtenderModel hN h1 ((G.chkEmb.mem_Vs_iff hδ.1).2 hP)).supercompact

end Woodin2019
