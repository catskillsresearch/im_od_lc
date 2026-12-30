module

public import SetModel.Forcing.GenericExtension
public import SetModel.Forcing.Iteration

/-!
# The trivial forcing notion (Section 4)

* `prTriv V`: the forcing notion with one condition.
* `pr_chk_surjective`: its generic extensions are `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V]

section Trivial

variable [IsZF V]

variable (V) in
/-- The forcing notion with one condition. -/
noncomputable def prTriv : ForcingNotion V where
  P := upair ∅ ∅
  R := prod (upair ∅ ∅) (upair ∅ ∅)
  isPoset := ⟨⟨∅, by simp⟩, fun p hp => ⟨hp, hp, opair_mem_prod.2 ⟨hp, hp⟩⟩,
    fun p q r h h' => ⟨h.1, h'.2.1, opair_mem_prod.2 ⟨h.1, h'.2.1⟩⟩⟩

/-- The set of all conditions is a generic filter on the trivial forcing notion. -/
noncomputable def prTrivG : Generic (prTriv V) where
  carrier := {p | p ∈ (prTriv V).P}
  mem_P h := h
  up _ h := h.2.1
  dir {p q} hp hq := by
    have hp' : p = ∅ := by simpa [prTriv] using hp
    have hq' : q = ∅ := by simpa [prTriv] using hq
    subst hp'; subst hq'
    exact ⟨∅, hp, (prTriv V).isPoset.refl hp, (prTriv V).isPoset.refl hp⟩
  meets D hD := by
    obtain ⟨d, hd, h⟩ := hD ∅ (by simp [prTriv])
    exact ⟨d, hd, h.1⟩

/-- An extension by the trivial forcing notion is the ground model. -/
theorem pr_chk_surjective (G : Generic (prTriv V)) (w : G.Ext) : ∃ x, w = G.chkEmb x := by
  let N : G.Ext → Prop := fun w => ∃ x, w = G.chkEmb x
  let f : V ≃ classSub N := Equiv.ofBijective (fun y => ⟨G.chkEmb y, y, rfl⟩)
    ⟨fun y z hyz => G.chkEmb.inj (congrArg Subtype.val hyz), fun ⟨w, y, hy⟩ => ⟨y, Subtype.ext hy.symm⟩⟩
  have : IsZF (classSub N) := IsZF.of_equiv
    (equivOfMem f fun x y => by rw [← SetModel.coe_mem_coe]; exact G.chkEmb.mem_iff)
  refine G.mem_of_isZF (N := N) (fun x y => ?_) (fun x => ⟨x, rfl⟩) ⟨(prTriv V).P, ?_⟩ w
  · rintro ⟨x, rfl⟩ hy
    obtain ⟨z, -, rfl⟩ := G.chkEmb.mem_map.1 hy
    exact ⟨z, rfl⟩
  · symm
    refine G.chkEmb.eq_of fun w => ?_
    rw [G.mem_gen]
    refine exists_congr fun p => and_congr_left fun _ => ⟨G.mem_P, fun hp => ?_⟩
    obtain ⟨q, hq⟩ := G.exists_mem
    have h1 := G.mem_P hq
    rw [show p = q by
      have hp : p = ∅ := by simpa [prTriv] using hp
      have hq : q = ∅ := by simpa [prTriv] using h1
      rw [hp, hq] ]
    exact hq

end Trivial

end Woodin2019
