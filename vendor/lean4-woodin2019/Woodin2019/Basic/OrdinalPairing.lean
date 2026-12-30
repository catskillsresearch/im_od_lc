module

public import Woodin2019.Basic.InnerModels
public import SetModel.Suslin.TraceList

/-!
# A pairing function on the ordinals in inner models

* `pairOrd β`: a one-to-one function from `β × β` to the ordinals, the same in all inner models.
* `repl_pairOrd_mem`, `mem_of_repl_pairOrd`: a relation on `β` belongs to an inner model if and only if
  the set of ordinals that codes it does.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Pairing

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The rank function of the lexicographic order of `β × β`. -/
noncomputable def pairOrd (β : V) : V := wrk (lexR (memR β) β (memR β) β) (prod β β)

theorem isWellOn_pair {β : V} (hβ : IsOrd β) :
    IsWellOn (lexR (memR β) β (memR β) β) (prod β β) :=
  isWellOn_lexR (isWellOn_memR hβ) (isWellOn_memR hβ)

end Pairing

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop}

/-- The pairing function belongs to every inner model. -/
theorem pairOrd_mem (hN : IsInnerModel N) {β : V} (hβ : IsOrd β) : N (pairOrd β) := by
  have := hN.zfc
  let b : classSub N := ⟨β, hN.ord _ hβ⟩
  have hb : IsOrd b := hN.emb.isOrd_iff.1 hβ
  have h : hN.emb (pairOrd b) = pairOrd β := by
    unfold pairOrd
    rw [hN.emb.map_wrk_of_isWellOn (isWellOn_pair hb), hN.emb.map_lexR, hN.emb.map_memR,
      hN.emb.map_prod]
    rfl
  exact h ▸ Subtype.property _

/-- The image of a relation on an ordinal under the pairing function belongs to the model. -/
theorem repl_pairOrd_mem (hN : IsInnerModel N) {β X : V} (hβ : IsOrd β) (hX : N X) :
    N (repl X (app (pairOrd β))) := by
  have := hN.zfc
  let p : classSub N := ⟨pairOrd β, pairOrd_mem hN hβ⟩
  exact (hN.emb.map_repl (x := ⟨X, hX⟩) (F := app p) (F' := app (pairOrd β))
    (fun w _ => hN.emb.map_app p w) (by prove_def) (by prove_def)) ▸ Subtype.property _

/-- A relation on an ordinal belongs to an inner model if its image under the pairing function does. -/
theorem mem_of_repl_pairOrd (hN : IsInnerModel N) {β F : V} (hβ : IsOrd β) (hFβ : F ⊆ prod β β)
    (h : N (repl F (app (pairOrd β)))) : N F := by
  have hW := isWellOn_pair hβ
  have h4 : F = sep (prod β β) fun w => app (pairOrd β) w ∈ repl F (app (pairOrd β)) :=
    SetModel.ext fun w => by
      rw [mem_sep]
      refine ⟨fun hw => ⟨hFβ w hw, mem_repl_of_mem hw⟩, fun ⟨hw, h5⟩ => ?_⟩
      obtain ⟨w', hw', h6⟩ := (mem_repl).1 h5
      exact hW.wrk_inj hw (hFβ w' hw') h6 ▸ hw'
  have := hN.zfc
  let p : classSub N := ⟨pairOrd β, pairOrd_mem hN hβ⟩
  let q : classSub N := ⟨_, h⟩
  have hβN := hN.ord _ hβ
  have h5 := hN.emb.map_sep (x := ⟨prod β β, hN.prod hβN hβN⟩) (P := fun w => app p w ∈ q)
    (P' := fun w => app (pairOrd β) w ∈ repl F (app (pairOrd β))) (fun w _ => by
      rw [← hN.emb.mem_iff, hN.emb.map_app]; rfl) (by prove_def) (by prove_def)
  exact h4 ▸ h5 ▸ Subtype.property _

end Woodin2019
