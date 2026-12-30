module

public import Woodin2019.Section4.ProjectiveExtensions
public import Woodin2019.Section4.SealingMeasures
public import Woodin2019.Section4.SealingTheorem
public import Woodin2019.Section4.StrongSealingModels

/-!
# Theorem 4.3(2) for extensions by two forcing notions (Section 4)

* `Generic.cs_exists_iteration`: let `ζ` be a regular cardinal, `ℙ ∈ V_ζ` and `𝕊 ∈ V_ζ[G]`. A generic
  extension of `V[G]` by `𝕊` is a generic extension of `V` by a forcing notion in `V_ζ`.
* `cs_isUB_of_ubBelow₂`: so Theorem 4.3(2) holds for the extensions `V[G][J]` as well.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ : ForcingNotion V}

open Iteration in
/-- **The iteration of small forcing notions is small**, with an isomorphism of the extensions. -/
theorem _root_.SetModel.Generic.cs_exists_iteration (G : Generic ℙ) {ζ : V} (hζ : IsReg ζ) (hP : ℙ.P ∈ Vs ζ)
    {𝕊 : ForcingNotion G.Ext} (hS : 𝕊.P ∈ Vs (G.chkEmb ζ)) (hS' : 𝕊.R ∈ Vs (G.chkEmb ζ))
    (H : Generic 𝕊) : ∃ (ℙ' : ForcingNotion V) (_ : ℙ'.P ∈ Vs ζ) (K : Generic ℙ') (F : H.Ext ≃[L] K.Ext),
      ∀ x, F (H.chkEmb (G.chkEmb x)) = K.chkEmb x := by
  obtain ⟨A, hAζ, hA⟩ := G.exists_name_of_isReg hζ hP hS
  obtain ⟨R, -, hR⟩ := G.exists_name_of_isReg hζ hP hS'
  have hl := hζ.1
  let t : V := Vs (succ (rk A))
  have ht : IsTrans t := isTrans_Vs (isOrd_rk A).succ
  have htζ : t ∈ Vs ζ := Vs_mem_Vs hl (hl.2.2 _ ((SetModel.mem_Vs hl.1).1 hAζ))
  let N : V := t ∪ prod (upair ∅ ∅) t
  have h0 : (∅ : V) ∈ Vs ζ := ord_mem_Vs hl (empty_mem_lim hl)
  have hN : N ∈ Vs ζ := union_mem_Vs hl htζ (prod_mem_Vs hl (upair_mem_Vs hl h0 h0) htζ)
  have hU : UP.{u} fun _ (c : Fin 2 → _) => IsPoset (c 0) (c 1) := by prove_up
  obtain ⟨q₀, hq₀, h0⟩ :=
    hU.exists_forced G ![A, R] (by change IsPoset (G.val A) (G.val R); rw [← hA, ← hR]; exact 𝕊.isPoset)
  obtain ⟨K, hK⟩ : ∃ K, K = itG (N := N) (hq := G.mem_P hq₀)
      (hN := fun c s h => se_mem_of_NE ht (mem_Vs_succ_rk A) h) (h0 := h0) G hq₀ hA hR H := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ := exists_emb K hK
  -- the filter `K` belongs to the range of the embedding
  let k : H.Ext := sep (H.chkEmb (G.chkEmb (itP ℙ q₀ N A))) fun z =>
    pfst z ∈ H.chkEmb G.gen ∧ ev (H.chkEmb G.gen) (psnd z) ∈ H.gen
  have hk : ∀ q s, H.chkEmb (G.chkEmb (opair q s)) ∈ k ↔ opair q s ∈ K := fun q s => by
    rw [hK]
    refine (mem_sep).trans (Iff.trans ?_ mem_itG.symm)
    rw [H.chkEmb.mem_iff, G.chkEmb.mem_iff]
    refine and_congr_right fun _ => ?_
    rw [G.chkEmb.map_opair, H.chkEmb.map_opair, pfst_opair, psnd_opair, H.chkEmb.mem_iff,
      ← H.chkEmb.map_ev, G.ev_gen]
    exact and_congr G.chk_mem_gen H.chk_mem_gen
  obtain ⟨F, hF⟩ := pr_exists_equiv E (fun x => ⟨_, hE x⟩) ⟨k, SetModel.ext fun w => by
    rw [E.mem_map, K.mem_gen]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y, hy', rfl⟩ := H.chkEmb.mem_map.1 ((mem_sep).1 hy).1
      obtain ⟨z, hz, rfl⟩ := G.chkEmb.mem_map.1 hy'
      obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hz
      exact ⟨_, (hk q s).1 hy, hE _⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨q, s, rfl⟩ := exists_of_mem_itP (K.mem_P hz)
      exact ⟨_, (hk q s).2 hz, (hE _).symm⟩⟩
  refine ⟨_, ?_, K, F, fun x => (hF _).trans (hE x)⟩
  refine isTrans_mem_Vs hl (fun z (hz : z ∈ itP ℙ q₀ N A) => ?_) (prod_mem_Vs hl hP hN)
  obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hz
  obtain ⟨h1, h2, -⟩ := mem_itP.1 hz
  exact opair_mem_prod.2 ⟨h2.1, h1⟩

/-- **Theorem 4.3(2) for two forcing notions.** Let `δ` be supercompact, let there be a proper class of
Woodin cardinals, let `V_{δ+1}` be countable in `V[G]`, and let `ζ` be a regular limit of Woodin cardinals
with `ℙ ∈ V_ζ` and `𝕊 ∈ V_ζ[G]`. The sets of reals of `V[G][H]` with the property of Baire in the spaces of
`V_ζ[G][H]` are universally Baire. -/
theorem cs_isUB_of_ubBelow₂ (G : Generic ℙ) {δ ζ : V} (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) (hζ : IsReg ζ)
    (hζW : ∀ α, α ∈ ζ → ∃ κ, κ ∈ ζ ∧ α ∈ κ ∧ IsWoodin κ) (hP : ℙ.P ∈ Vs ζ) {𝕊 : ForcingNotion G.Ext}
    (hS : 𝕊.P ∈ Vs (G.chkEmb ζ)) (hS' : 𝕊.R ∈ Vs (G.chkEmb ζ)) (H : Generic 𝕊) {X : H.Ext}
    (hX : X ⊆ Rl H.Ext) (hB : UBBelow (H.chkEmb (G.chkEmb ζ)) X) : IsUB X := by
  obtain ⟨ℙ', hP', K, F, hF⟩ := G.cs_exists_iteration hζ hP hS hS' H
  let i : H.Ext ↪ₑ[L] K.Ext := F.toElementaryEmbedding
  have hi : ∀ x, i (H.chkEmb (G.chkEmb x)) = K.chkEmb x := hF
  have h1 : K.chkEmb (Vs (succ δ)) ≼ᶜ omega := by
    have h2 : H.chkEmb (G.chkEmb (Vs (succ δ))) ≼ᶜ omega := by
      have h3 := H.chkEmb.leC hG
      rwa [H.chkEmb.map_omega] at h3
    have h4 := (UP.map_iff (P := fun _ c => c 0 ≼ᶜ omega) (by prove_up) i
      ![H.chkEmb (G.chkEmb (Vs (succ δ)))]).2 h2
    change i (H.chkEmb (G.chkEmb (Vs (succ δ)))) ≼ᶜ omega at h4
    rwa [hi] at h4
  have h2 : i X ⊆ Rl K.Ext ∧ UBBelow (K.chkEmb ζ) (i X) := by
    have h3 := (UP.map_iff (P := fun A c => c 1 ⊆ Rl A ∧ UBBelow (c 0) (c 1)) (by unfold UBBelow; prove_up)
      i ![H.chkEmb (G.chkEmb ζ), X]).2 ⟨hX, hB⟩
    change i X ⊆ Rl K.Ext ∧ UBBelow (i (H.chkEmb (G.chkEmb ζ))) (i X) at h3
    rwa [hi] at h3
  exact (UP.isUB₁.map_iff i ![X]).1 ((se_ubBelow_iff K hδ hW h1 hζ.1 hζW hP' (i X)).1 h2)

end Woodin2019
