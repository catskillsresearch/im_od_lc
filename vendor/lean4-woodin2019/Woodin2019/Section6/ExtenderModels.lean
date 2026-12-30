module

public import Woodin2019.Section6.ExtenderModelsReflect
public import Woodin2019.Section6.ExtenderModelsSmall

/-!
# Ultrapowers that are weak extender models

* `IsUltExt.isWeakExtenderModel`: the ultrapower of a weak extender model for the supercompactness of `δ`
  by an extender of `V_δ` is a weak extender model for the supercompactness of `δ`.
* `lemma6_60`: the statement of the notes for extenders of `V_δ`.
* `lemma6_59`: the statement of the notes for extenders in a generic extension by a forcing of `V_δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {δ E η : V}

/-- Let `N` be a weak extender model for the supercompactness of `δ` and let `E ∈ V_δ` be an `N`-extender
with the ultrapower embedding `j : N → M`. Then `M` is a weak extender model for the supercompactness of
`δ`.

For `l > δ` let `i : V → P` be the embedding of `exists_emb_agree`, for a limit ordinal `Λ` with
`P_δ(l) ∈ V_Λ`. By `IsUltExt.reflect`, `i(M)` has an element `H` with `H(x) = i(x)` for all
`x ∈ M ∩ V_Λ`. So `i[l] ∈ i(M)`, and the normal fine ultrafilter `U` of all `A ⊆ P_δ(l)` with `i[l] ∈ i(A)`
contains `P_δ(l) ∩ M`. Moreover `U ∩ M` is the set of all `A ∈ i(M)` with `A ⊆ P_δ(l) ∩ M` and
`i[l] ∈ H(A)`, which belongs to `i(M)`, and hence to `M`. -/
theorem IsUltExt.isWeakExtenderModel (hU : IsUltExt N E η j M) (hN : IsWeakExtenderModel N δ)
    (hE : E ∈ Vs δ) : IsWeakExtenderModel M δ := by
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact
  have hω := hδ.2.1
  have hδi := hδ.isInacc
  have hM := hU.isInnerModel hI
  refine ⟨hM, hδ, fun l hl hδl => ?_⟩
  obtain ⟨Λ, hΛr, hΛm⟩ := exists_isReg_mem _ (isOrd_rk (upair l (Pk δ l)))
  have hΛ : IsLim Λ := hΛr.1
  have h1 := isTrans_Vs hΛ.1 _ ((mem_Vs hΛ.1).2 hΛm)
  have hlΛ : l ∈ Λ := (ord_mem_Vs_iff hΛ.1 hl).1 (h1 l (by simp))
  have hPΛ : Pk δ l ∈ Vs Λ := h1 _ (by simp)
  have hTΛ := isTrans_Vs hΛ.1
  obtain ⟨i, P, hi, hκ, hΛi, hag, h0⟩ := exists_emb_agree hN hΛ.1 (hΛ.1.trans hδl hlΛ)
  obtain ⟨h2, H, h3, h4⟩ := hU.reflect hI hi hκ hδi hE hΛ (hΛ.1.trans hδl hlΛ) hag h0
  have hQ := isInnerModel_imCls hi hM
  have hliδ : l ∈ i δ := (hi.isOrd_iff.2 hδ.1).trans hlΛ hΛi
  have hid : DT fun c : Fin 1 → V => i (c 0) := hi.def_j
  -- `i[l]` belongs to `i(M)`
  have h5 : repl l i = repl l (app H) := SetModel.ext fun z => by
    rw [mem_repl hid, mem_repl (by prove_def)]
    refine exists_congr fun ξ => and_congr_right fun hξ => ?_
    rw [h4 ξ (hTΛ _ ((ord_mem_Vs_iff hΛ.1 hl).2 hlΛ) ξ hξ) (hM.ord _ (hl.mem hξ))]
  have h6 : imCls i M (repl l i) := by
    rw [h5]
    exact hQ.s1T_mem₄ (F := fun _ a b _ _ => repl a (app b)) (by prove_s1) (hQ.ord _ hl) h3 h3 h3
  have h7 := imCls_subset hi h6
  have hsz := hi.lc_sizeLtIn_image hl hliδ h7
  have hnm := hi.isNormalMeasure_derUF hω hκ h7 hsz
  have hPk : repl l i ∈ i (Pk δ l) := hi.lc_mem_map_Pk h7 (fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hid).1 hz
    exact hi.mem_iff.2 hξ) hsz
  have hPsub : Pk δ l ⊆ Vs Λ := hTΛ _ hPΛ
  have hMm : ∀ {X z : V}, z ∈ sep X M ↔ z ∈ X ∧ M z := fun {X z} => mem_sep hM.definable
  refine ⟨_, hnm, hi.mem_derUF.2 ⟨fun z hz => (hMm.1 hz).1, ?_⟩, ?_⟩
  · have h8 : sep (Pk δ l) M = Pk δ l ∩ sep (Vs Λ) M := SetModel.ext fun z => by
      rw [mem_inter, hMm, hMm]
      exact ⟨fun h => ⟨h.1, hPsub z h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [h8, hi.map_inter, mem_inter]
    exact ⟨hPk, (hi.mem_map_sep_Vs hM hΛ.1).2 ⟨h6, ((hi.mem_map_Vs hΛ.1).1
      (hi.subset_iff.2 hPsub _ hPk)).2⟩⟩
  -- `U ∩ M` belongs to `i(M)`
  · set X := sep (Pk δ l) M with hX
    have hXΛ : X ∈ Vs Λ := isTrans_mem_Vs hΛ (fun z hz => (hMm.1 hz).1) hPΛ
    have hXQ : imCls i M X := (h2 X hXΛ).2 (sep_Pk_mem hM hδi.1.isCard (hM.ord _ hl))
    have hAm : ∀ A, A ∈ sep (derUF i (Pk δ l) (repl l i)) M ↔
        A ∈ sep (sep (power X) (imCls i M)) fun A => repl l i ∈ app H A := fun A => by
      rw [hMm, hi.mem_derUF, mem_sep (by prove_def), mem_sep hQ.definable, mem_power]
      constructor
      · rintro ⟨⟨h8, h9⟩, h10⟩
        have h11 := isTrans_mem_Vs hΛ h8 hPΛ
        exact ⟨⟨fun z hz => hMm.2 ⟨h8 z hz, hM.trans _ _ h10 hz⟩, (h2 A h11).2 h10⟩,
          by rwa [h4 A h11 h10]⟩
      · rintro ⟨⟨h8, h9⟩, h10⟩
        have h8' : A ⊆ Pk δ l := fun z hz => (hMm.1 (h8 z hz)).1
        have h11 := isTrans_mem_Vs hΛ h8' hPΛ
        have h12 := (h2 A h11).1 h9
        exact ⟨⟨h8', by rwa [h4 A h11 h12] at h10⟩, h12⟩
    refine (h2 _ (isTrans_mem_Vs hΛ (fun A hA => mem_power.2 (hi.mem_derUF.1 (hMm.1 hA).1).1)
      (power_mem_Vs hΛ hPΛ))).1 ?_
    rw [SetModel.ext hAm]
    exact hQ.s1T_mem₄ (F := fun _ a b c _ => sep a fun A => b ∈ app c A) (by prove_s1)
      (hQ.power_mem hXQ) h6 h3 h3

/-- **Lemma 6.60** (`lem:6.60`). Let `N` be a weak extender model for the supercompactness of `δ`, and let
`E ∈ V_δ` be an `N`-extender. Then `Ult₀(N, E)` is a weak extender model for the supercompactness of `δ`.

The notes assume in addition that `N` has the `δ`-genericity property. The proof does not use this
hypothesis, and the statement here omits it. The notes derive the lemma from Lemma 147 of Woodin's work on
suitable extender models, and give no proof. The argument here is that of
`IsUltExt.isWeakExtenderModel`: the action of a supercompactness embedding `i` on the values `j_E(f)(s)` is
given by its action on the functions `f`, since `i(E) = E`. -/
theorem lemma6_60 (hN : IsWeakExtenderModel N δ) (hE : E ∈ Vs δ) (hU : IsUltExt N E η j M) :
    IsWeakExtenderModel M δ := hU.isWeakExtenderModel hN hE

/-- **Lemma 6.59** (`lem:6.59`). Suppose that `δ` is supercompact, `G` is `V`-generic for a partial order
`P ∈ V_δ`, and `E ∈ V[G]_δ` is a `V`-extender. Then in `V[G]`, `Ult₀(V, E)` is a weak extender model for the
supercompactness of `δ`.

Here `N` is the ground model `V` of the notes, and `V` is the extension `V[G] = N[g]`. The notes give no
proof: they call the lemma an immediate corollary of Lemma 147 of Woodin's work on suitable extender models.
The argument here has two steps. The ground model is a weak extender model in the extension
(`IsForcingExt.isWeakExtenderModel`), because the normal fine ultrafilters of `N` generate normal fine
ultrafilters after a forcing of size less than `δ`. Then Lemma 6.60 applies to `N` and `E`. -/
theorem lemma6_59 {P R g : V} (hN : IsInnerModel N) (hG : IsForcingExt N P R g) (hP : P ∈ Vs δ)
    (hδN : N δ) (hδ : haveI := hN.zfc; IsSupercompact (⟨δ, hδN⟩ : classSub N)) (hE : E ∈ Vs δ)
    (hU : IsUltExt N E η j M) : IsWeakExtenderModel M δ :=
  haveI := hN.zfc
  hU.isWeakExtenderModel (hG.isWeakExtenderModel hN hδ hP) hE

end Woodin2019
