module

public import DerivedModel.Section9.Theorem9_3
public import Woodin2019.DefsUltimateL
public import Woodin2019.Section4.WoodinGeneric
public import Woodin2019.Section6.CorrectnessDerived

/-!
# The universally Baire sets of the collapse of a supercompact cardinal

Let `δ` be supercompact, let there be a proper class of Woodin cardinals, and let `G ⊆ Coll(ω, <δ)` be `V`-generic. The
sets of reals of `L(Γ^∞_G, ℝ_G)` are the universally Baire sets of `V[G]` (`ws_sealed`). The proof takes them from the
derived model at `δ`.

* `ws_isLimWoodin`, `ws_exists_isLtStrong`: `δ` is a limit of Woodin cardinals and of `<δ`-strong cardinals.
* `ws_homstar_eq`: the set `Hom*` of the derived model at `δ` is `Γ^∞_G`. Both consist of the sets of reals `A` such
  that some model `V[G ∩ Coll(ω, <γ)]`, `γ < δ`, has trees for `A` and for its complement. For `Γ^∞_G` this is the
  claim (2.1) in the proof of Theorem 6.67 (`text6_67_derived`), and for `Hom*` it is Theorem 7.1 of J. R. Steel, *The
  derived model theorem*.
* `ws_sealed`: `Γ^∞_G = P(ℝ_G) ∩ L(Γ^∞_G, ℝ_G)`, by Theorem 9.3 of the same paper.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel DerivedModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V}

omit [IsZFC V] in
/-- An elementary embedding of the universe in a transitive class, in the form that the derived model theorem uses. -/
theorem ws_classEmb {j : V → V} {M : V → Prop} (h : IsEmbedding j M) : ClassEmb M j :=
  ⟨h.def_M, h.def_j, h.trans, h.mem, fun φ c => (h.elem φ c).symm.trans (rC_iff φ fun i => ⟨j (c i), h.mem _⟩)⟩

/-- Below a Woodin cardinal `δ` there are arbitrarily large `<δ`-strong cardinals. -/
theorem ws_exists_isLtStrong (hδ : IsWoodin δ) {α : V} (hα : α ∈ δ) : ∃ κ, α ∈ κ ∧ IsLtStrong δ κ := by
  obtain ⟨κ, hκ, hακ, h⟩ := hδ.exists_strongEmb (A := ∅) hα
  have hL : IsLim δ := hδ.1.1.1
  obtain ⟨μ, N, i, hi⟩ := h κ hκ
  refine ⟨κ, hακ, hκ, hi.isReg.isCard, fun η hη => ?_⟩
  obtain ⟨μ, N, i, hi⟩ := h (η ∪ κ) (hL.1.union_mem hη hκ)
  obtain ⟨j, M, hj, hcr, hγj, hVγ, -⟩ := hi.exists_isEmbedding
  have hκO := hL.1.mem hκ
  have hO := hj.lc_isOrd_map hκO
  have hsub : ∀ {ξ}, IsOrd ξ → ξ ⊆ η ∪ κ → ξ ∈ j κ := fun h1 h2 => h1.mem_of_subset_of_mem hO h2 hγj
  have hηj := hsub (hL.1.mem hη) fun z hz => mem_union.2 (.inl hz)
  exact ⟨M, j, { ws_classEmb hj with
    crit := hcr.2.1
    moved := hsub hκO fun z hz => mem_union.2 (.inr hz)
    isOrd := hκO
    l_mem := hηj
    sub := fun x hx => hj.trans _ _ (hj.mem _) (hVγ x (Vs_mono (hL.1.mem hη) (hO.mem hγj)
      (fun z hz => mem_union.2 (.inl hz)) _ hx)) }⟩

variable [Countable V]

/-- A supercompact cardinal is a limit of Woodin cardinals. -/
theorem ws_isLimWoodin (hδ : IsSupercompact δ) : IsLimWoodin δ :=
  ⟨hδ.isInacc.1.1, fun _ hα => hδ.exists_isWoodin hα⟩

omit [Countable V] in
/-- For an inaccessible `δ` the reals of the symmetric collapse are all reals of `V[G]`. -/
theorem ws_rstar_eq (hδ : IsInacc δ) (G : Generic (levyCol δ)) : Rstar G = Rl G.Ext := by
  refine SetModel.ext fun y => (mem_Rstar hδ.1.1.1 G).trans (and_iff_left_of_imp fun hy => ?_)
  obtain ⟨α, hα, a, h⟩ := ((mem_crSymRl hδ.1.1.1).1 ((crSymRl_eq hδ G).symm ▸ hy)).2
  exact ⟨α, hα, a, h⟩


/-- Let `T` and `U` be trees on an ordinal that belong to small stages of the collapse, and let their projections in
`V[G]` be `A` and `ℝ \ A`. Then `A` belongs to `Hom*`, and it is universally Baire. -/
theorem ws_of_trees (hδ : IsSupercompact δ) (hW : ManyWoodin V) (G : Generic (levyCol δ)) {θ : V} (hθ : IsOrd θ)
    {A T U : G.Ext} (hT : IsTreeOn T (G.chkEmb θ)) (hU : IsTreeOn U (G.chkEmb θ))
    (hTs : ∃ α, α ∈ δ ∧ InExt G.chkEmb (gRestr G α) T) (hUs : ∃ α, α ∈ δ ∧ InExt G.chkEmb (gRestr G α) U)
    (h1 : proj T (G.chkEmb θ) = A) (h2 : proj U (G.chkEmb θ) = Rl G.Ext \ A) : A ∈ Homstar G ∧ IsUB A := by
  have hl := ws_isLimWoodin hδ
  have hR := ws_rstar_eq hδ.isInacc G
  obtain ⟨α, hα, h4⟩ := hTs
  obtain ⟨β, hβ, h5⟩ := hUs
  obtain ⟨Kα, hKα⟩ := exists_isRestr G (hl.1.1.mem hα) (hl.1.1.1 _ hα)
  obtain ⟨Kβ, hKβ⟩ := exists_isRestr G (hl.1.1.mem hβ) (hl.1.1.1 _ hβ)
  obtain ⟨T₁, rfl⟩ := (IsImg.inExt_iff hKα).1 h4
  obtain ⟨U₁, rfl⟩ := (IsImg.inExt_iff hKβ).1 h5
  obtain ⟨γ, hγ, hαγ, hβγ, K, hK⟩ := exists_later G hl.1.1 hα hβ
  change IsTreeOn (hKα.emb T₁) _ at hT
  change IsTreeOn (hKβ.emb U₁) _ at hU
  change proj (hKα.emb T₁) _ = _ at h1
  change proj (hKβ.emb U₁) _ = _ at h2
  rw [← hKα.emb_step hK hαγ, ← hK.emb_chk] at hT h1
  rw [← hKβ.emb_step hK hβγ, ← hK.emb_chk] at hU h2
  generalize hKα.step hK hαγ T₁ = T at hT h1
  generalize hKβ.step hK hβγ U₁ = U at hU h2
  have hθK : IsOrd (K.chkEmb θ) := K.chkEmb.isOrd_iff.2 hθ
  have hT' := hK.emb.isTreeOn_iff.1 hT
  have hU' := hK.emb.isTreeOn_iff.1 hU
  subst h1
  refine ⟨(mem_Homstar hl.1.1 G).2 ⟨γ, hγ, K, hK, K.chkEmb θ, T, ⟨_, _, absCompl_of_derivedM hl hγ hK hθK hT' hU'
    (fun x hx hx' => ?_) fun x hx => ?_⟩, SetModel.ext fun x => ?_⟩,
    cr_isUB_of_stage hδ hW G hγ K hK.emb hK.emb_chk hθK hT' hU' h2⟩
  · have h7 := (hK.emb.mem_proj_iff hU').2 hx'
    rw [h2] at h7
    exact (mem_sdiff.1 h7).2 ((hK.emb.mem_proj_iff hT').2 hx)
  · rw [h2, mem_sdiff, and_iff_right (hR ▸ hx)]
    exact em _
  · rw [mem_inter, hR]
    exact (and_iff_left_of_imp fun hx => mem_Rl.2 (mem_proj.1 hx).1).symm

/-- **The universally Baire sets of the collapse.** If `δ` is supercompact and there is a proper class of Woodin
cardinals, then the set `Hom*` of the derived model at `δ` is the set of the universally Baire sets of `V[G]`. -/
theorem ws_homstar_eq (hδ : IsSupercompact δ) (hW : ManyWoodin V) (G : Generic (levyCol δ)) :
    Homstar G = uBs G.Ext := by
  have hl := ws_isLimWoodin hδ
  refine SetModel.ext fun A => ⟨fun hA => ?_, fun hA => ?_⟩
  · let i := InL.emb (opair (Rstar G) (Homstar G))
    obtain ⟨B, rfl, hB, ⟨T, α, hα, hT, h1⟩, U, β, hβ, hU, h2⟩ := ((theorem7_1 hl G).2 A).1 hA
    have hO : IsOrd (α ∪ β) := hα.union hβ
    have hT' := hT.mono_proj (Z := α ∪ β) fun z hz => mem_union.2 (.inl hz)
    have hU' := hU.mono_proj (Z := α ∪ β) fun z hz => mem_union.2 (.inr hz)
    rw [← hT'.2] at h1
    rw [← hU'.2] at h2
    obtain ⟨θ, hθ⟩ := G.exists_eq_chk_of_isOrd (i.isOrd_iff.2 hO)
    have hT₁ := i.isTreeOn hT'.1
    have hU₁ := i.isTreeOn hU'.1
    rw [← hθ] at hT₁ hU₁
    have hRm : ∀ x, x ∈ Rl G.Ext → ∃ y, y ∈ Rl (DerivedM G) ∧ i y = x := fun x hx => by
      have hx' : x ∈ Rstar G := ws_rstar_eq hδ.isInacc G ▸ hx
      exact ⟨⟨x, (inL_left _ _).mem hx'⟩, (mem_Rl_derivedM_iff hl.1 G _).2 hx', rfl⟩
    have hp : ∀ {S : DerivedM G}, IsTreeOn S (α ∪ β) → proj (i S) (G.chkEmb θ) = i (proj S (α ∪ β)) := fun {S} hS => by
      refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨y, -, rfl⟩ := hRm x (mem_Rl.2 (mem_proj.1 hx).1)
        rw [hθ, i.mem_proj_iff_of_ord hS (.of_ord hO)] at hx
        exact i.mem_iff.2 hx
      · obtain ⟨y, hy, rfl⟩ := i.mem_map.1 hx
        rw [hθ, i.mem_proj_iff_of_ord hS (.of_ord hO)]; exact hy
    refine mem_uBs.2 (ws_of_trees hδ hW G (G.chkEmb.isOrd_iff.1 (hθ ▸ i.isOrd_iff.2 hO)) hT₁ hU₁
      (exists_tree_stage hl.1 T.2 hT₁) (exists_tree_stage hl.1 U.2 hU₁) ((hp hT'.1).trans (congrArg i h1.symm)) ?_).2
    rw [hp hU'.1, ← h2, i.map_sdiff]
    congr 1
    refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := i.mem_map.1 hx
      exact ws_rstar_eq hδ.isInacc G ▸ (mem_Rl_derivedM_iff hl.1 G y).1 hy
    · obtain ⟨y, hy, rfl⟩ := hRm x hx
      exact i.mem_iff.2 hy
  · have := isZF_crVM G
    let i := crVMemb G
    have hR : ∀ x : G.Ext, IsFunc x omega omega → ∃ y, x = i y := fun x hx => (crClosed_crVMemb hδ G).real hx
    obtain ⟨B, ⟨-, ⟨T, α, hα, hT, h1⟩, U, β, hβ, hU, h2⟩, rfl⟩ := (text6_67_derived hW hδ G A).1 hA
    have hO : IsOrd (α ∪ β) := hα.union hβ
    have hT' := hT.mono_proj (Z := α ∪ β) fun z hz => mem_union.2 (.inl hz)
    have hU' := hU.mono_proj (Z := α ∪ β) fun z hz => mem_union.2 (.inr hz)
    rw [← hT'.2] at h1
    rw [← hU'.2] at h2
    obtain ⟨θ, hθ⟩ := G.exists_eq_chk_of_isOrd (i.isOrd_iff.2 hO)
    have hp : ∀ {S}, IsTreeOn S (α ∪ β) → proj (i S) (G.chkEmb θ) = i (proj S (α ∪ β)) := fun hS => by
      rw [cr_map_proj hR hO hS, hθ]
    have hT₁ := i.isTreeOn hT'.1
    have hU₁ := i.isTreeOn hU'.1
    rw [← hθ] at hT₁ hU₁
    have hD : ∀ {S}, IsTreeOn S (G.chkEmb θ) → S ⊆ G.chkEmb (prod (FinSeq omega) (FinSeq θ)) := fun {S} hS z hz => by
      obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hS.1 z hz
      rw [G.chkEmb.map_prod, G.chkEmb.map_FinSeq, G.chkEmb.map_FinSeq, G.chkEmb.map_omega]
      exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, ht⟩⟩
    have hs : ∀ S : classSub (crVM G), IsTreeOn (i S) (G.chkEmb θ) →
        ∃ α, α ∈ δ ∧ InExt G.chkEmb (gRestr G α) (i S) := fun S hS => by
      obtain ⟨γ, hγ, h⟩ := cr_exists_stage_of_crAdj hδ.isInacc G S.2 (hD hS)
      obtain ⟨K, hK⟩ := exists_isRestr G (hl.1.1.mem hγ) (hl.1.1.1 _ hγ)
      obtain ⟨a, ha⟩ := h γ hγ (Subset.refl _) K hK.emb hK.emb_chk hK.emb_gen
      exact ⟨γ, hγ, (IsImg.inExt_iff hK).2 ⟨a, ha⟩⟩
    refine (ws_of_trees hδ hW G (G.chkEmb.isOrd_iff.1 (hθ ▸ i.isOrd_iff.2 hO)) hT₁ hU₁ (hs T hT₁) (hs U hU₁)
      ((hp hT'.1).trans (congrArg i h1.symm)) ?_).1
    rw [hp hU'.1, ← h2, cr_map_compl hR]

/-- If `δ` is supercompact and there is a proper class of Woodin cardinals, then `Γ^∞_G = P(ℝ_G) ∩ L(Γ^∞_G, ℝ_G)` for
every `V`-generic filter `G ⊆ Coll(ω, <δ)`. The set `Γ^∞_G` is the set `Hom*` of the derived model at `δ`
(`ws_homstar_eq`), and the sets of reals of the derived model are the sets in `Hom*` by Theorem 9.3 of Steel's *The
derived model theorem*, since `δ` is a limit of Woodin cardinals and of `<δ`-strong cardinals. -/
theorem ws_sealed (hδ : IsSupercompact δ) (hW : ManyWoodin V) (G : Generic (levyCol δ)) : Sealed G.Ext := fun A => by
  have hl := ws_isLimWoodin hδ
  have h := (theorem9_3 hl (fun _ hα => ws_exists_isLtStrong hδ.isWoodin hα) G).1 A
  rw [← mem_uBs, ← ws_homstar_eq hδ hW G, h, ← ws_rstar_eq hδ.isInacc G]
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨A, h1⟩, rfl, fun x hx => (mem_Rl_derivedM_iff hl.1 G x).2 (h2 _ hx)⟩⟩
  rintro ⟨B, rfl, hB⟩
  exact ⟨B.2, fun x hx => (mem_Rl_derivedM_iff hl.1 G ⟨x, B.2.mem hx⟩).1 (hB _ hx)⟩

end Woodin2019
