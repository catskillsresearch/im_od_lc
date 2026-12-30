module

public import Woodin2019.Section6.CorrectnessHomogeneity
public import Woodin2019.Section6.CorrectnessEquality
public import Woodin2019.Section6.CorrectnessGenericity
public import Woodin2019.Section6.WeakExtenderReflection

/-!
# Suslin and co-Suslin sets in the proof of Theorem 6.67(2)

Let `N` be a weak extender model of `δ` is supercompact with the `δ`-genericity property, let `G ⊆ Coll(ω, <δ)` be
`V`-generic, and let `Γ_G^∞` be the set of the universally Baire sets of `V[G]`. A set of reals is Suslin if it is the
projection of a tree on `ω × κ` for some ordinal `κ`, and it is co-Suslin if its complement is Suslin (`SCS` for both).

* `crVM G`: the class `V(ℝ_G)` of `V[G]`.
* `text6_67_suslin`: the sets in `Γ_G^∞` are Suslin and co-Suslin in `N(ℝ_G)`. This is the claim (4.1).
* `text6_67_derived`: `Γ_G^∞` is the set of the sets of reals in `V(ℝ_G)` that are Suslin and co-Suslin in `V(ℝ_G)`.
  This is the claim (2.1).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Submodel

variable {M U : Type u} [L.Structure M] [L.Structure U] [IsZF M] [IsZF U] {i : EndEmb M U}

/-- A submodel with the reals of `U` has the same set of reals. -/
theorem cr_map_Rl (hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = i y) : i (Rl M) = Rl U := i.eq_of fun u =>
  ⟨fun hu => let ⟨y, hy⟩ := hR u (mem_Rl.1 hu); ⟨y, i.mem_Rl_iff.1 (hy ▸ hu), hy⟩,
    fun ⟨_, hy, h⟩ => h ▸ i.mem_Rl_iff.2 hy⟩

theorem cr_map_compl (hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = i y) (B : M) : i (Rl M \ B) = Rl U \ i B := by
  rw [i.map_sdiff, cr_map_Rl hR]

/-- The projection of a tree on an ordinal is the same in a submodel with the reals of `U`. -/
theorem cr_map_proj (hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = i y) {T α : M} (hα : IsOrd α)
    (hT : IsTreeOn T α) : i (proj T α) = proj (i T) (i α) := i.eq_of fun u => by
  constructor
  · intro hu
    obtain ⟨y, rfl⟩ := hR u (mem_proj.1 hu).1
    exact ⟨y, (i.mem_proj_iff_of_ord hT (.of_ord hα)).1 hu, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (i.mem_proj_iff_of_ord hT (.of_ord hα)).2 hy

/-- Suslin sets of a submodel with the reals of `U` are Suslin sets of `U`. -/
theorem cr_isSuslin_map (hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = i y) {B : M} (h : IsSuslin B) :
    IsSuslin (i B) := by
  obtain ⟨T, α, hα, hT, rfl⟩ := h
  exact ⟨i T, i α, i.isOrd_iff.2 hα, i.isTreeOn hT, cr_map_proj hR hα hT⟩

/-- Suslin and co-Suslin sets of a submodel with the reals of `U` are Suslin and co-Suslin in `U`. -/
theorem cr_scs_map (hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = i y) {B : M} (h : SCS B) : SCS (i B) :=
  ⟨cr_isSuslin_map hR h.1, cr_map_compl hR B ▸ cr_isSuslin_map hR h.2⟩

end Submodel

section Codes

variable {V M U : Type u} [L.Structure V] [L.Structure M] [L.Structure U] [IsZF M] [IsZFC U]

/-- Let the submodel `M` of `U` contain the `ω`-sequences of its elements and the class `N` of the submodel `V`. If a
set of reals `B` of `U` and its complement are the projections of trees on an ordinal of `N` that are given by
`ω`-sequences of elements of `N`, then `B` belongs to `M`, and it is Suslin and co-Suslin in `M`. -/
theorem cr_scs_of_codes {i : EndEmb M U} (hi : CrClosed i) {k : EndEmb V U} {N : V → Prop}
    (hiN : ∀ r, N r → ∃ y, k r = i y) {θ : V} (hθ : IsOrd θ) (hθN : N θ) {E E' ν ν' ρ ρ' B : U}
    (hC : CrCode k N E ν ρ) (hC' : CrCode k N E' ν' ρ') (h : proj (iniTree (k θ) (CrCond E ν ρ)) (k θ) = B)
    (h' : proj (iniTree (k θ) (CrCond E' ν' ρ')) (k θ) = Rl U \ B) : ∃ B₀ : M, SCS B₀ ∧ i B₀ = B := by
  obtain ⟨E, ν, ρ, rfl, rfl, rfl⟩ := hi.exists_code hiN hC
  obtain ⟨E', ν', ρ', rfl, rfl, rfl⟩ := hi.exists_code hiN hC'
  obtain ⟨θ', h1⟩ := hiN θ hθN
  have ht : ∀ E ν ρ, IsTreeOn (iniTree θ' (CrCond E ν ρ)) θ' := fun E ν ρ =>
    isTreeOn_iniTree (by unfold CrCond; prove_def)
  have hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = i y := fun x hx => hi.real hx
  have hθ' : IsOrd θ' := i.isOrd_iff.1 (h1 ▸ k.isOrd_iff.2 hθ)
  rw [h1, ← i.map_iniTree_crCond, ← cr_map_proj hR hθ' (ht _ _ _)] at h h'
  refine ⟨_, ⟨⟨_, _, hθ', ht _ _ _, rfl⟩, ⟨_, _, hθ', ht E' ν' ρ', i.inj ?_⟩⟩, h⟩
  rw [cr_map_compl hR, h, h']

end Codes

section Universe

/-- The class `W(Y)` depends only on the range of the embedding of `W`. -/
theorem crAdj_comp_surj {A B C : Type u} [L.Structure A] [L.Structure B] [L.Structure C] [IsZF A] [IsZF B] [IsZF C]
    {t : EndEmb A B} (ht : Function.Surjective t) {e : EndEmb B C} {e' : EndEmb A C} (he : ∀ x, e' x = e (t x))
    {Y y : C} : crAdj e' Y y ↔ crAdj e Y y := by
  have hf : t.Full := fun w u _ => let ⟨w', h⟩ := ht u; ⟨w', h.symm⟩
  constructor
  · rintro ⟨α, hα, h⟩
    exact ⟨t α, t.isOrd_iff.2 hα, by rwa [← hf.map_Vs hα, ← he]⟩
  · rintro ⟨α, hα, h⟩
    obtain ⟨α, rfl⟩ := ht α
    exact ⟨α, t.isOrd_iff.1 hα, by rwa [he, hf.map_Vs (t.isOrd_iff.1 hα)]⟩

/-- The universe has the genericity property. -/
theorem cr_hasGenericity_true {V : Type u} [L.Structure V] [IsZFC V] {δ : V} (hω : omega ∈ δ) :
    HasGenericity (fun _ : V => True) δ := fun σ _ _ => by
  have h0 : ∀ {p : V}, p ∈ (crOne : ForcingNotion V).P ↔ p = ∅ := fun {p} => by simp [crOne]
  have h1 := (crOne : ForcingNotion V).isPoset
  have h2 : (crOne : ForcingNotion V).P ≼ᶜ omega := LeC.trans ⟨lam (upair ∅ ∅) fun _ => ∅,
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact empty_mem_omega,
    fun x y hx hy _ => (h0.1 hx).trans (h0.1 hy).symm⟩ (.refl _)
  exact ⟨crOne.P, crOne.R, crOne.P, trivial, trivial, h1, ⟨omega, hω, h2⟩, ⟨Subset.refl _, fun p q _ h => h.2.1,
    fun p q hp hq => ⟨p, hp, h1.refl hp, by rw [h0.1 hq, ← h0.1 hp]; exact h1.refl hp⟩, fun D _ hD hd => by
      obtain ⟨q, hq, h⟩ := hd ∅ (h0.2 rfl)
      exact ⟨q, hD q hq, hq⟩⟩, chk σ, trivial, (ev_chk _ _).symm⟩

end Universe

section Ground

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ : ForcingNotion V}

/-- The class `V(ℝ_G)` of the generic extension `V[G]`, where `ℝ_G` is the set of the reals of `V[G]`. -/
def crVM (G : Generic ℙ) (x : G.Ext) : Prop := crAdj G.chkEmb (Rl G.Ext) x

/-- The class `V(ℝ_G)` is a model of ZF. -/
theorem isZF_crVM (G : Generic ℙ) : IsZF (classSub (crVM G)) := isZF_crAdj (crGround_chk G).isInnerModel _

/-- The embedding of the class `V(ℝ_G)` in `V[G]`. -/
noncomputable def crVMemb (G : Generic ℙ) [IsZF (classSub (crVM G))] : EndEmb (classSub (crVM G)) G.Ext :=
  classEmb fun _ _ h hy => crAdj.mem h hy

omit [Countable V] in
theorem crVMemb_apply (G : Generic ℙ) [IsZF (classSub (crVM G))] (x : classSub (crVM G)) : crVMemb G x = x := rfl

/-- The embedding of `V` in the class `V(ℝ_G)`. -/
noncomputable def crVV (G : Generic ℙ) [IsZF (classSub (crVM G))] : EndEmb V (classSub (crVM G)) :=
  G.chkEmb.factor (crVMemb G) fun x => ⟨⟨_, crAdj_app _ _ x⟩, rfl⟩

omit [Countable V] in
theorem crVV_spec (G : Generic ℙ) [IsZF (classSub (crVM G))] (x : V) : crVMemb G (crVV G x) = G.chkEmb x :=
  EndEmb.factor_spec _ _ _ x

omit [Countable V] in
/-- For `N = V`, the class `N(ℝ_G)` is the class `V(ℝ_G)`. -/
theorem crM_true [IsZFC (classSub fun _ : V => True)] {δ : V} (hδ : IsSupercompact δ) (G : Generic (levyCol δ)) :
    crM (isWeakExtenderModel_true hδ) G = crVM G := funext fun _ => propext
  (crAdj_comp_surj (t := (isWeakExtenderModel_true hδ).toIsInnerModel.emb) (fun x => ⟨⟨x, trivial⟩, rfl⟩) fun _ => rfl)

/-- The class `V(ℝ_G)` contains the `ω`-sequences of its elements that belong to `V[G]`. -/
theorem crClosed_crVMemb {δ : V} (hδ : IsSupercompact δ) (G : Generic (levyCol δ)) [IsZF (classSub (crVM G))] :
    CrClosed (crVMemb G) := fun F hF hv => by
  have := (isWeakExtenderModel_true hδ).zfc
  have h1 := crM_of_seq (isWeakExtenderModel_true hδ) G hF fun n hn => by
    obtain ⟨y, hy⟩ := hv n hn
    rw [crM_true hδ G, hy]
    exact y.2
  rw [crM_true hδ G] at h1
  exact ⟨⟨F, h1⟩, rfl⟩

end Ground

section Claims

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V}

/-- A universally Baire set of `V[G]` is Suslin and co-Suslin in every submodel of `V[G]` that contains the class `N`
and the `ω`-sequences of its elements. The trees are given by `ω`-sequences of elements of `N` (`cr_exists_isCompl`). -/
theorem cr_scs_of_isUB {ℙ : ForcingNotion V} (G : Generic ℙ) (hW : ManyWoodin V) (hN : IsInnerModel N) (hδ : IsReg δ)
    (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ) {M : Type u} [L.Structure M] [IsZF M]
    {i : EndEmb M G.Ext} (hi : CrClosed i) (hiN : ∀ r, N r → ∃ y, G.chkEmb r = i y) {A : G.Ext} (hA : IsUB A) :
    ∃ B, SCS B ∧ i B = A := by
  obtain ⟨θ, E, E', ν, ρ, ρ', hθ, h1, h2, h3⟩ := cr_exists_isCompl G hW hN hδ hω hc ha hA (crCol ∅ ∅)
  exact cr_scs_of_codes hi hiN hθ (hN.ord θ hθ) h1 h2 h3.proj₀ h3.proj₁

/-- **The claim (4.1) in the proof of Theorem 6.67** (`txt:6.67-suslin`). Suppose that there is a proper class of Woodin
cardinals, that `N` is a weak extender model of `δ` is supercompact and that `N` has the `δ`-genericity property. Let
`G ⊆ Coll(ω, <δ)` be `V`-generic, and let `A ∈ Γ_G^∞`. Then `A` is Suslin and co-Suslin in `N(ℝ_G)`.

The proof is the one of the notes. The set `A` is homogeneously Suslin in `V[G]`, its measures are generated by measures
of `V`, and the ultrapowers of `N` by these measures are given by `N`-extenders `e_A(s)` and `ρ_A(s, t)` in `N` (Theorem
6.66). The sequence `(e_A, ρ_A)` belongs to `N(ℝ_G)`, and it defines a tree for `ℝ_G \ A` there. The same applies to
`ℝ_G \ A`. -/
theorem text6_67_suslin (hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (_hg : HasGenericity N δ)
    (G : Generic (levyCol δ)) :
    haveI := hN.zfc
    haveI := isZF_crM hN G
    ∀ A : G.Ext, A ∈ uBs G.Ext → ∃ B : classSub (crM hN G), SCS B ∧ (B : G.Ext) = A := by
  have := hN.zfc
  have := isZF_crM hN G
  have hδ := hN.supercompact.isInacc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  exact fun A hA => cr_scs_of_isUB G hW hN.toIsInnerModel hδ.1 hδ.2.1 hc ha (crClosed_crMemb hN G)
    (fun r hr => ⟨crNM hN G ⟨r, hr⟩, (crNM_spec hN G ⟨r, hr⟩).symm⟩) (mem_uBs.1 hA)

/-- **The claim (2.1) in the proof of Theorem 6.67** (`txt:6.67-derived`). Suppose that `δ` is supercompact and that
there is a proper class of Woodin cardinals, and let `G ⊆ Coll(ω, <δ)` be `V`-generic. Then `Γ_G^∞` is the set of all
`A ∈ P(ℝ_G) ∩ V(ℝ_G)` such that `A` is Suslin and co-Suslin in `V(ℝ_G)`.

The notes cite the Derived Model Theorem for this claim. The proof here uses the supercompact cardinal `δ` directly. A
set in `Γ_G^∞` is Suslin and co-Suslin in `V(ℝ_G)` by the claim (4.1) for `N = V` (`text6_67_suslin`). Conversely, let
`S` and `T` be trees in `V(ℝ_G)` with complementary projections. Each of them is definable from elements of `V`, the set
`ℝ_G` and a real. The forcing notion `Coll(ω, <δ)` is homogeneous, and so `S` and `T` belong to `X = V[G ∩ Coll(ω, <γ)]`
for some `γ < δ` (`cr_exists_stage_of_crAdj`). Their projections are complementary in the extensions of `X` by forcing
notions in `V_δ`. Since `δ` is supercompact in `X`, a reflection argument shows that the projection of `S` in `X` is
universally Baire, and its interpretation in `V[G]` is universally Baire by Remark 4.1 (`cr_isUB_of_stage`). -/
theorem text6_67_derived (hW : ManyWoodin V) (hδ : IsSupercompact δ) (G : Generic (levyCol δ)) :
    haveI := isZF_crVM G
    ∀ A : G.Ext, A ∈ uBs G.Ext ↔ ∃ B : classSub (crVM G), (B ⊆ Rl _ ∧ SCS B) ∧ (B : G.Ext) = A := by
  have := isZF_crVM G
  let i := crVMemb G
  have hcl : CrClosed i := crClosed_crVMemb hδ G
  have hR : ∀ x : G.Ext, IsFunc x omega omega → ∃ y, x = i y := fun x hx => hcl.real hx
  intro A
  rw [mem_uBs]
  constructor
  · intro hA
    have hT := isWeakExtenderModel_true hδ
    have := hT.zfc
    -- the claim (4.1) for `N = V`
    have key : ∀ C, crM hT G = C → ∀ [IsZF (classSub C)], ∃ B : classSub C, SCS B ∧ (B : G.Ext) = A := by
      rintro _ rfl _
      exact text6_67_suslin hW hT (cr_hasGenericity_true hδ.isInacc.2.1) G A (mem_uBs.2 hA)
    obtain ⟨B, hB, h⟩ := key _ (crM_true hδ G)
    exact ⟨B, ⟨hB.subset, hB⟩, h⟩
  · rintro ⟨B, ⟨-, ⟨T, α, hα, hT, h1⟩, S, β, hβ, hS, h2⟩, rfl⟩
    -- the two trees on one ordinal `θ` of `V`
    have hO : IsOrd (α ∪ β) := hα.union hβ
    have hT' := hT.mono_proj (Z := α ∪ β) fun z hz => mem_union.2 (.inl hz)
    have hS' := hS.mono_proj (Z := α ∪ β) fun z hz => mem_union.2 (.inr hz)
    rw [← hT'.2] at h1
    rw [← hS'.2] at h2
    replace hT := hT'.1
    replace hS := hS'.1
    obtain ⟨θ, hθ⟩ := G.exists_eq_chk_of_isOrd (i.isOrd_iff.2 hO)
    have hp : ∀ {T}, IsTreeOn T (α ∪ β) → i (proj T (α ∪ β)) = proj (i T) (G.chkEmb θ) := fun hT => by
      rw [cr_map_proj hR hO hT, hθ]
    have h3 : proj (i S) (G.chkEmb θ) = Rl G.Ext \ proj (i T) (G.chkEmb θ) := by
      rw [← hp hS, ← hp hT, ← h1, ← h2, cr_map_compl hR]
    -- the trees belong to a small stage
    have hD : ∀ {T}, IsTreeOn T (α ∪ β) → i T ⊆ G.chkEmb (prod (FinSeq omega) (FinSeq θ)) := fun {T} hT z hz => by
      obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := (hθ ▸ i.isTreeOn hT).1 z hz
      rw [G.chkEmb.map_prod, G.chkEmb.map_FinSeq, G.chkEmb.map_FinSeq, G.chkEmb.map_omega]
      exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, ht⟩⟩
    have hδi := hδ.isInacc
    have hδO := hδi.1.1.1
    obtain ⟨γ₁, hγ₁, h4⟩ := cr_exists_stage_of_crAdj hδi G T.2 (hD hT)
    obtain ⟨γ₂, hγ₂, h5⟩ := cr_exists_stage_of_crAdj hδi G S.2 (hD hS)
    have hγ := hδO.union_mem hγ₁ hγ₂
    obtain ⟨k, e, he, heg, -⟩ := cr_exists_restrict hδO G hγ
    obtain ⟨T₀, h6⟩ := h4 _ hγ (fun z hz => mem_union.2 (.inl hz)) k e he heg
    obtain ⟨S₀, h7⟩ := h5 _ hγ (fun z hz => mem_union.2 (.inr hz)) k e he heg
    have h8 : i B = proj (i T) (G.chkEmb θ) := (congrArg i h1).trans (hp hT)
    change IsUB (i B)
    replace h6 : i T = e T₀ := h6
    replace h7 : i S = e S₀ := h7
    have hT₁ := i.isTreeOn hT
    have hS₁ := i.isTreeOn hS
    rw [← hθ, ← he, h6] at hT₁
    rw [← hθ, ← he, h7] at hS₁
    rw [h6, h7, ← he] at h3
    rw [h8, h6, ← he]
    have hθO : IsOrd (k.chkEmb θ) := e.isOrd_iff.1 (by rw [he, hθ]; exact i.isOrd_iff.2 hO)
    exact cr_isUB_of_stage hδ hW G hγ k e he hθO (e.isTreeOn_iff.1 hT₁) (e.isTreeOn_iff.1 hS₁) h3

end Claims

end Woodin2019
