module

public import Woodin2019.Section4.SealingBelow
public import Woodin2019.Section4.SealingSmall
public import Woodin2019.Section4.SealingTruthForms
public import Woodin2019.Section4.StrongSealingIteration

/-!
# The truth in `L(Γ^∞, ℝ)` and small forcing (Section 4)

Let `δ` be supercompact, let there be a proper class of Woodin cardinals, and let `V[K]` be a generic
extension by a forcing notion in `V_δ`. Then `L(Γ^∞, ℝ)` of `V` and `L(Γ^∞, ℝ)` of `V[K]` satisfy the same
formulas, where a universally Baire set `A` of `V` is replaced by its interpretation in `V[K]`
(`se_rc_small`). The statement allows also parameters that the generic embeddings by the countable towers at
`δ` of `V` and `V[K]` do not move (`Se_Fix`).

* `se_caught_comp`: if every `ω`-sequence of elements of `V[K]` in a model `U` belongs to a small extension of
  `V[K]`, then every `ω`-sequence of elements of `V` in `U` belongs to a small extension of `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {ℙ : ForcingNotion V}

/-- An isomorphism of models as an end embedding. -/
def se_equivEmb {X Y : Type u} [L.Structure X] [L.Structure Y] (f : X ≃[L] Y) : EndEmb X Y where
  toFun := f
  mem_iff' _ _ := mem_equiv f
  inj _ _ h := f.injective h
  exists_eq' _ u _ := ⟨f.symm u, (f.apply_symm_apply u).symm⟩

/-- The `ω`-sequences of elements of `V` in a model `U ⊇ V[K]` belong to small extensions of `V`, if this holds
for the model `V[K]` in place of `V` and `V[K]` is a small extension of `V`. -/
theorem se_caught_comp (K : Generic ℙ) (hδ : IsReg δ) (hP : ℙ.P ∈ Vs δ) {U : Type u} [L.Structure U]
    [IsZFC U] {e : EndEmb K.Ext U} (hc : e.Caught (K.chkEmb δ)) : (e.comp K.chkEmb).Caught δ := by
  intro F hF hv
  obtain ⟨𝕊, hQ, k, g, hg, a, rfl⟩ := hc F hF fun n hn => let ⟨v, h⟩ := hv n hn; ⟨K.chkEmb v, h⟩
  have hg' : IsImg e k g := hg
  obtain ⟨𝕊', h1, h2, k', f, hf⟩ := se_exists_restrict k
  have hl : IsLim (K.chkEmb δ) := K.chkEmb.isLim_iff.2 hδ.1
  obtain ⟨ℙ', hP', K', f', hf'⟩ := K.cs_exists_iteration hδ hP (h1 ▸ hQ)
    (isTrans_mem_Vs hl h2 (prod_mem_Vs hl hQ hQ)) k'
  let D : EndEmb K'.Ext U := (hg'.emb.comp (se_equivEmb f)).comp (se_equivEmb f'.symm)
  have hD : ∀ x, D (K'.chkEmb x) = e (K.chkEmb x) := fun x => by
    change hg'.emb (f (f'.symm (K'.chkEmb x))) = _
    rw [← hf' x, f'.symm_apply_apply, hf, hg'.emb_chk]
  obtain ⟨b, hb⟩ := K'.val_surjective (f' (f.symm (k.val a)))
  refine ⟨ℙ', hP', K', D K'.gen, fun x => ?_, b, ?_⟩
  · rw [D.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨q, hq, rfl⟩ := K'.mem_gen.1 hy
      exact ⟨q, hq, hD q⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, K'.chk_mem_gen.2 hq, (hD q).symm⟩
  · change ev g (e a) = ev (D K'.gen) (e (K.chkEmb b))
    rw [← hD, ← D.map_ev, K'.ev_gen, hb]
    change _ = hg'.emb (f (f'.symm (f' (f.symm (k.val a)))))
    rw [f'.symm_apply_apply, f.apply_symm_apply, hg'.emb_val]

omit [Countable V] in
/-- The property that every `ω`-sequence of elements of `V` belongs to a small extension passes to isomorphic
models. -/
theorem se_caught_equiv {U U' : Type u} [L.Structure U] [L.Structure U'] [IsZFC U] [IsZFC U'] {e : EndEmb V U}
    {e' : EndEmb V U'} (f : U ≃[L] U') (hf : ∀ x, f (e x) = e' x) (hc : e.Caught δ) : e'.Caught δ := by
  intro F hF hv
  have hω : ∀ n : U', n ∈ (omega : U') → f.symm n ∈ (omega : U) := fun n hn =>
    (se_equivEmb f.symm).mem_omega_iff.2 hn
  obtain ⟨𝕊, hQ, k, g, hg, a, h⟩ := hc (f.symm F)
    (by rw [← (se_equivEmb f.symm).map_omega]; exact (se_equivEmb f.symm).isFn_iff.2 hF) fun n hn => by
      obtain ⟨v, hv⟩ := hv (f n) ((se_equivEmb f).mem_omega_iff.2 hn)
      refine ⟨v, f.injective ?_⟩
      rw [hf, ← hv]
      exact ((se_equivEmb f).map_app _ _).trans (congrArg (app · (f n)) (f.apply_symm_apply F))
  refine ⟨𝕊, hQ, k, f g, fun x => ?_, a, ?_⟩
  · refine (se_equivEmb f).mem_map.trans ?_
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨q, hq, rfl⟩ := (hg y).1 hy
      exact ⟨q, hq, hf q⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e q, (hg _).2 ⟨q, hq, rfl⟩, (hf q).symm⟩
  · rw [← hf a, ← f.apply_symm_apply F, h]
    exact (se_equivEmb f).map_ev _ _

/-- The generic embeddings by the countable tower at `δ` do not move the set `s`. -/
def Se_Fix (δ s : V) : Prop := ∀ (hl : IsLim δ) (J : Generic (towerQ δ hl))
  (π : (J.uf (.countable hl)).Ult → J.Ext), J.IsCollapse (.countable hl) π →
    π ((J.uf (.countable hl)).j s) = J.chkEmb s

/-- The image of a universally Baire set under the generic embedding by the countable tower is the projection
of the tree, if the trees complement each other in the extension. -/
theorem se_j_eq_proj (hδ : IsSupercompact δ) {hl : IsLim δ} {J : Generic (towerQ δ hl)}
    {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π) {A T₀ T₁ α : V}
    (hT₀ : IsTreeOn T₀ α) (hT₁ : IsTreeOn T₁ α) (h₀ : proj T₀ α = A) (h₁ : proj T₁ α = Rl V \ A)
    (h : proj (J.chkEmb T₀) (J.chkEmb α) = Rl J.Ext \ proj (J.chkEmb T₁) (J.chkEmb α)) :
    π ((J.uf (.countable hl)).j A) = proj (J.chkEmb T₀) (J.chkEmb α) :=
  hπ.j_eq_proj (hπ.j_Rl hδ.isWoodin.hasStrongEmb) hT₀ hT₁ h₀ h₁ fun x hx => by
    rw [h, mem_sdiff]
    exact (em _).elim .inr fun h1 => .inl ⟨hx, h1⟩

/-- **The truth in `L(Γ^∞, ℝ)` and small forcing.** Let `δ` be supercompact, let there be a proper class of
Woodin cardinals, and let `V[K]` be a generic extension by a forcing notion in `V_δ`. Then `L(Γ^∞, ℝ)` of `V`
and `L(Γ^∞, ℝ)` of `V[K]` satisfy the same formulas. The parameters are universally Baire sets of `V`, with
their interpretations in `V[K]`, and sets that the generic embeddings at `δ` do not move.

Let `V[J]` and `V[K][J']` be extensions of the two models by the countable towers at `δ`. By Tower Sealing the generic
embeddings preserve the truth. The model `V[K][J']` is an extension of `V`, and it is compared with an extension
`V[H']` by `Col(ω, <δ)`. A condition `q ∈ H'` decides the truth in `V[H']`, and `V[J]` is compared with an extension
by a filter `H` with `q ∈ H`. The hypothesis `hTS` is Tower Sealing at supercompact cardinals
(`TowerSealingAtSupercompacts`). -/
theorem se_rc_small (hTS : TowerSealingAtSupercompacts.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (K : Generic ℙ) (hP : ℙ.P ∈ Vs δ) {n : ℕ}
    (φ : FirstOrder.Language.BoundedFormula SetModel.L Empty n) {c : Fin n → V} {c' : Fin n → K.Ext}
    (hc : ∀ i, (IsUB (c i) ∧ IsInterp K.chkEmb (c i) (c' i)) ∨
      (c' i = K.chkEmb (c i) ∧ Se_Fix δ (c i) ∧ Se_Fix (K.chkEmb δ) (K.chkEmb (c i)))) :
    RC (LGam K.Ext) φ c' ↔ RC (LGam V) φ c := by
  have hl := hδ.isInacc.1.1
  have hsup : ∀ {W : Type u} [L.Structure W] [IsZFC W] [Countable W] {δ : W}, IsSupercompact δ → ∀ ρ, ρ ∈ δ →
      ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η := fun hδ ρ hρ =>
    let ⟨η, h1, h2, h3⟩ := hδ.exists_isWoodin hρ; ⟨η, h1, h2, h3.hasStrongEmb⟩
  have hδK : IsSupercompact (K.chkEmb δ) := se_isSupercompact_chk K hδ hP
  have hlK := hδK.isInacc.1.1
  -- the two towers
  obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) (towerQ δ hl).isPoset.1.choose_spec
  obtain ⟨π, hπ⟩ := Generic.exists_isCollapse hl hδ.isWoodin.hasStrongEmb J
  obtain ⟨J', -⟩ := exists_generic (towerQ (K.chkEmb δ) hlK) (towerQ (K.chkEmb δ) hlK).isPoset.1.choose_spec
  obtain ⟨π', hπ'⟩ := Generic.exists_isCollapse hlK hδK.isWoodin.hasStrongEmb J'
  -- the second extension as an extension of `V`
  obtain ⟨ℙ', M, f, hf⟩ := pr_exists_iteration J'
  have hcM : M.chkEmb.Caught δ := se_caught_equiv f (e := J'.chkEmb.comp K.chkEmb) hf
    (se_caught_comp K hδ.isInacc.1 hP (J'.caught hδK.isWoodin.hasStrongEmb (hsup hδK)))
  have hωM : IsOmega1 (M.chkEmb δ) := by
    rw [← hf]
    exact (UP.map_iff (P := fun _ c => IsOmega1 (c 0)) (by prove_up) f.toElementaryEmbedding
      ![J'.chkEmb (K.chkEmb δ)]).2 (Generic.isOmega1_chk hδK.isWoodin.hasStrongEmb J')
  -- the trees
  have htr : ∀ i, ∃ p : Se_Par V, p.IsPar ∧
      ((∃ T₀ T₁ α, p = .inl (T₀, α) ∧ SetModel.IsCompl (levyCol δ) (c i) T₀ T₁ α ∧
        IsInterp K.chkEmb (c i) (c' i)) ∨
      (p = .inr (c i) ∧ c' i = K.chkEmb (c i) ∧ Se_Fix δ (c i) ∧ Se_Fix (K.chkEmb δ) (K.chkEmb (c i)))) :=
    fun i => by
      rcases hc i with ⟨h1, h2⟩ | h
      · obtain ⟨T₀, T₁, α, h3⟩ := h1.exists_isCompl (levyCol δ)
        exact ⟨.inl (T₀, α), ⟨h3.isOrd, h3.tree₀⟩, .inl ⟨T₀, T₁, α, rfl, h3, h2⟩⟩
      · exact ⟨.inr (c i), trivial, .inr ⟨rfl, h⟩⟩
  choose p hp hpc using htr
  -- the comparison with the Levy collapses
  obtain ⟨H', -, h1, h2⟩ := se_exists_levyCol M hcM hδ.isInacc hωM hW (empty_mem_colP δ)
  obtain ⟨q, hq, h3⟩ := se_exists_decided H' φ p
  obtain ⟨H, hqH, h4, h5⟩ := se_exists_levyCol J (J.caught hδ.isWoodin.hasStrongEmb (hsup hδ)) hδ.isInacc
    (Generic.isOmega1_chk hδ.isWoodin.hasStrongEmb J) hW (H'.mem_P hq)
  -- the images of the parameters
  have h6 : (fun i => π ((J.uf (.countable hl)).j (c i))) = fun i => (p i).val J.chkEmb := funext fun i => by
    rcases hpc i with ⟨T₀, T₁, α, h, h7, -⟩ | ⟨h, -, h7, -⟩
    · rw [h]
      exact se_j_eq_proj hδ hπ h7.tree₀ h7.tree₁ h7.proj₀ h7.proj₁ (h4 h7)
    · rw [h]
      exact h7 hl J π hπ
  have h7 : (fun i => f (π' ((J'.uf (.countable hlK)).j (c' i)))) = fun i => (p i).val M.chkEmb :=
      funext fun i => by
    have hpr : ∀ T α, f (proj T α) = proj (f T) (f α) := fun T α =>
      UT.map_eq (f := fun _ c => proj (c 0) (c 1)) (by prove_up) f.toElementaryEmbedding ![T, α]
    rcases hpc i with ⟨T₀, T₁, α, h, h7, h8⟩ | ⟨h, h8, -, h7⟩
    · have h9 : proj (J'.chkEmb (K.chkEmb T₀)) (J'.chkEmb (K.chkEmb α)) =
          Rl J'.Ext \ proj (J'.chkEmb (K.chkEmb T₁)) (J'.chkEmb (K.chkEmb α)) := f.injective (by
        have h10 := h1 h7
        rw [← hf, ← hf, ← hf] at h10
        have h11 : f (Rl J'.Ext) = Rl M.Ext :=
          UT.map_eq (f := fun A (_ : Fin 0 → A) => Rl A) (by prove_up) f.toElementaryEmbedding ![]
        have h12 : ∀ x y, f (x \ y) = f x \ f y := fun x y =>
          UT.map_eq (f := fun _ c => c 0 \ c 1) (by prove_up) f.toElementaryEmbedding ![x, y]
        rw [hpr, h12, hpr, h11]
        exact h10)
      have h10 := ubCompl_down K.chkEmb J'.chkEmb h7.tree₀ h7.tree₁ h9
      obtain h11 : c' i = proj (K.chkEmb T₀) (K.chkEmb α) :=
        h8.unique ⟨α, T₀, T₁, h7.isOrd, h7.tree₀, h7.tree₁, h7.proj₀.symm, h7.proj₁.symm, h10, rfl⟩
      rw [h, se_j_eq_proj hδK hπ' (K.chkEmb.isTreeOn h7.tree₀) (K.chkEmb.isTreeOn h7.tree₁) h11.symm (by
        rw [h11, h10]
        refine SetModel.ext fun x => ?_
        rw [mem_sdiff, mem_sdiff]
        exact ⟨fun hx => ⟨mem_Rl.2 (mem_proj.1 hx).1, fun h' => h'.2 hx⟩, fun hx => by
          by_contra h'; exact hx.2 ⟨hx.1, h'⟩⟩) h9, hpr, hf, hf]
      rfl
    · rw [h, h8, h7 hlK J' π' hπ']
      exact hf _
  rw [← se_rc_tower hTS hδK (ld_manyWoodin_ext hW K) hlK J' hπ' φ c',
    ← se_rc_tower hTS hδ hW hl J hπ φ c, h6, ← h5 φ p hp, h3 H hqH, h2 φ p hp, ← h7]
  exact (se_rc_lGam_elem f.toElementaryEmbedding φ _).symm

end Woodin2019
