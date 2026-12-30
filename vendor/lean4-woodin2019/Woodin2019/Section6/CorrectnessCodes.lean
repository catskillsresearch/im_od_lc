module

public import Woodin2019.Section6.CorrectnessReflection
public import Woodin2019.Section6.CorrectnessGeneric
public import Woodin2019.Section6.CorrectnessWoodin
public import Woodin2019.Section6.CorrectnessCollapseModel
public import Woodin2019.Section6.CorrectnessCollapse

/-!
# Universally Baire sets of generic extensions of `N` that are contained in `V[G][H]`

* `cr_exists_codes`: a universally Baire set of a generic extension of `A` and its complement are the projections of
  trees on an ordinal that are given by `ω`-sequences of elements of `A`.
* `cr_exists_uB_of_generic`: let `G ⊆ Coll(ω, <δ)` be `V`-generic, and let `W ⊆ V[G][H]` be a generic extension of `N`
  that contains `ℝ_G`, for `H ⊆ Coll(ω₁, ℝ_G)`. Then the universally Baire sets of `W` are universally Baire in `V[G]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Closed

/-- The model `U` contains the `ω`-sequences of its elements that belong to `U[H]`, for `H ⊆ Coll(ω₁, X)`. -/
theorem crClosed_chk_crCol {U : Type u} [L.Structure U] [IsZFC U] {κ X : U} (hκ : IsOmega1 κ)
    (H : Generic (crCol κ X)) : CrClosed H.chkEmb := by
  intro F hF hv
  obtain ⟨B, hB⟩ := cr_exists_superset (e := H.chkEmb) (X := ran F) (fun a ha =>
    let ⟨b, hb⟩ := H.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩) fun x hx => by
      obtain ⟨n, hn, rfl⟩ := hF.mem_ran_iff.1 hx
      exact hv n hn
  obtain ⟨f, -, hf⟩ := crCol_seq hκ H (hF.isFunc fun n hn => hB _ (hF.mem_ran_iff.2 ⟨n, hn, rfl⟩))
  exact ⟨f, hf⟩

/-- Let `M ⊆ U` contain the `ω`-sequences of its elements that belong to `U`, and let `U` have this property in `U[H]`.
Then `M` contains the `ω`-sequences of its elements that belong to `M[H₀] ⊆ U[H]`. -/
theorem CrClosed.pull {M U : Type u} [L.Structure M] [L.Structure U] [IsZF M] [IsZF U] {i : EndEmb M U}
    (hi : CrClosed i) {ℙ₀ : ForcingNotion M} {H₀ : Generic ℙ₀} {ℙ : ForcingNotion U} {H : Generic ℙ}
    (hH : CrClosed H.chkEmb) (E : EndEmb H₀.Ext H.Ext) (hE : ∀ x, E (H₀.chkEmb x) = H.chkEmb (i x)) :
    CrClosed H₀.chkEmb := by
  intro F hF hv
  have hv' : ∀ n, n ∈ (omega : H.Ext) → ∃ y, app (E F) n = H.chkEmb (i y) := fun n hn => by
    obtain ⟨n₀, hn₀, rfl⟩ := E.exists_omega hn
    obtain ⟨y, hy⟩ := hv n₀ hn₀
    exact ⟨y, by rw [← E.map_app, hy, hE]⟩
  obtain ⟨f, hf⟩ := hH (E F) (by rw [← E.map_omega]; exact E.isFn_iff.2 hF) fun n hn =>
    let ⟨y, hy⟩ := hv' n hn; ⟨_, hy⟩
  have hf' : IsFn f omega := H.chkEmb.isFn_iff.1 (by
    rw [H.chkEmb.map_omega, ← hf, ← E.map_omega]; exact E.isFn_iff.2 hF)
  obtain ⟨g, rfl⟩ := hi f hf' fun n hn => by
    obtain ⟨y, hy⟩ := hv' _ (H.chkEmb.mem_omega_iff.2 hn)
    exact ⟨y, H.chkEmb.inj (by rw [H.chkEmb.map_app, ← hf, hy])⟩
  exact ⟨g, E.inj (by rw [hf, hE])⟩

end Closed

section Codes

variable {A W W' : Type u} [L.Structure A] [L.Structure W] [L.Structure W'] [IsZFC A] [IsZF W] [IsZF W']

omit [IsZFC A] in
/-- The sequences that give a tree are mapped to such sequences by an embedding of the model. -/
theorem CrCode.map {A' : Type u} [L.Structure A'] {k : EndEmb A W} {k' : EndEmb A' W'} (e : EndEmb W W')
    (he : ∀ r, ∃ r', e (k r) = k' r') {E ν ρ : W} (h : CrCode k (fun _ => True) E ν ρ) :
    CrCode k' (fun _ => True) (e E) (e ν) (e ρ) where
  sub := by
    have h1 := e.subset_iff.2 h.sub
    simpa using h1
  enum := by
    have h1 := e.isFunc_iff.2 h.enum
    simpa using h1
  isFn := by rw [← e.map_omega]; exact e.isFn_iff.2 h.isFn
  mem n hn := by
    obtain ⟨n₀, hn₀, rfl⟩ := e.exists_omega hn
    obtain ⟨r, -, hr⟩ := h.mem n₀ hn₀
    obtain ⟨r', hr'⟩ := he r
    exact ⟨r', trivial, by rw [← e.map_app, hr, hr']⟩

omit [IsZFC A] in
/-- Sequences of a submodel that give a tree in the larger model give a tree in the submodel. -/
theorem CrCode.pull {k : EndEmb A W} {k' : EndEmb A W'} (e : EndEmb W W') (he : ∀ r, e (k r) = k' r) {E ν ρ : W}
    (h : CrCode k' (fun _ => True) (e E) (e ν) (e ρ)) : CrCode k (fun _ => True) E ν ρ where
  sub := e.subset_iff.1 (by simpa using h.sub)
  enum := e.isFunc_iff.1 (by simpa using h.enum)
  isFn := e.isFn_iff.1 (by rw [e.map_omega]; exact h.isFn)
  mem n hn := by
    obtain ⟨r, -, hr⟩ := h.mem _ (e.mem_omega_iff.2 hn)
    exact ⟨r, trivial, e.inj (by rw [e.map_app, hr, he])⟩

end Codes

section Ground

variable {A W : Type u} [L.Structure A] [L.Structure W] [IsZFC A] [IsZFC W] [Countable W]

/-- **Trees for the universally Baire sets of a generic extension.** Let `W` be a generic extension of `A`, where `A`
has a proper class of Woodin cardinals. A universally Baire set of `W` and its complement are the projections of trees
on an ordinal that are given by `ω`-sequences of elements of `A`. -/
theorem cr_exists_codes {n : EndEmb A W} (hW : ManyWoodin A) (hI : IsInnerModel (crRange n))
    (hg : ∃ P R g, IsForcingExt (crRange n) P R g) {B : W} (hB : IsUB B) :
    ∃ (θ : A) (E E' ν ρ ρ' : W), IsOrd θ ∧ CrCode n (fun _ => True) E ν ρ ∧ CrCode n (fun _ => True) E' ν ρ' ∧
      proj (iniTree (n θ) (CrCond E ν ρ)) (n θ) = B ∧
        proj (iniTree (n θ) (CrCond E' ν ρ')) (n θ) = Rl W \ B := by
  obtain ⟨P, R, g, h⟩ := hg
  have := hI.zfc
  let D := h.genData hI
  let e : EndEmb D.filter.Ext W := D.emb
  have hW' : ManyWoodin (classSub (crRange n)) :=
    (UP.manyWoodin.map_iff (crRangeEquiv n).toElementaryEmbedding (![] : Fin 0 → A)).2 hW
  obtain ⟨B, rfl⟩ := h.exists_emb hI B
  have hB' : IsUB B := (h.up_iff hI UP.isUB₁ ![B]).1 hB
  obtain ⟨δ, hδ, hω⟩ := exists_isReg_mem (omega : classSub (crRange n)) isOrd_omega
  obtain ⟨θ, E, E', ν, ρ, ρ', hθ, hC, hC', h1⟩ := cr_exists_isCompl D.filter hW' isInnerModel_true hδ hω
    (fun σ _ hσ => ⟨σ, trivial, Subset.refl _, hσ⟩) (fun _ _ _ => trivial) hB' (crCol ∅ ∅)
  obtain ⟨θ, hθn⟩ := (crRangeEquiv n).surjective θ
  have he : ∀ a, e (D.filter.chkEmb (crRangeEquiv n a)) = n a := fun a => D.emb_chk _
  have he' : ∀ r, ∃ r', e (D.filter.chkEmb r) = n r' := fun r => by
    obtain ⟨a, rfl⟩ := (crRangeEquiv n).surjective r
    exact ⟨a, he a⟩
  have hp : ∀ E ν ρ, proj (iniTree (n θ) (CrCond (e E) (e ν) (e ρ))) (n θ) =
      e (proj (iniTree (D.filter.chkEmb (crRangeEquiv n θ)) (CrCond E ν ρ)) (D.filter.chkEmb (crRangeEquiv n θ))) :=
    fun E ν ρ => by
      have h2 := (h.up_iff hI (Q := fun _ c => c 0 = proj (iniTree (c 1) (CrCond (c 2) (c 3) (c 4))) (c 1)) (by
        unfold CrCond; prove_up) ![proj (iniTree (D.filter.chkEmb (crRangeEquiv n θ)) (CrCond E ν ρ))
          (D.filter.chkEmb (crRangeEquiv n θ)), D.filter.chkEmb (crRangeEquiv n θ), E, ν, ρ]).2 rfl
      rw [← he θ]
      exact h2.symm
  subst hθn
  refine ⟨θ, e E, e E', e ν, e ρ, e ρ', ?_, hC.map e he', hC'.map e he', ?_, ?_⟩
  · exact ((UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (crRangeEquiv n).toElementaryEmbedding ![θ]).1 hθ)
  · rw [hp, h1.proj₀]
  · rw [hp, h1.proj₁]
    have h2 := (h.up_iff hI (Q := fun A c => c 0 = Rl A \ c 1) (by prove_up) ![Rl D.filter.Ext \ B, B]).2 rfl
    exact h2

/-- **Universally Baire sets of generic extensions of `N`.** Let `G ⊆ Coll(ω, <δ)` be `V`-generic and `V[G][H]` a
generic extension of `V[G]` that contains the `ω`-sequences of elements of `V[G]` only if they belong to `V[G]`. Let
`W ⊆ V[G][H]` be a model that is a generic extension of `N`. If `B` is universally Baire in `W`, then `B` is a
universally Baire set of `V[G]`. -/
theorem cr_exists_uB_of_generic {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V}
    (hWV : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (G : Generic (levyCol δ)) {ℙ₀ : ForcingNotion G.Ext}
    (H : Generic ℙ₀) (hH : CrClosed H.chkEmb) (b : EndEmb W H.Ext) (n : EndEmb (classSub N) W)
    (hn : ∀ x, b (n x) = H.chkEmb (G.chkEmb x.1)) (hR : b (Rl W) = H.chkEmb (Rl G.Ext))
    (hI : IsInnerModel (crRange n)) (hg : ∃ P R g, IsForcingExt (crRange n) P R g) {B : W} (hB : IsUB B) :
    ∃ A : G.Ext, IsUB A ∧ b B = H.chkEmb A := by
  have := hN.toIsInnerModel.zfc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  have hδ := hN.supercompact.isInacc
  obtain ⟨θ, E, E', ν, ρ, ρ', hθ, hC, hC', h1, h2⟩ :=
    cr_exists_codes (cr_manyWoodin_classSub hN.toIsInnerModel hδ.1 hδ.2.1 hc ha hWV) hI hg hB
  have hb : ∀ r, ∃ r', b (n r) = (H.chkEmb.comp G.chkEmb) r' := fun r => ⟨r.1, hn r⟩
  obtain ⟨E₁, ν₁, ρ₁, hE, hν, hρ⟩ := hH.exists_code (k := H.chkEmb.comp G.chkEmb) (fun r _ => ⟨_, rfl⟩) (hC.map b hb)
  obtain ⟨E₂, ν₂, ρ₂, hE', hν', hρ'⟩ := hH.exists_code (k := H.chkEmb.comp G.chkEmb) (fun r _ => ⟨_, rfl⟩)
    (hC'.map b hb)
  have hC₁ : CrCode G.chkEmb (fun _ => True) E₁ ν₁ ρ₁ :=
    CrCode.pull (k' := H.chkEmb.comp G.chkEmb) H.chkEmb (fun _ => rfl) (by rw [← hE, ← hν, ← hρ]; exact hC.map b hb)
  have hC₂ : CrCode G.chkEmb (fun _ => True) E₂ ν₂ ρ₂ :=
    CrCode.pull (k' := H.chkEmb.comp G.chkEmb) H.chkEmb (fun _ => rfl) (by rw [← hE', ← hν', ← hρ']; exact hC'.map b hb)
  have key : ∀ {E ν ρ : W} {E₁ ν₁ ρ₁ : G.Ext}, b E = H.chkEmb E₁ → b ν = H.chkEmb ν₁ → b ρ = H.chkEmb ρ₁ →
      ∀ {x x₀}, b x = H.chkEmb x₀ → (x ∈ proj (iniTree (n θ) (CrCond E ν ρ)) (n θ) ↔
        x₀ ∈ proj (iniTree (G.chkEmb θ.1) (CrCond E₁ ν₁ ρ₁)) (G.chkEmb θ.1)) := fun h1 h2 h3 x x₀ hx => by
    rw [← b.mem_proj_iff (isTreeOn_iniTree (by unfold CrCond; prove_def)),
      ← H.chkEmb.mem_proj_iff (isTreeOn_iniTree (by unfold CrCond; prove_def)), EndEmb.map_iniTree_crCond,
      EndEmb.map_iniTree_crCond, h1, h2, h3, hx, hn]
  have hup : ∀ {x₀}, x₀ ∈ Rl G.Ext → ∃ x ∈ Rl W, b x = H.chkEmb x₀ := fun h => by
    have h' := H.chkEmb.mem_iff.2 h
    rw [← hR] at h'
    obtain ⟨x, hx, hx'⟩ := b.mem_map.1 h'
    exact ⟨x, hx, hx'.symm⟩
  have hdn : ∀ {x}, x ∈ Rl W → ∃ x₀ ∈ Rl G.Ext, b x = H.chkEmb x₀ := fun h => by
    have h' := b.mem_iff.2 h
    rw [hR] at h'
    exact H.chkEmb.mem_map.1 h'
  have hpR : ∀ {U : Type u} [L.Structure U] [IsZF U] {T Y z : U}, z ∈ proj T Y → z ∈ Rl U :=
    fun h => mem_Rl.2 (mem_proj.1 h).1
  have hBR : ∀ {z}, z ∈ B → z ∈ Rl W := fun h => hpR (by rwa [← h1] at h)
  refine ⟨_, cr_isUB_of_codes hN.supercompact hWV G (hN.toIsInnerModel.emb.isOrd_iff.2 hθ) hC₁ hC₂ (ext fun x₀ => ?_),
    ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · constructor
    · intro hx
      obtain ⟨x, hxR, hx'⟩ := hup (hpR hx)
      have h3 := (key hE' hν' hρ' hx').2 hx
      rw [h2, mem_sdiff, ← h1] at h3
      exact mem_sdiff.2 ⟨hpR hx, fun h4 => h3.2 ((key hE hν hρ hx').2 h4)⟩
    · intro hx
      obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
      obtain ⟨x, hxR, hx'⟩ := hup hx
      refine (key hE' hν' hρ' hx').1 ?_
      rw [h2, mem_sdiff, ← h1]
      exact ⟨hxR, fun h4 => hxA ((key hE hν hρ hx').1 h4)⟩
  · obtain ⟨x, hx, rfl⟩ := b.mem_map.1 hz
    obtain ⟨x₀, -, hx'⟩ := hdn (hBR hx)
    rw [hx']
    exact H.chkEmb.mem_iff.2 ((key hE hν hρ hx').1 (by rwa [h1]))
  · obtain ⟨x₀, hx₀, rfl⟩ := H.chkEmb.mem_map.1 hz
    obtain ⟨x, -, hx'⟩ := hup (hpR hx₀)
    rw [← hx']
    have h3 := (key hE hν hρ hx').2 hx₀
    rw [h1] at h3
    exact b.mem_iff.2 h3

end Ground

end Woodin2019
