module

public import Woodin2019.Section6.CorrectnessReflection
public import Woodin2019.Section6.ClassMaps
public import Woodin2019.Section1.InftyBorelTerms
public import SetModel.Forcing.Quotient

/-!
# Sets of elements of `V` in `V(ℝ_G)`

Let `δ` be inaccessible, let `G ⊆ Coll(ω, <δ)` be `V`-generic, and let `ℝ_G` be the set of the reals of `V[G]`.

* `cr_caught_stage`: the `ω`-sequences of elements of `V[G ∩ Coll(ω, <γ)]` that belong to `V[G]` are elements of small
  extensions of this model, for `γ < δ`.
* `cr_exists_stage_of_crAdj`: a subset of a set of `V` that belongs to `V(ℝ_G)` is an element of
  `V[G ∩ Coll(ω, <γ)]` for some `γ < δ`, by the homogeneity of the collapse.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V}

/-- **The `ω`-sequences of elements of a small stage.** Let `δ` be inaccessible, let `G ⊆ Coll(ω, <δ)` be `V`-generic,
and let `X = V[G ∩ Coll(ω, <γ)]`, `γ < δ`. Every `ω`-sequence of elements of `X` in `V[G]` belongs to an extension of
`X` by a filter of `V[G]` that is `X`-generic for a forcing notion in `V_δ` of `X`. The filter is `G ∩ Coll(ω, <γ')` for
a large `γ' < δ`, which is generic over `X` for a quotient of `Coll(ω, <γ')`. -/
theorem cr_caught_stage (hδ : IsInacc δ) (G : Generic (levyCol δ)) {γ : V} (hγ : γ ∈ δ) (k : Generic (levyCol γ))
    (e : EndEmb k.Ext G.Ext) (he : ∀ x, e (k.chkEmb x) = G.chkEmb x)
    (heg : e k.gen = G.gen ∩ G.chkEmb (colP γ)) : e.Caught (k.chkEmb δ) := by
  intro F hF hv
  have hδO := hδ.1.1.1
  let j := G.chkEmb
  have hI : IsInnerModel (crRange j) := (crGround_chk G).isInnerModel
  have hd : ∀ {n : ℕ} {f : (Fin n → G.Ext) → G.Ext}, DT f → DP fun c => crRange j (f c) := fun hf =>
    DP.comp₁ hI.definable hf
  -- names in `V` for the values of `F`
  obtain ⟨s, hs, hs'⟩ := exists_fn (R := fun n a => crRange j a ∧ app F n = ev (e k.gen) a) omega (fun n hn => by
    obtain ⟨v, hv⟩ := hv n hn
    obtain ⟨a, rfl⟩ := k.val_surjective v
    exact ⟨j a, ⟨a, rfl⟩, by rw [hv, ← he, ← e.map_ev, k.ev_gen]⟩) ((hd (.var 1)).and (by prove_def))
  obtain ⟨γ₂, hγ₂, h1⟩ := cr_exists_stage hδ G hs fun n hn => (hs' n hn).1
  have hγ' := hδO.union_mem hγ hγ₂
  obtain ⟨k', e', he', heg', hk'⟩ := cr_exists_restrict hδO G hγ'
  obtain ⟨s', rfl⟩ := h1 _ hγ' (fun z hz => mem_union.2 (.inr hz)) k' e' he' heg'
  have hsub : colP γ ⊆ colP (γ ∪ γ₂) := colP_mono fun z hz => mem_union.2 (.inl hz)
  -- the restriction of the filter to the first stage
  let g : k'.Ext := k'.gen ∩ k'.chkEmb (colP γ)
  have hg : e' g = e k.gen := by
    rw [heg, e'.map_inter, heg', he']
    refine SetModel.ext fun z => ?_
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, j.subset_iff.2 hsub z h.2⟩, h.2⟩⟩
  have hgk : ∀ x, x ∈ g ↔ ∃ q, q ∈ k ∧ x = k'.chkEmb q := fun x => by
    rw [← e'.mem_iff, hg, e.mem_map]
    constructor
    · rintro ⟨w, hw, h2⟩
      obtain ⟨q, hq, rfl⟩ := k.mem_gen.1 hw
      exact ⟨q, hq, e'.inj (h2.trans ((he q).trans (he' q).symm))⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, k.mem_gen.2 ⟨q, hq, rfl⟩, (he' q).trans (he q).symm⟩
  obtain ⟨𝕋, h𝕋, L, hL⟩ := k'.exists_quotient k hgk
  have hl : IsLim (k.chkEmb δ) := k.chkEmb.isLim_iff.2 hδ.1.1
  obtain ⟨τ, hτ⟩ := k'.val_surjective (lam omega fun n => ev g (app s' n))
  refine ⟨𝕋, isTrans_mem_Vs hl h𝕋 (k.chkEmb_mem_Vs hδO (colP_mem_Vs hδ.1.1 hδ.2.1 hγ')), L, e' k'.gen, fun x => ?_,
    k.chkEmb τ, ?_⟩
  · rw [e'.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, hq, rfl⟩ := k'.mem_gen.1 hw
      exact ⟨k.chkEmb q, (hL _).2 ⟨q, hq, rfl⟩, (he' q).trans (he q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hL _).1 hq
      exact ⟨_, k'.mem_gen.2 ⟨p, hp, rfl⟩, (he p).trans (he' p).symm⟩
  · rw [he, ← he', ← e'.map_ev, k'.ev_gen, hτ]
    refine hF.ext (by rw [← e'.map_omega]; exact e'.isFn_iff.2 (isFn_lam _)) fun n hn => ?_
    obtain ⟨m, hm, rfl⟩ := e'.exists_omega hn
    rw [← e'.map_app, app_lam hm, e'.map_ev, hg, e'.map_app]
    exact (hs' _ hn).2

/-- **Homogeneity.** Let `δ` be inaccessible, let `G ⊆ Coll(ω, <δ)` be `V`-generic, and let `T` be a subset of a set `D`
of `V` that belongs to `V(ℝ_G)`. Then `T` belongs to the models `V[G ∩ Coll(ω, <γ)]` for all large `γ < δ`.

The set `T` is the value of a term of `V` at a finite sequence `y` of reals and `ℝ_G`, and `y` belongs to some
`X = V[G ∩ Coll(ω, <γ)]`. For every condition `p` there is an `X`-generic filter `H ⊆ Coll(ω, <δ)` with `p ∈ H` such
that `X[H]` and `V[G]` have the same reals. So no condition forces a wrong statement on the value of the term, and `T`
is defined in `X` by the forcing relation. -/
theorem cr_exists_stage_of_crAdj (hδ : IsInacc δ) (G : Generic (levyCol δ)) {T : G.Ext}
    (hT : crAdj G.chkEmb (Rl G.Ext) T) {D : V} (hTD : T ⊆ G.chkEmb D) : ∃ γ, γ ∈ δ ∧ ∀ γ', γ' ∈ δ → γ ⊆ γ' →
      ∀ (h : Generic (levyCol γ')) (e : EndEmb h.Ext G.Ext), (∀ x, e (h.chkEmb x) = G.chkEmb x) →
        e h.gen = G.gen ∩ G.chkEmb (colP γ') → ∃ a, T = e a := by
  have hδO := hδ.1.1.1
  let j := G.chkEmb
  have hI : IsInnerModel (crRange j) := (crGround_chk G).isInnerModel
  have hωj : ∀ {n : G.Ext}, n ∈ (omega : G.Ext) → ∃ m, n = j m := fun hn =>
    let ⟨m, _, hm⟩ := j.exists_omega hn; ⟨m, hm⟩
  -- a term for `T`
  obtain ⟨a, ha, h1⟩ := exists_tmY hI (fun y hy z hz => .inr (by
    obtain ⟨n, hn, rfl⟩ := (mem_Rl.1 hy).mem_iff.1 hz
    obtain ⟨m, hm⟩ := hωj hn
    obtain ⟨m', hm'⟩ := hωj ((mem_Rl.1 hy).app_mem hn)
    exact ⟨opair m m', by rw [j.map_opair, ← hm, ← hm']⟩)) ((crAdj_iff hI).1 hT)
  obtain ⟨y, hy, rfl⟩ := exists_ran_eq ha
  obtain ⟨t, ⟨t, rfl⟩, ht⟩ := h1 y hy (Subset.refl _)
  -- the sequence `y` belongs to a small stage
  obtain ⟨d, r, hd, hr, hdr⟩ := exists_crSeq (s := lam omega fun _ => y)
    ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hy)
  have hy0 : y = app (crSeq d r) ∅ := by rw [← hdr, app_lam empty_mem_omega]
  have hstage : ∀ {x : G.Ext}, x ∈ Rl G.Ext → _ := fun {x} hx =>
    cr_exists_stage hδ G (F := x) (mem_Rl.1 hx).isFn fun n hn => hωj ((mem_Rl.1 hx).app_mem hn)
  obtain ⟨γ₁, hγ₁, hd'⟩ := hstage hd
  obtain ⟨γ₂, hγ₂, hr'⟩ := hstage hr
  refine ⟨γ₁ ∪ γ₂, hδO.union_mem hγ₁ hγ₂, fun γ' hγ' hγγ h e he heg => ?_⟩
  obtain ⟨d, rfl⟩ := hd' γ' hγ' (fun z hz => hγγ z (mem_union.2 (.inl hz))) h e he heg
  obtain ⟨r, rfl⟩ := hr' γ' hγ' (fun z hz => hγγ z (mem_union.2 (.inr hz))) h e he heg
  let y' : h.Ext := app (crSeq d r) ∅
  have hy' : e y' = y := by rw [hy0, e.map_app, map_crSeq, e.map_empty]
  have hc := cr_caught_stage hδ G hγ' h e he heg
  have hδ' : IsInacc (h.chkEmb δ) := h.isInacc_chk hδ (colP_mem_Vs hδ.1.1 hδ.2.1 hγ')
  have hO : ∀ a : G.Ext, IsOrd a → ∃ b, a = e b := fun a ha =>
    let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨h.chkEmb b, by rw [he, hb]⟩
  let ℙ' := levyCol (h.chkEmb δ)
  -- the value of the term in a symmetric extension of the small stage
  have key : ∀ p, p ∈ ℙ'.P → ∃ H : Generic ℙ', p ∈ H ∧ ∀ z,
      (H.chkEmb z ∈ tmY (H.chkEmb y') (Rl H.Ext) (H.chkEmb (h.chkEmb t)) ↔ e z ∈ T) := fun p hp => by
    obtain ⟨ℍ, K, H, E, hpH, hE, h2, h3⟩ := hc.exists_symmetric hδ' (by rw [he]; exact cr_isOmega1_chk hδ G) hO hp
    have hL : EndEmb.Carries e K.chkEmb E := h2
    have hH : EndEmb.Carries H.chkEmb E K.chkEmb := fun y hy hv => let ⟨y', h⟩ := h3 y hy hv; ⟨y', h.symm⟩
    have hR : E (Rl H.Ext) = K.chkEmb (Rl G.Ext) :=
      SetModel.ext fun z => ⟨EndEmb.map_Rl_subset hH z, EndEmb.map_Rl_subset hL z⟩
    refine ⟨H, hpH, fun z => ?_⟩
    rw [← E.mem_iff, map_tmY, hE, hE, hE, hR, hy', he, ← map_tmY, K.chkEmb.mem_iff, ← ht]
  have hU : UP.{u} fun M (c : Fin 3 → M) => c 0 ∈ tmY (c 1) (Rl M) (c 2) := by prove_up
  let Fo : h.Ext → h.Ext → Prop := fun p z => p ∈ ℙ'.P ∧ ∀ H : Generic ℙ', p ∈ H →
    H.chkEmb z ∈ tmY (H.chkEmb y') (Rl H.Ext) (H.chkEmb (h.chkEmb t))
  have hQ : DP fun c : Fin 2 → h.Ext => Fo (c 0) (c 1) :=
    (UP.forced ℙ' hU).subst (t := ![fun c => c 0, fun c => chk (c 1), fun _ => chk y', fun _ => chk (h.chkEmb t)])
      fun i => by
        fin_cases i
        · exact .var 0
        · exact DT.chk (.var 1)
        · exact .const _
        · exact .const _
  have hF : ∀ {n : ℕ} {f g : (Fin n → h.Ext) → h.Ext}, DT f → DT g → DP fun c => Fo (f c) (g c) := fun hf hg =>
    DP.comp₂ hQ hf hg
  let a : h.Ext := sep (h.chkEmb D) fun z => ∃ p, Fo p z
  have ha : ∀ z, z ∈ a ↔ z ∈ h.chkEmb D ∧ ∃ p, Fo p z := fun z => mem_sep
  refine ⟨a, (e.eq_of fun u => ⟨fun hu => ?_, ?_⟩).symm⟩
  · obtain ⟨v, hv, rfl⟩ := j.mem_map.1 (hTD u hu)
    obtain ⟨p, hp⟩ := ℙ'.isPoset.1
    obtain ⟨H, -, h2⟩ := key p hp
    have h3 := (h2 (h.chkEmb v)).2 (by rw [he]; exact hu)
    obtain ⟨q, hq, h4⟩ := hU.exists_forced H ![chk (h.chkEmb v), chk y', chk (h.chkEmb t)] h3
    exact ⟨h.chkEmb v, (ha _).2 ⟨h.chkEmb.mem_iff.2 hv, q, H.mem_P hq, h4⟩, (he v).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨-, p, hp, h2⟩ := (ha z).1 hz
    obtain ⟨H, hpH, h3⟩ := key p hp
    exact (h3 z).1 (h2 H hpH)

end Woodin2019
