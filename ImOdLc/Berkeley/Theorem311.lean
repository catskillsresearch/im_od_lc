module

public import ImOdLc.Berkeley.TBD
public import Woodin2019.Section6.HODWeakExtender
public import Woodin2019.Basic.HereditaryOrdinalDefinability
public import Woodin2019.Section1.LargeCardinalsExtendible
public import Woodin2019.Section3.HODHypothesis

/-!
# Theorem 3.11

At the time of writing this proof is a moving target for its original authors,
so we sketch out the main structure but leave a number of supporting statements
as hypotheses.

This file derives Theorem 3.11 of the Berkeley notes (28 December 2026) from
`TBD`. The ambient universe `V` is a countable model of ZFC with a proper class
of extendible cardinals. The class `N` is an inner model of ZF, carried as a
parameter. The proved steps are the cover half of Theorem 3.6, the existence of
singular limits of extendibles, Proposition 3.13, the comparison of successors
in `HOD^W` and `N`, and the appeal to the HOD dichotomy inside the extension
`W`. The conclusion is that the HOD conjecture fails: `W` is a countable model
of ZFC with an extendible cardinal in which the HOD hypothesis fails.

The paper ends by cutting `W` at a supercompact cardinal above its first
extendible, so as to produce a set model. In the countable-model reading of the
conjecture used by Vu-Le's libraries, the extension `W` is already such a
counter-model, and the cut is not a separate step.
-/

@[expose] public section

set_option maxHeartbeats 800000

open FirstOrder FirstOrder.Language

namespace ImOdLc.Berkeley

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V]

/-! ## Background in ZFC -/

/-- The least extendible cardinal, when the extendibles form a proper class. -/
theorem exists_least_extendible [IsZFC V] (hpc : ClassOfExt V) :
    ∃ δ, IsExtendible δ ∧ ∀ ε, IsExtendible ε → (δ : V) ⊆ ε := by
  obtain ⟨δ, _, hδ⟩ := hpc ∅ isOrd_empty
  obtain ⟨δ₀, hδ₀, hP, hmin⟩ := hδ.1.1.1.exists_least (P := IsExtendible) hδ (by
    prove_def)
  refine ⟨δ₀, hP, fun ε hε => ?_⟩
  have hεO := hε.1.1.1
  rcases hεO.mem_or_subset hδ₀ with h | h
  · exact (hmin ε h hε).elim
  · exact h

/-- In ZFC the successor of an infinite cardinal injects into its power set. -/
theorem cardSucc_leC_power [IsZFC V] {κ : V} (_hκ : IsCard κ) (hω : omega ⊆ κ) :
    cardSucc κ ≼ᶜ power κ := by
  obtain ⟨ρ, f, hρ, hf, hran, hinj⟩ := exists_ordinal_enum (power κ)
  have hf' : IsFunc f ρ (power κ) :=
    hf.isFunc fun ξ hξ => hran ▸ mem_ran.2 ⟨ξ, hf.opair_app_mem hξ⟩
  have hsurj : ∀ b, b ∈ power κ → ∃ a, a ∈ ρ ∧ app f a = b := fun b hb => by
    rw [← hran] at hb
    obtain ⟨ξ, hξ⟩ := mem_ran.1 hb
    have hξρ : ξ ∈ ρ := (opair_mem_prod.1 (hf'.1 _ hξ)).1
    exact ⟨ξ, hξρ, ((hf'.opair_mem_iff hξρ).1 hξ).symm⟩
  have hbij : IsBij f ρ (power κ) := ⟨⟨hf', hinj⟩, hsurj⟩
  obtain ⟨g, hg, _, _⟩ := hbij.exists_inv
  have hρle : ρ ≼ᶜ power κ := ⟨f, hbij.1⟩
  have hpowle : power κ ≼ᶜ ρ := ⟨g, hg.1⟩
  have hρn : ¬ ρ ≼ᶜ κ := fun h => not_power_leC κ (hpowle.trans h)
  have hsub : cardSucc κ ⊆ ρ := fun α hα => by
    have hspec := ((cardSucc_spec (leC_of_subset hω)).2 α).1 hα
    rcases hspec.1.mem_or_subset hρ with h | h
    · exact h
    · exact (hρn ((leC_of_subset h).trans hspec.2)).elim
  exact (leC_of_subset hsub).trans hρle

/-! ## The embedding of `HOD^W` -/

variable {W : Type u} [L.Structure W] [IsZF W] {N : V → Prop}
  {ι : OrdinalIso (V := V) W} (H : HODInto (V := V) W N ι)

/-- Membership of ordinals transfers along the inverse of the ordinal isomorphism. -/
theorem OrdinalIso.mem_toV_iff {α β : W} (hα : IsOrd α) (hβ : IsOrd β) :
    ι.toV α ∈ ι.toV β ↔ α ∈ β := by
  have h := ι.mem_iff (ι.toV α) (ι.toV β) (ι.ord_toV α hα) (ι.ord_toV β hβ)
  rw [ι.right_inv α hα, ι.right_inv β hβ] at h
  exact h.symm

theorem HODInto.emb_upair [IsZF V] {x y : W} (hx : HD (∅ : W) x) (hy : HD (∅ : W) y) :
    H.emb (upair x y) = upair (H.emb x) (H.emb y) := by
  have hu : HD (∅ : W) (upair x y) := hx.upair hy
  refine ext fun z => ?_
  rw [H.emb_image _ hu, H.image_spec _ hu, mem_upair]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_upair] at hw
    exact hw.elim (fun h => .inl (congrArg H.emb h)) (fun h => .inr (congrArg H.emb h))
  · rintro (rfl | rfl)
    · exact ⟨x, mem_upair.2 (.inl rfl), rfl⟩
    · exact ⟨y, mem_upair.2 (.inr rfl), rfl⟩

theorem HODInto.emb_opair [IsZF V] {x y : W} (hx : HD (∅ : W) x) (hy : HD (∅ : W) y) :
    H.emb (opair x y) = opair (H.emb x) (H.emb y) := by
  change H.emb (upair (upair x x) (upair x y)) =
    upair (upair (H.emb x) (H.emb x)) (upair (H.emb x) (H.emb y))
  rw [H.emb_upair (hx.upair hx) (hx.upair hy), H.emb_upair hx hx, H.emb_upair hx hy]

theorem HODInto.emb_inj {x y : W} (hx : HD (∅ : W) x) (hy : HD (∅ : W) y)
    (h : H.emb x = H.emb y) : x = y := by
  refine ext fun z => ?_
  constructor
  · intro hz
    have hzH : HD (∅ : W) z := hx.mem hz
    have : H.emb z ∈ H.emb y := h ▸ (H.mem_iff z x hzH hx).1 hz
    exact (H.mem_iff z y hzH hy).2 this
  · intro hz
    have hzH : HD (∅ : W) z := hy.mem hz
    have : H.emb z ∈ H.emb x := h.symm ▸ (H.mem_iff z y hzH hy).1 hz
    exact (H.mem_iff z x hzH hx).2 this

/-- An injection in `HOD^W` from an ordinal into the power set of an ordinal
yields an injection in `N` of the corresponding ordinals. -/
theorem inj_of_hod [IsZF V] (H : HODInto (V := V) W N ι) (hN : IsZFInner N)
    {μ θ : W} (hμ : IsOrd μ) (hθ : IsOrd θ)
    (hinj : ∃ f, HD (∅ : W) f ∧ IsInj f μ (sep (power θ) (HD (∅ : W)))) :
    ∃ g, N g ∧ IsInj g (ι.toV μ) (sep (power (ι.toV θ)) N) := by
  obtain ⟨f, hfH, hf⟩ := hinj
  let g := H.image f
  have hgN : N g := H.image_mem f hfH
  have hμV : IsOrd (ι.toV μ) := ι.ord_toV μ hμ
  have hθV : IsOrd (ι.toV θ) := ι.ord_toV θ hθ
  have hfun : IsFunc g (ι.toV μ) (sep (power (ι.toV θ)) N) := by
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := (H.image_spec f hfH p).1 hp
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hf.1.1 q hq)
      have hxH : HD (∅ : W) x := HD.ord (hμ.mem hx)
      have hyH : HD (∅ : W) y := ((mem_sep (by prove_def)).1 hy).2
      rw [H.emb_opair hxH hyH]
      refine opair_mem_prod.2 ⟨?_, ?_⟩
      · rw [H.ord x (hμ.mem hx)]
        exact (ι.mem_toV_iff (hμ.mem hx) hμ).2 hx
      · have hDN : DP fun c : Fin 1 → V => N (c 0) := hN.definable
        refine (mem_sep (DP.comp₁ hDN (.var 0))).2 ⟨mem_power.2 fun z hz => ?_, H.maps y hyH⟩
        rw [H.emb_image y hyH, H.image_spec y hyH] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        have hwθ : w ∈ θ := mem_power.1 ((mem_sep (by prove_def)).1 hy).1 w hw
        rw [H.ord w (hθ.mem hwθ)]
        exact (ι.mem_toV_iff (hθ.mem hwθ) hθ).2 hwθ
    · have haμ : ι.toW a ∈ μ := (ι.mem_toV_iff
          (ι.ord_toW a (hμV.mem ha)) hμ).1 (by rw [ι.left_inv a (hμV.mem ha)]; exact ha)
      obtain ⟨y, hy, huniq⟩ := hf.1.2 (ι.toW a) haμ
      have happ : app f (ι.toW a) = y := ((hf.1.opair_mem_iff haμ).1 hy).symm
      have hyH : HD (∅ : W) y :=
        happ ▸ ((mem_sep (by prove_def)).1 (hf.1.app_mem haμ)).2
      refine ⟨H.emb y, (H.image_spec f hfH _).2 ⟨opair (ι.toW a) y, hy, by
          rw [H.emb_opair (HD.ord (hμ.mem haμ)) hyH, H.ord _ (hμ.mem haμ),
            ι.left_inv a (hμV.mem ha)]⟩, fun b hb => ?_⟩
      obtain ⟨q, hq, hqeq⟩ := (H.image_spec f hfH _).1 hb
      obtain ⟨x, y', hx, hy', rfl⟩ := mem_prod.1 (hf.1.1 q hq)
      rw [H.emb_opair (HD.ord (hμ.mem hx)) ((mem_sep (by prove_def)).1 hy').2] at hqeq
      obtain ⟨hxa, hyb⟩ := opair_inj.1 hqeq
      have hxeq : x = ι.toW a := by
        have hxv : ι.toV x = a := by rw [← H.ord x (hμ.mem hx), hxa]
        rw [← hxv, ι.right_inv x (hμ.mem hx)]
      have hyy : y' = y := huniq y' (hxeq ▸ hq)
      rw [hyy] at hyb
      exact hyb.symm.symm
  refine ⟨g, hgN, hfun, fun a b ha hb he => ?_⟩
  have haμ : ι.toW a ∈ μ := (ι.mem_toV_iff
      (ι.ord_toW a (hμV.mem ha)) hμ).1 (by rw [ι.left_inv a (hμV.mem ha)]; exact ha)
  have hbμ : ι.toW b ∈ μ := (ι.mem_toV_iff
      (ι.ord_toW b (hμV.mem hb)) hμ).1 (by rw [ι.left_inv b (hμV.mem hb)]; exact hb)
  have happ : H.emb (app f (ι.toW a)) = H.emb (app f (ι.toW b)) := by
    have hya : app g a = H.emb (app f (ι.toW a)) := by
      have hyH : HD (∅ : W) (app f (ι.toW a)) :=
        ((mem_sep (by prove_def)).1 (hf.1.app_mem haμ)).2
      have hpair : opair a (H.emb (app f (ι.toW a))) ∈ g :=
        (H.image_spec f hfH _).2 ⟨opair (ι.toW a) (app f (ι.toW a)),
          hf.1.opair_app_mem haμ, by
            rw [H.emb_opair (HD.ord (hμ.mem haμ)) hyH, H.ord _ (hμ.mem haμ),
              ι.left_inv a (hμV.mem ha)]⟩
      exact ((hfun.opair_mem_iff ha).1 hpair).symm
    have hyb : app g b = H.emb (app f (ι.toW b)) := by
      have hyH : HD (∅ : W) (app f (ι.toW b)) :=
        ((mem_sep (by prove_def)).1 (hf.1.app_mem hbμ)).2
      have hpair : opair b (H.emb (app f (ι.toW b))) ∈ g :=
        (H.image_spec f hfH _).2 ⟨opair (ι.toW b) (app f (ι.toW b)),
          hf.1.opair_app_mem hbμ, by
            rw [H.emb_opair (HD.ord (hμ.mem hbμ)) hyH, H.ord _ (hμ.mem hbμ),
              ι.left_inv b (hμV.mem hb)]⟩
      exact ((hfun.opair_mem_iff hb).1 hpair).symm
    rw [← hya, ← hyb, he]
  have hyeq : app f (ι.toW a) = app f (ι.toW b) :=
    H.emb_inj ((mem_sep (by prove_def)).1 (hf.1.app_mem haμ)).2
      ((mem_sep (by prove_def)).1 (hf.1.app_mem hbμ)).2 happ
  have hμeq : ι.toW a = ι.toW b := hf.2 _ _ haμ hbμ hyeq
  calc a = ι.toV (ι.toW a) := (ι.left_inv a (hμV.mem ha)).symm
    _ = ι.toV (ι.toW b) := congrArg ι.toV hμeq
    _ = b := ι.left_inv b (hμV.mem hb)

/-! ## Theorem 3.11 -/

set_option linter.style.haveILetI false in
/-- The internal power set of an ordinal of `N` is the set of subsets of that
ordinal that belong to `N`. -/
theorem power_coe [IsZF V] {N : V → Prop} (hN : IsZFInner N) {θ : V} (hθ : N θ) :
    letI := hN.zf
    ((power (⟨θ, hθ⟩ : classSub N) : classSub N) : V) = sep (power θ) N := by
  letI := hN.zf
  refine hN.emb.eq_of (x := power ⟨θ, hθ⟩) (y := sep (power θ) N) fun u => ?_
  rw [mem_sep hN.definable, SetModel.mem_power]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨u, h2⟩, SetModel.mem_power.2 (hN.emb.subset_iff.1 h1), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hN.emb.subset_iff.2 (SetModel.mem_power.1 hw), w.property⟩

set_option linter.style.haveILetI false in
/-- An injection in `N` into the internal power set is an injection in `(N, ∈)`. -/
theorem inj_coe [IsZF V] {N : V → Prop} (hN : IsZFInner N) {κ θ g : V}
    (hκ : N κ) (hθ : N θ) (hg : N g) (hinj : IsInj g κ (sep (power θ) N)) :
    letI := hN.zf
    IsInj (⟨g, hg⟩ : classSub N) ⟨κ, hκ⟩ (power ⟨θ, hθ⟩) := by
  letI := hN.zf
  have hpow := power_coe hN hθ
  refine (hN.emb.isInj_iff (f := ⟨g, hg⟩) (x := ⟨κ, hκ⟩)
    (y := power ⟨θ, hθ⟩)).1 ?_
  change IsInj g κ ((power (⟨θ, hθ⟩ : classSub N) : classSub N) : V)
  rwa [hpow]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 8000000 in
/-- **Theorem 3.11.** If `V` is a countable model of ZFC with a proper class of
extendible cardinals, and `T` records the unproved steps, then some countable
model of ZFC has an extendible cardinal and fails the HOD hypothesis. -/
theorem theorem_3_11 [IsZFC V] [Countable V] {N : V → Prop} (T : TBD N)
    (hpc : ClassOfExt V) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W),
      (∃ δ : W, IsExtendible δ) ∧ ¬ HODHypothesis W := by
  have := T.inner.zf
  obtain ⟨δ₀, hδ₀, hleast⟩ := exists_least_extendible hpc
  have h310 : ∀ κ, IsExtendible κ → δ₀ ∈ κ → IsExtendibleInN N κ :=
    T.thm_3_10 δ₀ hδ₀ hleast
  obtain ⟨E⟩ := T.woodin_226 hpc (fun δ hδ hmin => T.thm_3_10 δ hδ hmin)
  letI := E.str
  letI := E.zf
  letI := E.zfc
  haveI := E.countable
  obtain ⟨δW, _, hδW⟩ := E.classExt ∅ isOrd_empty
  obtain ⟨θ, hδθ, hθ⟩ := exists_singLimExt hpc (E.ι.ord_toV δW hδW.1.1.1)
  have hcov : HasCover N θ := hasCover_of_singLimExt T.thm_3_7 hθ
  have h227 : IsRegIn N (succN N θ) := by
    obtain ⟨hmem, hreg⟩ := T.woodin_227 θ hθ
    exact (isRegIn_iff T.inner.trans ⟨_, hmem⟩).2 hreg
  have h313 := proposition_3_13 T.inner hθ hcov h227
  have hsucc : cardSucc θ = succN N θ := h313.2.symm
  have hregV : IsReg (cardSucc θ) := (cardSucc_spec (leC_of_subset hθ.1.2.1)).1.1
  have hωθ : (omega : V) ∈ θ :=
    (isOrd_omega.subset_iff hθ.1.1.1).1 hθ.1.2.1 |>.resolve_right fun h =>
      hθ.1.2.2 (h ▸ isReg_omega)
  have hωs : omega ∈ cardSucc θ :=
    hregV.1.1.trans hωθ (mem_cardSucc_self hθ.1.1.1 hθ.1.2.1)
  have hmeas : IsMeasurableInN N (cardSucc θ) := T.prop_3_12 _ hregV hωs
  refine ⟨E.W, E.str, E.countable, E.zfc, ⟨δW, hδW⟩, ?_⟩
  intro hH
  have hweak := (theorem6_33 hδW).1 hH
  let θW := E.ι.toW θ
  have hθW : IsOrd θW := E.ι.ord_toW θ hθ.1.1.1
  have hsing : IsSing θW := E.sing θ hθ
  have hδθW : δW ∈ θW := by
    have hmemV : E.ι.toV δW ∈ E.ι.toV θW := by
      rw [E.ι.left_inv θ hθ.1.1.1]
      exact hδθ
    exact (E.ι.mem_toV_iff hδW.1.1.1 hθW).1 hmemV
  have h27 := (theorem6_27 hweak hsing hδθW).2
  -- `(θ⁺)^{HOD} = θ⁺` in `W`
  let θH : HM (∅ : E.W) := ⟨θW, HD.ord hθW⟩
  have hcardH : IsCard θH := by
    have hcardW : IsCard θW := hsing.1
    exact (isCardIn_iff (isInnerModel_HD (∅ : E.W)).trans θH).1 hcardW.isCardIn
  have hωH : omega ⊆ θH := fun z hz => by
    have hzW : (z : E.W) ∈ (omega : E.W) := by
      have h := coe_mem_coe.2 hz
      change (z : E.W) ∈ (omega : E.W)
      rwa [← (isInnerModel_HD (∅ : E.W)).emb.map_omega]
    exact coe_mem_coe.1 (hsing.2.1 _ hzW)
  obtain ⟨fH, hfH⟩ := cardSucc_leC_power (V := HM (∅ : E.W)) hcardH hωH
  have hfW : IsInj (fH : E.W) (cardSucc θW) (sep (power θW) (HD (∅ : E.W))) := by
    have h := ((isInnerModel_HD (∅ : E.W)).emb.isInj_iff).2 hfH
    -- the coerced injection lands in the internal power set
    have hpow : ((power θH : HM (∅ : E.W)) : E.W) = sep (power θW) (HD (∅ : E.W)) := by
      refine (isInnerModel_HD (∅ : E.W)).emb.eq_of fun u => ?_
      rw [mem_sep (by prove_def), mem_power]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨u, h2⟩, mem_power.2 ((isInnerModel_HD (∅ : E.W)).emb.subset_iff.1 h1), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(isInnerModel_HD (∅ : E.W)).emb.subset_iff.2 (mem_power.1 hw), w.property⟩
    have hsuccH : ((cardSucc θH : HM (∅ : E.W)) : E.W) = cardSucc θW := by
      -- successors agree once HOD computes the same successor as `W`
      rw [h27, ← cardSuccIn_coe (isInnerModel_HD (∅ : E.W)).trans θH]
    change IsInj (fH : E.W) ((cardSucc θH : HM _) : E.W) ((power θH : HM _) : E.W) at h
    rwa [hsuccH, hpow] at h
  have hfHOD : HD (∅ : E.W) (fH : E.W) := fH.property
  have hsuccOrd : IsOrd (cardSucc θW) :=
    (cardSucc_spec (leC_of_subset hsing.2.1)).1.1.1.1
  obtain ⟨g, hgN, hginj⟩ :=
    inj_of_hod (V := V) (W := E.W) (N := N) (ι := E.ι) E.hod T.inner
      hsuccOrd hθW ⟨(fH : E.W), hfHOD, hfW⟩
  -- transfer identifies the ordinals with those of `V`
  have hμ : E.ι.toV (cardSucc θW) = cardSucc θ := by
    rw [← E.succ θ hθ, E.ι.left_inv _
      (cardSucc_spec (leC_of_subset hθ.1.2.1)).1.isOrd]
  have hθeq : E.ι.toV θW = θ := E.ι.left_inv θ hθ.1.1.1
  rw [hμ, hθeq] at hginj
  obtain ⟨hκN, hmeasN⟩ := hmeas
  have hθN : N θ := T.inner.ord _ hθ.1.1.1
  have hinjN := inj_coe T.inner hκN hθN hgN hginj
  have hθmem : (⟨θ, hθN⟩ : classSub N) ∈ (⟨cardSucc θ, hκN⟩ : classSub N) :=
    coe_mem_coe.1 (mem_cardSucc_self hθ.1.1.1 hθ.1.2.1)
  exact no_inj_power_of_measurable hmeasN hθmem ⟨⟨g, hgN⟩, hinjN⟩

set_option linter.style.haveILetI false in
/-- The HOD conjecture fails. -/
theorem hodConjecture_fails [IsZFC V] [Countable V] {N : V → Prop} (T : TBD N)
    (hpc : ClassOfExt V) : ¬ HODConjecture.{u} := by
  intro hC
  obtain ⟨W, str, cnt, zfc, ⟨δ, hδ⟩, hnot⟩ := theorem_3_11 T hpc
  letI := str
  letI := zfc
  haveI := cnt
  exact hnot (hC W ⟨δ, (lemma1_27 hδ).1⟩)

end ImOdLc.Berkeley


