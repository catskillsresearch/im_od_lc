module

public import SetModel.SetTheory.Mostowski
public import Woodin2019.Section6.CorrectnessInner
public import Woodin2019.Section6.CorrectnessSymmetric
public import Woodin2019.Section6.SymmetricOverInner

/-!
# The model `N(ℝ_G)` (Theorem 6.67)

Let `N` be a weak extender model of `δ` is supercompact with the `δ`-genericity property, let
`G ⊆ Coll(ω, <δ)` be `V`-generic, and let `ℝ_G` be the set of the reals of `V[G]`.

* `crAdj_iff`: if the range of the embedding `e : W → U` is an inner model of `U`, then the class `crAdj e Y` is
  the class `adjCls` of this inner model and `Y`; `isZF_crAdj`: it is a model of ZF.
* `isInnerModel_crInner`: `N` is an inner model of `V[G]`, for every forcing notion of `V`.
* `cr_exists_seq`: a transitive submodel of ZF with the reals of the model `U` contains the `ω`-sequences of `U`
  with values in a set of the submodel that is countable in `U`, if this set has a well order there.
* `crM_of_seq`: every `ω`-sequence of elements of `N(ℝ_G)` in `V[G]` belongs to `N(ℝ_G)`. This is (1.1) of the
  proof of Theorem 6.67.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Class

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {e : EndEmb W U}

/-- The class `W(Y)` is the class `adjCls` of the range of `e`, if this range is an inner model. -/
theorem crAdj_iff (hI : IsInnerModel (crRange e)) {Y y : U} :
    crAdj e Y y ↔ adjCls (crRange e) Y y := by
  have h1 : ∀ α : W, IsOrd α → e (Vs α) = sep (Vs (e α)) (crRange e) := fun α hα =>
    e.eq_of fun u => by
      rw [mem_sep hI.definable]
      constructor
      · rintro ⟨h, v, rfl⟩; exact ⟨v, (e.mem_Vs_iff hα).1 h, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨(e.mem_Vs_iff hα).2 hv, v, rfl⟩
  constructor
  · rintro ⟨α, hα, h⟩
    exact ⟨e α, e.isOrd_iff.2 hα, h1 α hα ▸ h⟩
  · rintro ⟨α, hα, h⟩
    obtain ⟨α, rfl⟩ := hI.ord α hα
    have hα' := e.isOrd_iff.1 hα
    exact ⟨α, hα', (h1 α hα').symm ▸ h⟩

theorem crAdj_eq (hI : IsInnerModel (crRange e)) (Y : U) : crAdj e Y = adjCls (crRange e) Y :=
  funext fun _ => propext (crAdj_iff hI)

/-- The class `W(Y)` is a model of ZF. -/
theorem isZF_crAdj (hI : IsInnerModel (crRange e)) (Y : U) : IsZF (classSub (crAdj e Y)) := by
  rw [crAdj_eq hI]; exact isZF_adjCls hI Y

theorem crAdj.mem {Y y z : U} (h : crAdj e Y y) (hz : z ∈ y) : crAdj e Y z :=
  let ⟨α, hα, h⟩ := h; ⟨α, hα, h.mem hz⟩

theorem crAdj_self (e : EndEmb W U) (Y : U) : crAdj e Y Y := ⟨∅, isOrd_empty, inL_right _ _⟩

theorem crAdj_app (e : EndEmb W U) (Y : U) (x : W) : crAdj e Y (e x) :=
  ⟨succ (rk x), (isOrd_rk x).succ, (inL_left _ _).mem (e.mem_iff.2 (mem_Vs_succ_rk x))⟩

end Class

section Seq

variable {A M U : Type u} [L.Structure A] [L.Structure M] [L.Structure U] [IsZFC A] [IsZF M] [IsZFC U]
  {e : EndEmb A M} {i : EndEmb M U}

omit [IsZFC U] in
/-- A submodel with the same reals has the same relations on `ω`. -/
theorem cr_exists_rel [IsZF U] (hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = i y) {x : U}
    (hx : x ⊆ prod omega omega) : ∃ r, x = i r := by
  classical
  let F : U → U := fun k => if opair (prl k) (prr k) ∈ x then succ ∅ else ∅
  have hFd : ∀ {m : ℕ} {f : (Fin m → U) → U}, DT f → DT fun c => F (f c) := fun {m f} hf => by
    change DT fun c => if opair (prl (f c)) (prr (f c)) ∈ x then succ ∅ else ∅
    prove_def
  have h1 : IsFunc (lam omega F) omega omega := (isFn_lam _ (hFd (.var 0))).isFunc fun k hk => by
    rw [app_lam hk (hFd (.var 0))]
    change (if opair (prl k) (prr k) ∈ x then succ ∅ else ∅) ∈ _
    split_ifs
    · exact succ_mem_omega empty_mem_omega
    · exact empty_mem_omega
  obtain ⟨c, hc⟩ := hR _ h1
  refine ⟨sep (prod omega omega) fun z => app c (pr (pfst z) (psnd z)) = succ ∅, ?_⟩
  rw [i.map_sep (P' := fun z => app (i c) (pr (pfst z) (psnd z)) = succ ∅) fun w _ => by
    rw [← i.map_pfst, ← i.map_psnd, ← i.map_pr, ← i.map_app, ← i.map_empty, ← i.map_succ, i.eq_iff],
    i.map_prod, i.map_omega, ← hc]
  refine SetModel.ext fun z => ?_
  rw [mem_sep]
  have h2 : ∀ {z}, z ∈ prod (omega : U) omega →
      (app (lam omega F) (pr (pfst z) (psnd z)) = succ ∅ ↔ z ∈ x) := fun {z} hz => by
    obtain ⟨m, n, hm, hn, rfl⟩ := mem_prod.1 hz
    rw [pfst_opair, psnd_opair, app_lam (pr_mem hm hn) (hFd (.var 0))]
    change (if opair (prl (pr m n)) (prr (pr m n)) ∈ x then succ ∅ else ∅) = succ ∅ ↔ _
    rw [prl_pr hm hn, prr_pr hm hn]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun h' => succ_ne_empty _ h'.symm) h
  exact ⟨fun hz => ⟨hx z hz, (h2 (hx z hz)).2 hz⟩, fun ⟨hz, h⟩ => (h2 hz).1 h⟩

/-- Let `M` be a transitive submodel of `U` with the same reals, and let `t` be a set of a transitive submodel
`A` of `M` that satisfies the axiom of choice. If `t` is countable in `U`, then `M` contains the functions from `ω`
to `t` that belong to `U`: such a function is given by relations on `ω`, one of which has the order type of an
enumeration of `t` in `A`. -/
theorem cr_exists_seq (hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = i y) {t : A} {F : U}
    (hF : IsFn F omega) (hFt : ∀ n, n ∈ (omega : U) → app F n ∈ i (e t)) (ht : i (e t) ≼ᶜ omega) :
    ∃ F', F = i F' := by
  -- an enumeration of `t` in `A`, and one of its domain in `U`
  obtain ⟨ζ, b, hζ, hb, hbr, hbi⟩ := exists_ordinal_enum t
  let j := i.comp e
  have hjb : IsFn (j b) (j ζ) := j.isFn_iff.2 hb
  have hζc : j ζ ≼ᶜ omega := LeC.trans ⟨j b, hjb.isFunc fun a ha => by
      rw [show i (e t) = j t from rfl, ← hbr, j.map_ran]; exact IsFunc.app_mem hjb ha,
    fun a a' ha ha' h => by
      obtain ⟨a, ha₀, rfl⟩ := j.mem_map.1 ha
      obtain ⟨a', ha₀', rfl⟩ := j.mem_map.1 ha'
      rw [← j.map_app, ← j.map_app, j.eq_iff] at h
      rw [hbi a a' ha₀ ha₀' h]⟩ ht
  have hne : ∃ a, a ∈ j ζ := by
    have h1 := hFt ∅ empty_mem_omega
    obtain ⟨v, hv, -⟩ := j.mem_map.1 (show app F ∅ ∈ j t from h1)
    rw [← hbr] at hv
    obtain ⟨a, ha⟩ := mem_ran.1 hv
    obtain ⟨a', ha', -⟩ := hb.mem_iff.1 ha
    exact ⟨_, j.mem_iff.2 ha'⟩
  obtain ⟨s, hs, hs'⟩ := exists_surj hζc hne
  have hjζ : IsOrd (j ζ) := j.isOrd_iff.2 hζ
  -- the two relations on `ω`
  obtain ⟨r, hr⟩ := cr_exists_rel hR (x := sep (prod omega omega) fun z =>
    app s (pfst z) ∈ app s (psnd z)) fun z hz => ((mem_sep).1 hz).1
  obtain ⟨g, hg⟩ := cr_exists_rel hR (x := sep (prod omega omega) fun z =>
    app (j b) (app s (psnd z)) = app F (pfst z)) fun z hz => ((mem_sep).1 hz).1
  have hr' : ∀ m n, m ∈ (omega : U) → n ∈ (omega : U) → (opair m n ∈ i r ↔ app s m ∈ app s n) :=
    fun m n hm hn => by rw [← hr, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]; simp [hm, hn]
  have hg' : ∀ m n, m ∈ (omega : U) → n ∈ (omega : U) →
      (opair m n ∈ i g ↔ app (j b) (app s n) = app F m) :=
    fun m n hm hn => by rw [← hg, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]; simp [hm, hn]
  -- the collapse of the first one in `M`
  obtain ⟨c, hc⟩ := exists_collapse (S := (omega : M)) (R := fun y x => opair y x ∈ r) (by prove_def)
    fun B hB ⟨x, hx⟩ => by
      obtain ⟨ξ, hξ, ⟨m, hm, hmξ⟩, h2⟩ := (hjζ.mem (hs.app_mem
        (i.mem_omega_iff.2 (hB x hx)))).exists_least (P := fun ξ => ∃ m, m ∈ i B ∧ app s m = ξ)
        ⟨_, i.mem_iff.2 hx, rfl⟩
      obtain ⟨m, hm', rfl⟩ := i.mem_map.1 hm
      refine ⟨m, hm', fun y hy hym => h2 (app s (i y)) ?_ ⟨_, i.mem_iff.2 hy, rfl⟩⟩
      rw [← hmξ, ← hr' _ _ (i.mem_omega_iff.2 (hB y hy)) (i.mem_omega_iff.2 (hB m hm')), ← i.map_opair]
      exact i.mem_iff.2 hym
  have hcs : ∀ m, m ∈ (omega : M) → i (app c m) = app s (i m) := fun m hm => by
    have h1 : IsRelCollapse omega (i r) s := ⟨hs.isFn, fun n hn z => by
      constructor
      · intro hz
        obtain ⟨k, hk, rfl⟩ := hs' z (hjζ.trans hz (hs.app_mem hn))
        exact ⟨k, hk, (hr' _ _ hk hn).2 hz, rfl⟩
      · rintro ⟨k, hk, h, rfl⟩; exact (hr' _ _ hk hn).1 h⟩
    have h2 : IsRelCollapse omega (i r) (lam omega fun n => app (i c) n) := ⟨isFn_lam _, fun n hn z => by
      rw [app_lam hn]
      obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
      rw [← i.map_app, i.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨y, hy, hyn, rfl⟩ := (hc n hn' w).1 hw
        exact ⟨i y, i.mem_omega_iff.2 hy, by rw [← i.map_opair]; exact i.mem_iff.2 hyn, by
          rw [app_lam (i.mem_omega_iff.2 hy), i.map_app]⟩
      · rintro ⟨k, hk, h, rfl⟩
        obtain ⟨k, hk', rfl⟩ := i.exists_omega hk
        rw [← i.map_opair, i.mem_iff] at h
        exact ⟨_, (hc n hn' _).2 ⟨k, hk', h, rfl⟩, by rw [app_lam hk, i.map_app]⟩⟩
    have h3 := h2.app_eq h1 (i.mem_omega_iff.2 hm)
    rwa [app_lam (i.mem_omega_iff.2 hm), ← i.map_app] at h3
  -- the function in `M`
  refine ⟨sep (prod omega (e t)) fun z => ∃ m, m ∈ (omega : M) ∧ opair (pfst z) m ∈ g ∧
    psnd z = app (e b) (app c m), ?_⟩
  symm
  refine i.eq_of fun u => ?_
  rw [hF.mem_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
    obtain ⟨v, hv, hv'⟩ := i.mem_map.1 (hFt _ hn)
    refine ⟨opair n v, (mem_sep).2 ⟨opair_mem_prod.2 ⟨hn', hv⟩, ?_⟩, by rw [i.map_opair, hv']⟩
    -- the number of `F(n)`
    obtain ⟨w, hw, hw'⟩ := j.mem_map.1 (show app F (i n) ∈ j t from hFt _ hn)
    rw [← hbr] at hw
    obtain ⟨a, ha⟩ := mem_ran.1 hw
    obtain ⟨a', ha', h1⟩ := hb.mem_iff.1 ha
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    obtain ⟨m, hm, hma⟩ := hs' _ (j.mem_iff.2 ha')
    obtain ⟨m, hm', rfl⟩ := i.exists_omega hm
    have h2 : app (j b) (app s (i m)) = app F (i n) := by rw [hma, hw', j.map_app]
    refine ⟨m, hm', ?_, ?_⟩
    · rw [pfst_opair, ← i.mem_iff, i.map_opair]; exact (hg' _ _ hn hm).2 h2
    · rw [psnd_opair]; refine i.inj ?_
      rw [i.map_app, hcs m hm', ← hv']; exact h2.symm
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw, m, hm, h1, h2⟩ := (mem_sep).1 hw
    obtain ⟨n, v, hn, hv, rfl⟩ := mem_prod.1 hw
    rw [pfst_opair, ← i.mem_iff, i.map_opair] at h1
    rw [psnd_opair] at h2
    have h3 := (hg' _ _ (i.mem_omega_iff.2 hn) (i.mem_omega_iff.2 hm)).1 h1
    refine ⟨i n, i.mem_omega_iff.2 hn, ?_⟩
    rw [i.map_opair, h2, i.map_app, hcs m hm]
    exact congrArg (opair _) h3

end Seq

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V}

/-- The embedding of `N` in an extension of `V[G]`, by an embedding `j` of `V[G]` that has the ordinals of the
extension and the cover and approximation properties. -/
theorem crGround_crInner [IsZFC (classSub N)] (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (ha : HasApprox N δ) (hc : HasCover N δ) {ℙ : ForcingNotion V} (G : Generic ℙ) :
    CrGround (crInner hN G) := (crGround_inner hN hδ hω ha hc).comp (crGround_chk G)

variable (hN : IsWeakExtenderModel N δ) (G : Generic (levyCol δ))

/-- The class `N(ℝ_G)` of `V[G]`. -/
def crM [IsZFC (classSub N)] (x : G.Ext) : Prop := crAdj (crInner hN.toIsInnerModel G) (Rl G.Ext) x

variable [IsZFC (classSub N)]

/-- `N` is an inner model of `V[G]`. -/
theorem isInnerModel_crInner : IsInnerModel (crRange (crInner hN.toIsInnerModel G)) :=
  (crGround_crInner hN.toIsInnerModel hN.supercompact.isInacc.1 hN.supercompact.2.1 (theorem6_26 hN).1
    (theorem6_26 hN).2 G).isInnerModel

/-- The class `N(ℝ_G)` is a model of ZF. -/
theorem isZF_crM : IsZF (classSub (crM hN G)) := isZF_crAdj (isInnerModel_crInner hN G) _

/-- The embedding of the class `N(ℝ_G)` in `V[G]`. -/
noncomputable def crMemb : EndEmb (classSub (crM hN G)) G.Ext := classEmb fun _ _ h hy => crAdj.mem h hy

omit [Countable V] in
theorem crMemb_apply (x : classSub (crM hN G)) : crMemb hN G x = x := rfl

omit [Countable V] in
/-- The class `N(ℝ_G)` contains the reals of `V[G]`. -/
theorem crMemb_real (x : G.Ext) (hx : IsFunc x omega omega) : ∃ y, x = crMemb hN G y :=
  ⟨⟨x, (crAdj_self _ _).mem (mem_Rl.2 hx)⟩, rfl⟩

/-- The embedding of `N` in the class `N(ℝ_G)`. -/
noncomputable def crNM : EndEmb (classSub N) (classSub (crM hN G)) :=
  (crInner hN.toIsInnerModel G).factor (crMemb hN G) fun x => ⟨⟨_, crAdj_app _ _ x⟩, rfl⟩

omit [Countable V] in
theorem crNM_spec (x : classSub N) : crMemb hN G (crNM hN G x) = crInner hN.toIsInnerModel G x :=
  EndEmb.factor_spec _ _ _ x

/-- The sequences of elements of `N` that belong to `V[G]` are elements of `N(ℝ_G)`. This is (1.1) of the proof of
Theorem 6.67. -/
theorem crM_of_seq_inner {F : G.Ext} (hF : IsFn F omega)
    (hv : ∀ n, n ∈ (omega : G.Ext) → ∃ v, app F n = crInner hN.toIsInnerModel G v) : crM hN G F := by
  have := isZF_crM hN G
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact.isInacc
  obtain ⟨B, hB⟩ := crInner_bound hI G hv
  obtain ⟨γ, T, hγ, hT, hTs, hTF⟩ := cr_exists_name hδ G (a := omega) (B := (B : V))
    ⟨_, hδ.2.1, .refl _⟩ (y := F) fun n hn => hB _ (G.chkEmb.mem_omega_iff.2 hn)
  -- a cover of the values
  obtain ⟨C, hC, h1, h2⟩ := (theorem6_26 hN).2 (repl T fun w => psnd (psnd w)) (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hx
    obtain ⟨q, z, -, hz, rfl⟩ := mem_prod.1 (hT w hw)
    obtain ⟨n, v, -, hv, rfl⟩ := mem_prod.1 hz
    rw [psnd_opair, psnd_opair]
    exact hI.trans _ _ B.property hv) (SmallCard.repl (by prove_def) hTs)
  have h3 : G.chkEmb C ≼ᶜ omega := EndEmb.countable_of_sizeLt (cr_isOmega1_chk hδ G) h2
  obtain ⟨F', hF'⟩ := cr_exists_seq (e := crNM hN G) (i := crMemb hN G) (t := ⟨C, hC⟩)
    (crMemb_real hN G) hF (fun n hn => by
      rw [crNM_spec, crInner_apply]
      obtain ⟨n, hn', rfl⟩ := G.chkEmb.exists_omega hn
      obtain ⟨v, hv'⟩ := hv _ hn
      obtain ⟨q, -, h4⟩ := (hTF n v hn').2 hv'
      rw [hv', crInner_apply, G.chkEmb.mem_iff]
      exact h1 _ ((mem_repl).2 ⟨_, h4, by rw [psnd_opair, psnd_opair]⟩))
    (by rw [crNM_spec, crInner_apply]; exact h3)
  exact hF' ▸ F'.property

/-- The class `N(ℝ_G)` is closed under the `ω`-sequences of `V[G]`. -/
theorem crM_of_seq {F : G.Ext} (hF : IsFn F omega)
    (hv : ∀ n, n ∈ (omega : G.Ext) → crM hN G (app F n)) : crM hN G F := by
  have hI := isInnerModel_crInner hN G
  refine (crAdj_iff hI).2 (adjCls_Rl_of_seq hI (fun t ht h => ?_) hF fun n hn => (crAdj_iff hI).1 (hv n hn))
  exact (crAdj_iff hI).1 (crM_of_seq_inner hN G ht h)

end Main

end Woodin2019
