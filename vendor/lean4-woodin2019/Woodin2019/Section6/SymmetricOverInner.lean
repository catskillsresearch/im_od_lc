module

public import Woodin2019.Section6.CorrectnessCover
public import Woodin2019.Section6.CorrectnessLevy
public import Woodin2019.Section6.CorrectnessProduct
public import Woodin2019.Section6.Genericity
public import Woodin2019.Section6.VopenkaCardinals
public import Woodin2019.Section6.WeakExtenderCover

/-!
# `N(ℝ_G)` is a symmetric extension of `N` (Theorem 6.67(1))

Let `N` be a weak extender model of `δ` is supercompact with the `δ`-genericity property, and let
`G ⊆ Coll(ω, <δ)` be `V`-generic.

* `crAdj e Y`: for an embedding `e : W → U` as a transitive class, the class `W(Y)` of `U`.
* `crSymRl H`: for a `W`-generic filter `H ⊆ Coll(ω, <δ)`, the set of the reals of the models `W[H↾α]`,
  `α < δ`.
* `crInner hN G`: the embedding of `N` in `V[G]`.
* `caught_crInner`: every `ω`-sequence of elements of `N` in `V[G]` belongs to an extension of `N` by a generic
  filter in `V[G]` for a forcing notion in `V_δ ∩ N`.
* `theorem6_67_1`: Theorem 6.67(1).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {W U : Type u} [L.Structure W] [L.Structure U]

/-- For an embedding `e` of `W` as a transitive class of `U` and a set `Y` of `U`, the class `W(Y)` of `U`:
the union of the classes `L(e(V_α), Y)` for the ordinals `α` of `W`. -/
def crAdj [IsZF W] [IsZF U] (e : EndEmb W U) (Y y : U) : Prop :=
  ∃ α, IsOrd α ∧ InL (opair (e (Vs α)) Y) y

/-- The reals of the symmetric extension of `W` by the `W`-generic filter `H ⊆ Coll(ω, <δ)`: the reals of
the models `W[H↾α]` with `α < δ`, as a set of `W[H]`. -/
noncomputable def crSymRl [IsZF W] {δ : W} (H : Generic (levyCol δ)) : H.Ext :=
  symR (H.chkEmb δ) (H.chkEmb (symD δ)) H.gen

end Defs

/-- A real `y` of `W[H]` belongs to `crSymRl H` if and only if it is the value of a name for the restriction of
`H` to `Coll(ω, <α)` for some `α < δ`. -/
theorem mem_crSymRl {W : Type u} [L.Structure W] [IsZF W] {δ : W} (hδ : IsOrd δ)
    {H : Generic (levyCol δ)} {y : H.Ext} : y ∈ crSymRl H ↔
      y ∈ Rl H.Ext ∧ ∃ α, α ∈ δ ∧ ∃ a, y = ev (H.gen ∩ H.chkEmb (colP α)) (H.chkEmb a) :=
  IsImg.mem_symR hδ fun _ => ⟨fun h => let ⟨p, hp, h1⟩ := H.mem_gen.1 h; ⟨p, hp, h1⟩,
    fun ⟨_, hp, h1⟩ => H.mem_gen.2 ⟨_, hp, h1⟩⟩

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- The cardinal `δ` as an element of the inner model `N`. -/
def crD (hN : IsInnerModel N) (hδ : IsOrd δ) : classSub N := ⟨δ, hN.ord _ hδ⟩

/-- The embedding of the inner model `N` in the generic extension `V[G]`. -/
noncomputable def crInner [IsZFC (classSub N)] (hN : IsInnerModel N) {ℙ : ForcingNotion V}
    (G : Generic ℙ) : EndEmb (classSub N) G.Ext := G.chkEmb.comp hN.emb

theorem crInner_apply [IsZFC (classSub N)] (hN : IsInnerModel N) {ℙ : ForcingNotion V}
    (G : Generic ℙ) (x : classSub N) : crInner hN G x = G.chkEmb (x : V) := rfl

/-- The values of a sequence `F` of elements of `N` in `V[G]` are bounded by a set of `N`. -/
theorem crInner_bound [IsZFC (classSub N)] (hN : IsInnerModel N) {ℙ : ForcingNotion V} [Countable V]
    (G : Generic ℙ) {F x : G.Ext} (h : ∀ n, n ∈ x → ∃ v, app F n = crInner hN G v) :
    ∃ B : classSub N, ∀ n, n ∈ x → app F n ∈ crInner hN G B := by
  obtain ⟨β, hβ⟩ := G.exists_eq_chk_of_isOrd (isOrd_rk (repl x (app F)))
  have hβO : IsOrd β := G.chkEmb.isOrd_iff.1 (hβ ▸ isOrd_rk _)
  refine ⟨Vs ⟨β, hN.ord _ hβO⟩, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := h n hn
  have h1 : IsOrd (⟨β, hN.ord _ hβO⟩ : classSub N) := hN.emb.isOrd_iff.1 hβO
  rw [hv, (crInner hN G).mem_iff, mem_Vs h1, ← (crInner hN G).mem_iff, (crInner hN G).map_rk, ← hv]
  exact hβ ▸ rk_mem ((mem_repl).2 ⟨n, hn, rfl⟩)

/-- **The `ω`-sequences of elements of `N` in `V[G]`.** Every `ω`-sequence of elements of `N` that belongs to
`V[G]` is an element of an extension of `N` by a filter of `V[G]` that is `N`-generic for a forcing notion in
`V_δ ∩ N`. -/
theorem caught_crInner [Countable V] [IsZFC (classSub N)] (hN : IsInnerModel N) (hδ : IsInacc δ)
    (hc : HasCover N δ) (hg : HasGenericity N δ) (G : Generic (levyCol δ)) :
    (crInner hN G).Caught (crD hN hδ.1.1.1) := by
  intro F hF hv
  have hδO := hδ.1.1.1
  let i := hN.emb
  let j := G.chkEmb
  obtain ⟨B, hB⟩ := crInner_bound hN G hv
  -- a name of size less than `δ` for `F`
  obtain ⟨γ, T, hγ, hT, hTs, hTF⟩ := cr_exists_name hδ G (a := omega) (B := (B : V))
    ⟨_, hδ.2.1, .refl _⟩ (y := F) fun n hn => hB _ (G.chkEmb.mem_omega_iff.2 hn)
  let γ₀ : classSub N := ⟨γ, hN.ord _ (hδO.mem hγ)⟩
  have hTN : ∀ x, x ∈ T → N x := fun x hx => by
    have h1 : prod (colP γ) (prod omega (B : V)) = i (prod (colP γ₀) (prod omega B)) := by
      rw [i.map_prod, i.map_prod, i.map_omega, i.map_colP]; rfl
    exact hN.trans _ _ (Subtype.property _) (h1 ▸ hT x hx)
  obtain ⟨P, R, g, hP, hR, hPR, hPδ, hgen, τ, hτ, hTτ⟩ :=
    (lemma6_52 hN hδ.1 hδ.2.1).1 ⟨hc, hg⟩ T hTN hTs
  let D : GenData N P R g := ⟨hN, hP, hR, hPR, hgen⟩
  -- the copy of the forcing notion on an ordinal `ζ < δ`
  obtain ⟨ζ, f, hζ, hf, hbij, hζδ⟩ := hN.exists_enum hP
  replace hζδ := hζδ δ hδ.1.isCard hPδ
  let ζ₀ : classSub N := ⟨ζ, hN.ord _ hζ⟩
  let f₀ : classSub N := ⟨f, hf⟩
  have hf₀ : IsFunc f₀ ζ₀ D.notion.P := i.isFunc_iff.1 hbij.1.1
  have hs₀ : ∀ p, p ∈ D.notion.P → ∃ x, x ∈ ζ₀ ∧ app f₀ x = p := fun p hp => by
    obtain ⟨x, hx, h1⟩ := hbij.2 p (i.mem_iff.2 hp)
    exact ⟨⟨x, hN.trans _ _ (hN.ord _ hζ) hx⟩, coe_mem_coe.1 hx, i.inj ((i.map_app _ _).trans h1)⟩
  obtain ⟨k₀, hk₀⟩ := exists_crCopy (hb := hf₀) (hs := hs₀) D.filter
  let g₀ : V := sep ζ fun x => app f x ∈ g
  have hg₀ : IsImg i k₀ g₀ := fun u => by
    rw [show u ∈ g₀ ↔ _ from mem_sep]
    constructor
    · rintro ⟨hu, h1⟩
      refine ⟨⟨u, hN.trans _ _ (hN.ord _ hζ) hu⟩, (hk₀ _).2 ⟨coe_mem_coe.1 hu, ?_⟩, rfl⟩
      exact (congrArg (· ∈ g) (i.map_app f₀ ⟨u, _⟩)).mpr h1
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := (hk₀ _).1 hq
      exact ⟨coe_mem_coe.2 h1, (congrArg (· ∈ g) (i.map_app f₀ q)).mp h2⟩
  -- the restriction of `G` to `Coll(ω, <γ)`
  obtain ⟨h, hh⟩ := G.exists_restrict_levyCol hδO hγ
  let h' : G.Ext := G.gen ∩ j (colP γ)
  have hh' : IsImg j h h' := fun u => by
    rw [mem_inter, G.mem_gen]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h3⟩; exact ⟨q, (hh q).2 ⟨hq, j.mem_iff.1 h3⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, ((hh q).1 hq).1, rfl⟩, j.mem_iff.2 ((hh q).1 hq).2⟩
  obtain ⟨K, hK⟩ := cr_exists_prod (ℂ := levyCol γ₀) (ℂ' := levyCol γ) hg₀
    (i.map_colP γ₀).symm (i.map_colR γ₀).symm hh'
  refine ⟨_, ?_, K, _, hK, ?_⟩
  · have hδ₀ := isInacc_classSub hN (crD hN hδO) hδ
    have h1 := hδ₀.1.1
    exact prod_mem_Vs h1 (ord_mem_Vs h1 (coe_mem_coe.1 hζδ))
      (colP_mem_Vs h1 hδ₀.2.1 (coe_mem_coe.1 hγ))
  -- `F` is computed from `g₀ × h'`
  suffices h : ∃ a, F = hK.emb a by
    obtain ⟨a, rfl⟩ := h
    obtain ⟨a, rfl⟩ := K.val_surjective a
    exact ⟨a, hK.emb_val a⟩
  let E := hK.emb
  have hE : ∀ x, E (K.chkEmb x) = j (x : V) := hK.emb_chk
  have hgen' : E K.gen = prod (j g₀) h' := hK.emb_gen
  obtain ⟨p₀, hp₀⟩ := k₀.exists_mem
  obtain ⟨q₀, hq₀⟩ := h.exists_mem
  have hp₀' : j p₀ ∈ j g₀ := j.mem_iff.2 ((hg₀ _).2 ⟨p₀, hp₀, rfl⟩)
  have hq₀' : j q₀ ∈ h' := (hh' _).2 ⟨q₀, hq₀, rfl⟩
  have h1 : E (ran K.gen) = h' := by
    rw [E.map_ran, hgen']
    exact SetModel.ext fun z => mem_ran.trans
      ⟨fun ⟨a, h⟩ => (opair_mem_prod.1 h).2, fun h => ⟨_, opair_mem_prod.2 ⟨hp₀', h⟩⟩⟩
  have h2 : E (dom K.gen) = j g₀ := by
    rw [E.map_dom, hgen']
    exact SetModel.ext fun z => mem_dom.trans
      ⟨fun ⟨a, h⟩ => (opair_mem_prod.1 h).1, fun h => ⟨_, opair_mem_prod.2 ⟨h, hq₀'⟩⟩⟩
  have h3 : E (repl (dom K.gen) (app (K.chkEmb f₀))) = j g := by
    rw [E.map_repl (F' := app (j f)) fun w _ => by rw [E.map_app, hE], h2]
    refine SetModel.ext fun z => (mem_repl).trans ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, hx', rfl⟩ := j.mem_map.1 hx
      rw [← j.map_app]
      exact j.mem_iff.2 ((mem_sep).1 hx').2
    · obtain ⟨p, hp, rfl⟩ := j.mem_map.1 hz
      obtain ⟨x, hx, rfl⟩ := hbij.2 p (hgen.subset _ hp)
      exact ⟨j x, j.mem_iff.2 ((mem_sep).2 ⟨hx, hp⟩), j.map_app _ _⟩
  have h4 : E (ev (repl (dom K.gen) (app (K.chkEmb f₀))) (K.chkEmb ⟨τ, hτ⟩)) = j T := by
    rw [E.map_ev, h3, hE, hTτ, j.map_ev]
  generalize ev (repl (dom K.gen) (app (K.chkEmb f₀))) (K.chkEmb ⟨τ, hτ⟩) = T' at h4
  refine ⟨sep (K.chkEmb (prod omega B)) fun w => ∃ q, q ∈ ran K.gen ∧ opair q w ∈ T', ?_⟩
  symm
  refine E.eq_of fun u => ?_
  have h5 : ∀ n v, n ∈ (omega : V) → ((∃ q, q ∈ h' ∧ opair q (opair (j n) (j v)) ∈ j T) ↔
      app F (j n) = j v) := fun n v hn => by
    rw [← hTF n v hn]
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨q, hq', rfl⟩ := (hh' _).1 hq
      rw [← j.map_opair, ← j.map_opair, j.mem_iff] at h
      exact ⟨q, ((hh q).1 hq').1, h⟩
    · rintro ⟨q, hq, h⟩
      refine ⟨j q, (hh' _).2 ⟨q, (hh q).2 ⟨hq, (opair_mem_prod.1 (hT _ h)).1⟩, rfl⟩, ?_⟩
      rwa [← j.map_opair, ← j.map_opair, j.mem_iff]
  have h6 : ∀ w, (∃ q, q ∈ ran K.gen ∧ opair q w ∈ T') ↔ ∃ q, q ∈ h' ∧ opair q (E w) ∈ j T :=
    fun w => by
      rw [← h1, ← h4, E.exists_mem]
      simp only [← E.map_opair, E.mem_iff]
  rw [hF.mem_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨v, hv'⟩ := hv n hn
    have hvB := hB n hn
    obtain ⟨n, hn', rfl⟩ := (crInner hN G).exists_omega hn
    rw [hv', (crInner hN G).mem_iff] at hvB
    refine ⟨K.chkEmb (opair n v), (mem_sep).2 ⟨K.chkEmb.mem_iff.2 (opair_mem_prod.2 ⟨hn', hvB⟩),
      (h6 _).2 ?_⟩, ?_⟩
    · rw [K.chkEmb.map_opair, E.map_opair, hE, hE]
      exact (h5 _ _ (i.mem_omega_iff.2 hn')).2 hv'
    · rw [K.chkEmb.map_opair, E.map_opair, hE, hE, hv']; rfl
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw1, hw2⟩ := (mem_sep).1 hw
    obtain ⟨w, hw3, rfl⟩ := K.chkEmb.mem_map.1 hw1
    obtain ⟨n, v, hn, hv', rfl⟩ := mem_prod.1 hw3
    have h7 := (h6 _).1 hw2
    rw [K.chkEmb.map_opair, E.map_opair, hE, hE] at h7
    refine ⟨j n, (crInner hN G).mem_omega_iff.2 hn, ?_⟩
    rw [K.chkEmb.map_opair, E.map_opair, hE, hE]
    exact congrArg (opair _) ((h5 _ _ (i.mem_omega_iff.2 hn)).1 h7).symm

/-- The class `W(Y)` is carried to the class `W(j(Y))` by an embedding `j` that preserves the ordinals. -/
theorem crAdj_map {A B C : Type u} [L.Structure A] [L.Structure B] [L.Structure C] [IsZF A] [IsZF B]
    [IsZF C] {e : EndEmb A B} {j : EndEmb B C} {e' : EndEmb A C} (h : ∀ x, e' x = j (e x))
    (hO : ∀ a : C, IsOrd a → ∃ b, j b = a) {Y : B} {z : C} :
    crAdj e' (j Y) z ↔ ∃ x, crAdj e Y x ∧ z = j x := by
  constructor
  · rintro ⟨α, hα, h1⟩
    rw [h, ← j.map_opair] at h1
    obtain ⟨x, rfl⟩ := j.exists_of_inL hO h1
    exact ⟨x, ⟨α, hα, (j.inL_iff hO).1 h1⟩, rfl⟩
  · rintro ⟨x, ⟨α, hα, h1⟩, rfl⟩
    refine ⟨α, hα, ?_⟩
    rw [h, ← j.map_opair]
    exact (j.inL_iff hO).2 h1

/-- The ordinals of `V[G]` belong to `N`. -/
theorem crInner_ord [IsZFC (classSub N)] (hN : IsInnerModel N) {ℙ : ForcingNotion V}
    (G : Generic ℙ) (a : G.Ext) (ha : IsOrd a) : ∃ b, a = crInner hN G b := by
  obtain ⟨b, rfl⟩ := G.exists_eq_chk_of_isOrd ha
  exact ⟨⟨b, hN.ord _ (G.chkEmb.isOrd_iff.1 ha)⟩, rfl⟩

/-- **Theorem 6.67(1)** (`thm:6.67(1)`). Suppose that there is a proper class of Woodin cardinals, that `N` is
a weak extender model of `δ` is supercompact and that `N` has the `δ`-genericity property. Suppose that
`G ⊆ Coll(ω, <δ)` is `V`-generic. Then in `V[G]`, `N(ℝ_G)` is a symmetric extension of `N` for
`Coll(ω, <δ)`, where `ℝ_G = ℝ^{V[G]}`.

The conclusion says the following. In a generic extension `V[G][K]` of `V[G]` there is an `N`-generic filter
`H ⊆ Coll(ω, <δ)`, with `N[H] ⊆ V[G][K]` by the embedding `E`, such that `ℝ_G` is the set `crSymRl H` of the
reals of the models `N[H↾α]`, `α < δ`. The class `N(ℝ_G)` is therefore the class `N(ℝ*)` of `N[H]` for
`ℝ* = crSymRl H`, the symmetric extension of `N` given by `H`. The proof does not use the Woodin cardinals. -/
theorem theorem6_67_1 [Countable V] (_hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ)
    (hg : HasGenericity N δ) (G : Generic (levyCol δ)) : haveI := hN.zfc
    ∃ (ℍ : ForcingNotion G.Ext) (K : Generic ℍ)
      (H : Generic (levyCol (crD hN.toIsInnerModel hN.supercompact.1))) (E : EndEmb H.Ext K.Ext),
      (∀ x, E (H.chkEmb x) = K.chkEmb (crInner hN.toIsInnerModel G x)) ∧
      E (crSymRl H) = K.chkEmb (Rl G.Ext) ∧
      ∀ z, (∃ x, crAdj (crInner hN.toIsInnerModel G) (Rl G.Ext) x ∧ z = K.chkEmb x) ↔
        ∃ y, crAdj H.chkEmb (crSymRl H) y ∧ z = E y := by
  have := hN.zfc
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact.isInacc
  have hδ₀ := isInacc_classSub hI (crD hI hδ.1.1.1) hδ
  have hc := caught_crInner hI hδ (theorem6_26 hN).2 hg G
  obtain ⟨ℍ, K, H, E, -, hE, h1, h2⟩ := hc.exists_symmetric hδ₀ (cr_isOmega1_chk hδ G)
    (crInner_ord hI G) (empty_mem_colP _)
  -- the values of a real belong to `N`
  have hval : ∀ {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb (classSub N) U) {r : U},
      IsFunc r omega omega → ∀ n, n ∈ (omega : U) → ∃ v, app r n = e v := fun e r hr n hn =>
    let ⟨v, _, h⟩ := e.exists_omega (hr.app_mem hn); ⟨v, h⟩
  have h3 : E (crSymRl H) = K.chkEmb (Rl G.Ext) := by
    refine E.eq_of fun u => ⟨fun hu => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := K.chkEmb.mem_map.1 hu
      obtain ⟨y, hy⟩ := h1 r (mem_Rl.1 hr).isFn (hval _ (mem_Rl.1 hr))
      have hyR : y ∈ Rl H.Ext := E.mem_Rl_iff.1 (hy ▸ K.chkEmb.mem_Rl_iff.2 hr)
      refine ⟨y, (mem_crSymRl hδ₀.1.1.1).2 ⟨hyR, ?_⟩, hy.symm⟩
      have hyF := mem_Rl.1 hyR
      obtain ⟨γ, T, hγ, hT, -, hTF⟩ := cr_exists_name hδ₀ H (a := omega) (B := omega)
        ⟨_, hδ₀.2.1, .refl _⟩ (y := y) fun n hn => by
          rw [H.chkEmb.map_omega]; exact hyF.app_mem (H.chkEmb.mem_omega_iff.2 hn)
      refine ⟨γ, hγ, selN (repl T fun w => opair (psnd w) (pfst w)), ?_⟩
      rw [H.chkEmb.map_selN]
      refine SetModel.ext fun u => ?_
      rw [mem_ev_selN, hyF.mem_iff]
      constructor
      · rintro ⟨n, hn, rfl⟩
        obtain ⟨n, hn', rfl⟩ := H.chkEmb.exists_omega hn
        obtain ⟨v, hv⟩ := hval H.chkEmb hyF _ hn
        obtain ⟨q, hq, h4⟩ := (hTF n v hn').2 hv
        refine ⟨H.chkEmb q, mem_inter.2 ⟨H.chk_mem_gen.2 hq,
          H.chkEmb.mem_iff.2 (opair_mem_prod.1 (hT _ h4)).1⟩, ?_⟩
        rw [hv, ← H.chkEmb.map_opair, ← H.chkEmb.map_opair, H.chkEmb.mem_iff]
        exact (mem_repl).2 ⟨_, h4, by simp⟩
      · rintro ⟨p, hp, h4⟩
        obtain ⟨q, hq, rfl⟩ := H.mem_gen.1 (mem_inter.1 hp).1
        obtain ⟨u, q', h5, rfl, h6⟩ := H.chkEmb.opair_mem.1 h4
        obtain rfl := H.chkEmb.inj h6
        obtain ⟨w, hw, h7⟩ := (mem_repl).1 h5
        obtain ⟨q', z, -, hz, rfl⟩ := mem_prod.1 (hT w hw)
        obtain ⟨n, v, hn, hv, rfl⟩ := mem_prod.1 hz
        rw [pfst_opair, psnd_opair] at h7
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h7
        exact ⟨_, H.chkEmb.mem_omega_iff.2 hn, by
          rw [(hTF n v hn).1 ⟨_, hq, hw⟩, H.chkEmb.map_opair]⟩
    · rintro ⟨y, hy, rfl⟩
      have hyR := ((mem_crSymRl hδ₀.1.1.1).1 hy).1
      obtain ⟨r, hr⟩ := h2 y (mem_Rl.1 hyR).isFn (hval _ (mem_Rl.1 hyR))
      rw [hr]
      exact K.chkEmb.mem_iff.2 (K.chkEmb.mem_Rl_iff.1 (hr ▸ E.mem_Rl_iff.2 hyR))
  refine ⟨ℍ, K, H, E, hE, h3, fun z => ?_⟩
  have hO : ∀ a : K.Ext, IsOrd a → ∃ b, K.chkEmb b = a := fun a ha =>
    let ⟨b, hb⟩ := K.exists_eq_chk_of_isOrd ha; ⟨b, hb⟩
  rw [← crAdj_map (e' := K.chkEmb.comp (crInner hI G)) (fun _ => rfl) hO, ← h3,
    ← crAdj_map (e' := K.chkEmb.comp (crInner hI G)) (fun x => (hE x).symm) fun a ha => ?_]
  obtain ⟨b, rfl⟩ := hO a ha
  obtain ⟨c, rfl⟩ := crInner_ord hI G b (K.chkEmb.isOrd_iff.1 ha)
  exact ⟨_, hE c⟩

end Woodin2019
