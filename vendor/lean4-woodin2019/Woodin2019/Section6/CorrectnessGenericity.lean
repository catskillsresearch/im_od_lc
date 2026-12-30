module

public import Woodin2019.Section6.CorrectnessEquality
public import Woodin2019.Section6.Genericity

/-!
# Symmetric extensions and the genericity property (the paragraph before Theorem 6.67)

* `cr_exists_generic_ord`: let `σ` be a set of ordinals of `V` that belongs to a generic extension of `N`, which need
  not be contained in `V`. Then `σ` belongs to `N[g]` for an `N`-generic filter `g ∈ V`.
* `text6_67_genericity`: the conclusion of Theorem 6.67(1) implies that `N` has the `δ`-genericity property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section One

variable {V W : Type u} [L.Structure V] [L.Structure W] [IsZF V] [IsZF W]

/-- The forcing notion with one condition. -/
noncomputable def crOne : ForcingNotion V where
  P := upair ∅ ∅
  R := upair (opair ∅ ∅) (opair ∅ ∅)
  isPoset := by
    have h : ∀ {q p : V}, Le (upair ∅ ∅) (upair (opair ∅ ∅) (opair ∅ ∅)) q p ↔ q = ∅ ∧ p = ∅ := fun {q p} => by
      simp only [Le, mem_upair, or_self, opair_inj]
      exact ⟨fun h => h.2.2, fun h => ⟨h.1, h.2, h⟩⟩
    exact ⟨⟨∅, by simp⟩, fun p hp => h.2 (by simpa using hp), fun p q r h1 h2 => h.2 ⟨(h.1 h1).1, (h.1 h2).2⟩⟩

theorem crOne_eq_mapF (e : EndEmb V W) : (crOne : ForcingNotion W) = e.mapF crOne := by
  have key : ∀ {P R P' R' : W} (h : IsPoset P R) (h' : IsPoset P' R'), P' = P → R' = R →
      (⟨P, R, h⟩ : ForcingNotion W) = ⟨P', R', h'⟩ := by
    rintro P R _ _ h h' rfl rfl; rfl
  exact key _ _ (by simp [crOne]) (by simp [crOne])

/-- The forcing notion with one condition adds no set. -/
theorem crOne_ext (G : Generic (crOne : ForcingNotion V)) (x : G.Ext) : ∃ y, x = G.chkEmb y := by
  obtain ⟨a, rfl⟩ := G.val_surjective x
  refine ⟨ev (upair ∅ ∅) a, ?_⟩
  have h1 : G.gen = G.chkEmb (upair ∅ ∅) := ext fun z => by
    rw [G.mem_gen, G.chkEmb.map_upair, mem_upair, or_self]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have : p = ∅ := by simpa [crOne] using G.mem_P hp
      rw [this]; rfl
    · rintro rfl
      obtain ⟨p, hp⟩ := G.exists_mem
      have : p = ∅ := by simpa [crOne] using G.mem_P hp
      exact ⟨∅, this ▸ hp, rfl⟩
  rw [G.chkEmb.map_ev, ← h1]
  exact (G.ev_gen a).symm

end One

section Ord

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V}

/-- **Sets of ordinals of generic extensions.** Let `N` be an inner model with the `δ`-cover and the `δ`-approximation
property, let `N[S]` be a generic extension of `N`, and let `V` and `N[S]` be transitive submodels of a model `U`. If
a set `σ ∈ V` of ordinals belongs to `N[S]`, then `σ` belongs to `N[g]` for an `N`-generic filter `g ∈ V` on a forcing
notion of `N`. The model `N(σ)` is a submodel of `N[S]`, and it is a generic extension of `N` by Bukovský's theorem. -/
theorem cr_exists_generic_ord (hN : IsInnerModel N) [IsZFC (classSub N)] (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover N δ) (ha : HasApprox N δ) {𝕋 : ForcingNotion (classSub N)} (S : Generic 𝕋) {U : Type u}
    [L.Structure U] [IsZF U] (j₀ : EndEmb V U) (E : EndEmb S.Ext U) (hE : ∀ x, E (S.chkEmb x) = j₀ x.1)
    (hO : ∀ a : U, IsOrd a → ∃ b, E b = a) {σ β : V} (hβ : IsOrd β) (hσ : σ ⊆ β) (hσE : ∃ y, E y = j₀ σ) :
    ∃ P R g : V, N P ∧ N R ∧ IsPoset P R ∧ IsGenericOver N P R g ∧ ∃ τ, N τ ∧ σ = ev g τ := by
  have hO' : ∀ a : U, IsOrd a → ∃ b, j₀ (hN.emb b) = a := fun a ha' => by
    obtain ⟨b, rfl⟩ := hO a ha'
    obtain ⟨c, rfl⟩ := S.exists_eq_chk_of_isOrd (E.isOrd_iff.1 ha')
    exact ⟨c, (hE c).symm⟩
  have hg := crGround_inner hN hδ hω ha hc
  have hZ : IsZF (classSub (crAdj hN.emb σ)) := isZF_crAdj hg.isInnerModel σ
  let m : EndEmb (classSub (crAdj hN.emb σ)) V := classEmb fun _ _ h hy => crAdj.mem h hy
  let n : EndEmb (classSub N) (classSub (crAdj hN.emb σ)) :=
    hN.emb.factor m fun x => ⟨⟨_, crAdj_app _ _ x⟩, rfl⟩
  have hn : ∀ x, m (n x) = x.1 := fun x => EndEmb.factor_spec _ _ _ x
  let j : EndEmb (classSub (crAdj hN.emb σ)) S.Ext := (j₀.comp m).factor E fun x => by
    obtain ⟨α, hα, h⟩ := x.2
    refine InL.exists_of_emb E hO ?_ ((j₀.inL_iff fun a ha' => (hO' a ha').imp' _ fun _ h => h).2 h)
    obtain ⟨y, hy⟩ := hσE
    exact ⟨opair (S.chkEmb (Vs α)) y, by rw [E.map_opair, hE, hy, j₀.map_opair]; rfl⟩
  have hj : ∀ x, j (n x) = S.chkEmb x := fun x => E.inj
    ((EndEmb.factor_spec _ _ _ _).trans ((congrArg j₀ (hn x)).trans (hE x).symm))
  obtain ⟨K, -⟩ := exists_generic (crOne : ForcingNotion V) (p := ∅) (by simp [crOne])
  obtain ⟨H, E₀, -, hE₀, -, -⟩ := exists_crPull (crOne_eq_mapF m) K
  have hE₁ : ∀ x, E₀ ((H.chkEmb.comp n) x) = (K.chkEmb.comp hN.emb) x := fun x =>
    (hE₀ _).trans (congrArg K.chkEmb (hn x))
  have hm : ∀ x, IsOrd (m x) → ∃ y, x = n y := fun x hx => ⟨⟨_, hN.ord _ hx⟩, m.inj (hn ⟨_, hN.ord _ hx⟩).symm⟩
  let σ' : classSub (crAdj hN.emb σ) := ⟨σ, crAdj_self _ _⟩
  have hσ' : σ' ⊆ n ⟨β, hN.ord _ hβ⟩ := m.subset_iff.1 ((congrArg (σ ⊆ ·) (hn _)).mpr hσ)
  have hβo : IsOrd (n ⟨β, hN.ord _ hβ⟩) := m.isOrd_iff.1 ((congrArg IsOrd (hn _)).mpr hβ)
  have hZH : IsZFC H.Ext := by
    refine isZFC_ext (Y := σ') hβo.1 (.of_ord hβo) (fun y hy => hβo.1 y (hσ' y hy)) (fun y => ?_) H
      ((WellOrderable.of_ord hβo).subset hσ' |>.map _)
    obtain ⟨α, hα, h⟩ := y.2
    refine ⟨n (Vs α), n.isTrans_iff.2 (isTrans_Vs hα), (cr_wellOrderable _).map n, ?_⟩
    refine (m.inL_iff fun a ha' => ⟨n ⟨a, hN.ord a ha'⟩, hn _⟩).1 ?_
    rw [m.map_opair, hn]
    exact h
  have hI : IsInnerModel (crRange (H.chkEmb.comp n)) :=
    CrGround.isInnerModel_of_comp (g := E₀) ((hg.comp (crGround_chk K)).congr hE₁)
  obtain ⟨P, R, g, hf⟩ := cr_exists_generic j hj (fun a ha' => by
    obtain ⟨b, rfl⟩ := H.exists_eq_chk_of_isOrd ha'
    obtain ⟨c, rfl⟩ := hm b (m.isOrd_iff.2 (H.chkEmb.isOrd_iff.1 ha'))
    exact ⟨c, rfl⟩) hI
  obtain ⟨P, rfl⟩ := hf.mem_P
  obtain ⟨R, rfl⟩ := hf.mem_R
  obtain ⟨τ, ⟨τ, rfl⟩, hτ⟩ := hf.exists_name (H.chkEmb σ')
  obtain ⟨g₀, hg₀⟩ := crOne_ext K (E₀ g)
  have hgm : ∀ {p}, K.chkEmb p ∈ E₀ g → p ∈ g₀ := fun h => K.chkEmb.mem_iff.1 (hg₀ ▸ h)
  have hgd : ∀ {p}, p ∈ g₀ → ∃ q : classSub N, p = q.1 ∧ (H.chkEmb.comp n) q ∈ g := fun {p} h => by
    have h1 := K.chkEmb.mem_iff.2 h
    rw [← hg₀] at h1
    obtain ⟨q, hq, hq'⟩ := E₀.mem_map.1 h1
    obtain ⟨q, -, rfl⟩ := (H.chkEmb.comp n).mem_map.1 (hf.generic.subset q hq)
    exact ⟨q, K.chkEmb.inj (hq'.trans (hE₁ q)), hq⟩
  have hgu : ∀ {q : classSub N}, (H.chkEmb.comp n) q ∈ g → q.1 ∈ g₀ := fun {q} h =>
    hgm (by rw [← show E₀ ((H.chkEmb.comp n) q) = K.chkEmb q.1 from hE₁ q]; exact E₀.mem_iff.2 h)
  have hLe : ∀ {p q : classSub N}, Le ((H.chkEmb.comp n) P) ((H.chkEmb.comp n) R) ((H.chkEmb.comp n) p)
      ((H.chkEmb.comp n) q) ↔ Le P.1 R.1 p.1 q.1 := fun {p q} =>
    (H.chkEmb.comp n).le_iff.trans hN.emb.le_iff.symm
  refine ⟨P.1, R.1, g₀, P.2, R.2, ?_, ⟨?_, ?_, ?_, ?_⟩, τ.1, τ.2, ?_⟩
  · exact hN.emb.isPoset_iff.2 ((H.chkEmb.comp n).isPoset_iff.1 hf.isPoset)
  · intro p hp
    obtain ⟨q, rfl, hq⟩ := hgd hp
    exact hN.emb.mem_iff.2 ((H.chkEmb.comp n).mem_iff.1 (hf.generic.subset _ hq))
  · intro p q hp h
    obtain ⟨p, rfl, hp₀⟩ := hgd hp
    obtain ⟨q, hq, rfl⟩ := hN.emb.mem_map.1 h.2.1
    exact hgu (hf.generic.up _ _ hp₀ (hLe.2 h))
  · intro p q hp hq
    obtain ⟨p, rfl, hp₀⟩ := hgd hp
    obtain ⟨q, rfl, hq₀⟩ := hgd hq
    obtain ⟨r, hr, h1, h2⟩ := hf.generic.dir _ _ hp₀ hq₀
    obtain ⟨r, -, rfl⟩ := (H.chkEmb.comp n).mem_map.1 (hf.generic.subset r hr)
    exact ⟨r.1, hgu hr, hLe.1 h1, hLe.1 h2⟩
  · intro D hD hDP hDd
    obtain ⟨p, hp, hpD⟩ := hf.generic.meets ((H.chkEmb.comp n) ⟨D, hD⟩) ⟨_, rfl⟩
      ((H.chkEmb.comp n).subset_iff.2 (hN.emb.subset_iff.1 hDP)) fun p hp => by
        obtain ⟨p, hp₀, rfl⟩ := (H.chkEmb.comp n).mem_map.1 hp
        obtain ⟨q, hq, h⟩ := hDd p.1 (hN.emb.mem_iff.2 hp₀)
        exact ⟨(H.chkEmb.comp n) ⟨q, hN.trans _ _ hD hq⟩, (H.chkEmb.comp n).mem_iff.2 (hN.emb.mem_iff.1 hq), hLe.2 h⟩
    obtain ⟨p, hp', rfl⟩ := (H.chkEmb.comp n).mem_map.1 hpD
    exact ⟨p.1, hgu hp, hN.emb.mem_iff.2 hp'⟩
  · refine K.chkEmb.inj ?_
    have h1 := congrArg E₀ hτ
    rw [E₀.map_ev, hE₁, hg₀] at h1
    rw [K.chkEmb.map_ev]
    exact (hE₀ σ').symm.trans h1

/-- **The conclusion of Theorem 6.67(1) implies the genericity property** (`txt:6.67-genericity`). Suppose that there
is a proper class of Woodin cardinals, that `N` is a weak extender model of `δ` is supercompact, and that
`G ⊆ Coll(ω, <δ)` is `V`-generic. If `N(ℝ_G)` is a symmetric extension of `N` for `Coll(ω, <δ)`, in the sense of
Theorem 6.67(1), then `N` has the `δ`-genericity property.

The notes state this without a proof. Let `σ ⊆ δ` be a set of size less than `δ`. The set `σ` is countable in `V[G]`,
and the reals of `V[G]` belong to `N(ℝ_G)`, so that `σ ∈ N(ℝ_G) ⊆ N[H]` for an `N`-generic filter
`H ⊆ Coll(ω, <δ)`. By `cr_exists_generic_ord`, `σ` belongs to `N[g]` for an `N`-generic filter `g ∈ V`, and
Lemma 6.53 applies. -/
theorem text6_67_genericity (_hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (G : Generic (levyCol δ))
    (h : haveI := hN.zfc
      ∃ (ℍ : ForcingNotion G.Ext) (K : Generic ℍ)
        (H : Generic (levyCol (crD hN.toIsInnerModel hN.supercompact.1))) (E : EndEmb H.Ext K.Ext),
        (∀ x, E (H.chkEmb x) = K.chkEmb (crInner hN.toIsInnerModel G x)) ∧
        E (crSymRl H) = K.chkEmb (Rl G.Ext) ∧
        ∀ z, (∃ x, crAdj (crInner hN.toIsInnerModel G) (Rl G.Ext) x ∧ z = K.chkEmb x) ↔
          ∃ y, crAdj H.chkEmb (crSymRl H) y ∧ z = E y) :
    HasGenericity N δ := by
  have := hN.zfc
  have := isZF_crM hN G
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact.isInacc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  obtain ⟨ℍ, K, S, E, h1, -, h3⟩ := h
  refine (lemma6_53 hN).2 fun σ hσ hσδ => ?_
  obtain ⟨α, hα, hσα⟩ := hσδ
  obtain ⟨β, hβ, hσβ⟩ := hδ.1.exists_bound hα hσα (F := fun x => x) hσ
  have hβo := hδ.1.1.1.mem hβ
  -- the set `σ` belongs to the class `N(ℝ_G)`
  have hM : crM hN G (G.chkEmb σ) := by
    by_cases h0 : ∃ z, z ∈ σ
    · obtain ⟨z, hz⟩ := h0
      have hω := cr_isOmega1_chk hδ G
      have hβω : G.chkEmb β ≼ᶜ omega := ((hω.2 _).1 (G.chkEmb.mem_iff.2 hβ)).2
      obtain ⟨F, hF, hF1, hF2⟩ := exists_enum_omega (G.chkEmb z) ((leC_of_subset (G.chkEmb.subset_iff.2 hσβ)).trans hβω)
      have hF1' : ∀ n, n ∈ (omega : G.Ext) → app F n ∈ G.chkEmb σ := fun n hn =>
        (hF1 n hn).elim id fun h => h ▸ G.chkEmb.mem_iff.2 hz
      have hβN : crMemb hN G (crNM hN G ⟨β, hI.ord _ hβo⟩) = G.chkEmb β := crNM_spec hN G _
      obtain ⟨F', rfl⟩ := cr_exists_seq (e := crNM hN G) (i := crMemb hN G) (crMemb_real hN G)
        (t := ⟨β, hI.ord _ hβo⟩) hF (fun n hn => by rw [hβN]; exact G.chkEmb.subset_iff.2 hσβ _ (hF1' n hn))
        (by rw [hβN]; exact hβω)
      have h2 : crMemb hN G (ran F') = G.chkEmb σ := by
        rw [EndEmb.map_ran]
        refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
        · obtain ⟨n, hn, rfl⟩ := hF.mem_ran_iff.1 hx
          exact hF1' n hn
        · obtain ⟨n, hn, h⟩ := hF2 x hx
          exact hF.mem_ran_iff.2 ⟨n, hn, h⟩
      exact h2 ▸ (ran F').2
    · have h2 : G.chkEmb σ = crMemb hN G ∅ := by
        rw [EndEmb.map_empty]
        exact eq_empty_iff.2 fun z hz => let ⟨y, hy, _⟩ := G.chkEmb.mem_map.1 hz; h0 ⟨y, hy⟩
      exact h2 ▸ (∅ : classSub (crM hN G)).2
  obtain ⟨y, -, hy⟩ := (h3 _).1 ⟨_, hM, rfl⟩
  refine cr_exists_generic_ord hI hδ.1 hδ.2.1 hc ha S (K.chkEmb.comp G.chkEmb) E h1 (fun a ha' => ?_) hβo hσβ
    ⟨y, hy.symm⟩
  obtain ⟨b, rfl⟩ := K.exists_eq_chk_of_isOrd ha'
  obtain ⟨c, rfl⟩ := crInner_ord hI G b (K.chkEmb.isOrd_iff.1 ha')
  exact ⟨_, h1 c⟩

end Ord

end Woodin2019
