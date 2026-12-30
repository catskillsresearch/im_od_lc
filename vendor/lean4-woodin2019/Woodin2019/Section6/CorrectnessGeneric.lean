module

public import Woodin2019.Section6.Bukovsky
public import SetModel.SetTheory.InnerMeasures
public import Woodin2019.Section6.CorrectnessInner
public import Woodin2019.Section6.CorrectnessExtension

/-!
# The model `N(ℝ_G)[H]` is a generic extension of `N`

Let `A` be a model of ZFC, let `M` be a model of ZF with `A ⊆ M ⊆ A[S]` for an `A`-generic filter `S`, and let
`W = M[H]` be a generic extension of `M` that satisfies the axiom of choice. Then `A` has the uniform `λ`-cover property
in `W` for large successor cardinals `λ` (`cr_exists_uniformCover`): the possible values of a name of `M` for a function
are given by a set of `A[S]`, which `A` covers. By Bukovský's theorem (Theorem 6.5), `W` is a generic extension of `A`
(`cr_exists_generic`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {A M : Type u} [L.Structure A] [L.Structure M] [IsZFC A] [IsZF M] [Countable A] [Countable M]
  {n : EndEmb A M} {𝕋 : ForcingNotion A} {S : Generic 𝕋} {ℂ : ForcingNotion M} {H : Generic ℂ} [IsZFC H.Ext]

omit [Countable A] in
/-- **The uniform cover property in the extension `W = M[H]`.** -/
theorem cr_exists_uniformCover (j : EndEmb M S.Ext) (hj : ∀ x, j (n x) = S.chkEmb x)
    (hO : ∀ a : H.Ext, IsOrd a → ∃ b, a = H.chkEmb (n b)) :
    ∃ l : A, IsOrd l ∧ ∀ μ : H.Ext, IsOrd μ → omega ⊆ μ → H.chkEmb (n l) ⊆ μ →
      HasUniformCover (crRange (H.chkEmb.comp n)) (cardSucc μ) := by
  classical
  let k : EndEmb A H.Ext := H.chkEmb.comp n
  have hk : ∀ x, k x = H.chkEmb (n x) := fun _ => rfl
  -- a cardinal of `A` above the sizes of the two forcing notions
  obtain ⟨β, hβ, hβC, -⟩ := exists_card (j ℂ.P)
  obtain ⟨β₀, rfl⟩ := S.exists_eq_chk_of_isOrd hβ.1
  obtain ⟨l, hl, hTl, β₁, hβ₁, hβl⟩ := exists_smallCard_above 𝕋.P β₀
  have hcc : IsCC 𝕋.P 𝕋.R l := fun X hX => SizeLt.mono (leC_of_subset hX.1) hTl
  have hCl : SizeLt (j ℂ.P) (S.chkEmb l) :=
    ⟨S.chkEmb β₁, S.chkEmb.mem_iff.2 hβ₁, hβC.trans (S.chkEmb.leC hβl)⟩
  refine ⟨l, hl.isOrd, fun μ hμ hωμ hlμ θ F hθ hF hv => ?_⟩
  have hl' := (cardSucc_spec (leC_of_subset hωμ)).1
  set L := cardSucc μ with hL
  have hμL : μ ∈ L := mem_cardSucc_self hμ hωμ
  obtain ⟨θ₀, rfl⟩ := hO θ hθ
  obtain ⟨μ₀, rfl⟩ := hO μ hμ
  -- a set that contains the values
  obtain ⟨B, hB⟩ := cr_exists_superset (e := k) (X := sUnion (ran F)) hO fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.1 hx
    obtain ⟨α, hα, rfl⟩ := hF.mem_ran_iff.1 hy
    exact (hv α hα).1 x hxy
  have hB : ∀ α, α ∈ k θ₀ → app F α ⊆ k B := fun α hα x hx =>
    hB x (mem_sUnion.2 ⟨_, hF.mem_ran_iff.2 ⟨α, hα, rfl⟩, hx⟩)
  -- enumerations of the values
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun α g => ∀ y, y ∈ app F α → ∃ η, η ∈ k μ₀ ∧ app g η = y) (k θ₀)
    fun α hα => by
      obtain ⟨γ, hγ, h1⟩ := (hv α hα).2
      have h2 : app F α ≼ᶜ k μ₀ := h1.trans (((cardSucc_spec (leC_of_subset hωμ)).2 γ).1 hγ).2
      obtain ⟨i, hi, hi'⟩ := h2
      obtain ⟨g, -, hg⟩ := exists_fn (R := fun η y => ∀ y', y' ∈ app F α → app i y' = η → y' = y) (k μ₀)
        fun η _ => by
          by_cases h3 : ∃ y, y ∈ app F α ∧ app i y = η
          · obtain ⟨y, hy, rfl⟩ := h3
            exact ⟨y, fun y' hy' h4 => hi' _ _ hy' hy h4⟩
          · exact ⟨∅, fun y' hy' h4 => (h3 ⟨y', hy', h4⟩).elim⟩
      exact ⟨g, fun y hy => ⟨_, hi.app_mem hy, (hg _ (hi.app_mem hy) y hy rfl).symm⟩⟩
  let f : H.Ext := sep (prod (prod (k θ₀) (k μ₀)) (k B)) fun z =>
    psnd z ∈ app F (pfst (pfst z)) ∧ app (app E (pfst (pfst z))) (psnd (pfst z)) = psnd z
  have hf : ∀ {α η y}, opair (opair α η) y ∈ f ↔ ((α ∈ k θ₀ ∧ η ∈ k μ₀) ∧ y ∈ k B) ∧ y ∈ app F α ∧
      app (app E α) η = y := fun {α η y} => by
    rw [show opair (opair α η) y ∈ f ↔ _ from mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]
  obtain ⟨τ, hτ⟩ := H.val_surjective f
  have hU : UP.{u} fun _ (c : Fin 1 → _) => ∀ x y y', opair x y ∈ c 0 → opair x y' ∈ c 0 → y = y' := by
    prove_up
  obtain ⟨c₀, hc₀, hs⟩ := hU.exists_forced H ![τ] (by
    change ∀ x y y', opair x y ∈ H.val τ → opair x y' ∈ H.val τ → y = y'
    rw [hτ]
    intro x y y' h1 h2
    obtain ⟨z, w, hz, -, h3⟩ := mem_prod.1 ((mem_sep).1 h1).1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
    obtain ⟨α, η, -, -, rfl⟩ := mem_prod.1 hz
    exact (hf.1 h1).2.2.symm.trans (hf.1 h2).2.2)
  -- the possible values, as a set of `M`
  let p : M := sep (prod (prod ℂ.P (n (prod θ₀ μ₀))) (n B)) fun z =>
    Le ℂ.P ℂ.R (pfst (pfst z)) c₀ ∧ CrFT ℂ τ (pfst (pfst z)) (chk (psnd (pfst z))) (psnd z)
  have hp : ∀ {c x b}, opair (opair c x) b ∈ p ↔ ((c ∈ ℂ.P ∧ x ∈ n (prod θ₀ μ₀)) ∧ b ∈ n B) ∧
      Le ℂ.P ℂ.R c c₀ ∧ CrFT ℂ τ c (chk x) b := fun {c x b} => by
    rw [show opair (opair c x) b ∈ p ↔ _ from mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]
  have hp1 : ∀ {c x b b'}, opair (opair c x) b ∈ p → opair (opair c x) b' ∈ p → b = b' :=
    fun {c x b b'} h1 h2 => by
      obtain ⟨-, h3, -, h4⟩ := hp.1 h1
      obtain ⟨-, -, -, h5⟩ := hp.1 h2
      obtain ⟨K, hK⟩ := exists_generic ℂ h3.1
      exact K.chkEmb.eq_iff.1 (hs K (K.up hK h3) _ _ _ (h4 K hK) (h5 K hK))
  -- the possible values in `A[S]`
  let Φ : S.Ext := lam (S.chkEmb (prod θ₀ μ₀)) fun x => sep (S.chkEmb B) fun b =>
    ∃ c, c ∈ j ℂ.P ∧ opair (opair c x) b ∈ j p
  have hΦ : ∀ x, x ∈ prod θ₀ μ₀ → ∀ b, b ∈ app Φ (S.chkEmb x) ↔ b ∈ S.chkEmb B ∧
      ∃ c, c ∈ j ℂ.P ∧ opair (opair c (S.chkEmb x)) b ∈ j p := fun x hx b => by
    simp only [Φ]; rw [app_lam (S.chkEmb.mem_iff.2 hx), mem_sep]
  obtain ⟨J, hJ, hJ'⟩ := hcc.exists_uniform_cover (G := S) hl (F := Φ) (θ := prod θ₀ μ₀) (B := B) fun x hx => by
    refine ⟨fun b hb => ((hΦ x hx b).1 hb).1, SizeLt.mono (leC_of_subset fun b hb => ?_)
      (SizeLt.repl (F := fun c => sUnion (sep (S.chkEmb B) fun b => opair (opair c (S.chkEmb x)) b ∈ j p))
        (S.chkEmb.isOrd_iff.2 hl.isOrd) hCl)⟩
    obtain ⟨hbB, c, hc, hcb⟩ := (hΦ x hx b).1 hb
    refine (mem_repl).2 ⟨c, hc, ?_⟩
    have h1 : sep (S.chkEmb B) (fun b => opair (opair c (S.chkEmb x)) b ∈ j p) = upair b b :=
      SetModel.ext fun b' => by
        rw [mem_sep, mem_upair, or_self]
        refine ⟨fun ⟨h, h2⟩ => ?_, fun h => h ▸ ⟨hbB, hcb⟩⟩
        obtain ⟨c, -, rfl⟩ := j.mem_map.1 hc
        rw [← hj] at h2 hcb
        obtain ⟨b, -, rfl⟩ := j.mem_map.1 (show b ∈ j (n B) by rw [hj]; exact hbB)
        obtain ⟨b', -, rfl⟩ := j.mem_map.1 (show b' ∈ j (n B) by rw [hj]; exact h)
        rw [← j.map_opair, ← j.map_opair, j.mem_iff] at h2 hcb
        rw [hp1 h2 hcb]
    rw [h1]
    exact SetModel.ext fun z => by rw [mem_sUnion]; exact ⟨fun hz => ⟨b, mem_upair.2 (.inl rfl), hz⟩,
      fun ⟨w, hw, hz⟩ => by rw [mem_upair, or_self] at hw; exact hw ▸ hz⟩
  -- the cover
  let Z : A := lam θ₀ fun α => bigU μ₀ fun η => app J (opair α η)
  have hZ : IsFn Z θ₀ := isFn_lam _
  have hZ' : ∀ α, α ∈ θ₀ → app (k Z) (k α) = bigU (k μ₀) fun η => app (k J) (opair (k α) η) := fun α hα => by
    rw [← k.map_app, show app Z α = _ from app_lam hα]
    exact k.map_bigU fun η _ => by rw [k.map_app, k.map_opair]
  refine ⟨k Z, ⟨Z, rfl⟩, k.isFn_iff.2 hZ, fun α hα => ?_⟩
  have hα₁ := hα
  obtain ⟨α, hα₀, rfl⟩ := k.mem_map.1 hα
  rw [hZ' α hα₀]
  refine ⟨fun y hy => ?_, sizeLt_bigU hl'.1.isCard hl'.2.1 (by rw [cof_eq_of_isReg hl'.1]; exact
    ⟨_, hμL, .refl _⟩) (by prove_def) fun η hη => ?_⟩
  · obtain ⟨η, hη, hηy⟩ := hE _ hα₁ y hy
    have hyB := hB _ hα₁ y hy
    have h1 : opair (opair (k α) η) y ∈ H.val τ := hτ ▸ hf.2 ⟨⟨⟨hα₁, hη⟩, hyB⟩, hy, hηy⟩
    obtain ⟨η, hη₀, rfl⟩ := k.mem_map.1 hη
    obtain ⟨y, hy₀, rfl⟩ := k.mem_map.1 hyB
    have hx := opair_mem_prod.2 ⟨hα₀, hη₀⟩
    have hU' : UP.{u} fun _ (c : Fin 3 → _) => opair (c 0) (c 1) ∈ c 2 := by prove_up
    rw [← k.map_opair] at h1
    obtain ⟨c₁, hc₁, h2⟩ := hU'.exists_forced H ![chk (n (opair α η)), chk (n y), τ] h1
    obtain ⟨c, hc, h3, h4⟩ := H.dir hc₀ hc₁
    have h5 : opair (opair c (n (opair α η))) (n y) ∈ p :=
      hp.2 ⟨⟨⟨H.mem_P hc, n.mem_iff.2 hx⟩, n.mem_iff.2 hy₀⟩, h3, H.mem_P hc, fun K hK => h2 K (K.up hK h4)⟩
    have h6 : S.chkEmb y ∈ app Φ (S.chkEmb (opair α η)) := (hΦ _ hx _).2 ⟨S.chkEmb.mem_iff.2 hy₀, j c,
      j.mem_iff.2 (H.mem_P hc), by rw [← hj, ← hj, ← j.map_opair, ← j.map_opair]; exact j.mem_iff.2 h5⟩
    refine (mem_bigU).2 ⟨k η, hη, ?_⟩
    rw [← k.map_opair, ← k.map_app]
    exact k.mem_iff.2 (S.chkEmb.mem_iff.1 ((hJ' _ hx).2.2 _ h6))
  · obtain ⟨η, hη₀, rfl⟩ := k.mem_map.1 hη
    obtain ⟨γ, hγ, h1⟩ := (hJ' _ (opair_mem_prod.2 ⟨hα₀, hη₀⟩)).2.1
    rw [← k.map_opair, ← k.map_app]
    exact ⟨k γ, hl'.1.1.1.trans (hlμ _ (k.mem_iff.2 hγ)) hμL, k.leC h1⟩

omit [Countable A] in
/-- **The extension `W = M[H]` is a generic extension of `A`**, by Bukovský's theorem. The model `A` is given as the
inner model of `W` that is the range of the embedding. -/
theorem cr_exists_generic (j : EndEmb M S.Ext) (hj : ∀ x, j (n x) = S.chkEmb x)
    (hO : ∀ a : H.Ext, IsOrd a → ∃ b, a = H.chkEmb (n b)) (hI : IsInnerModel (crRange (H.chkEmb.comp n))) :
    ∃ P R g, IsForcingExt (crRange (H.chkEmb.comp n)) P R g := by
  obtain ⟨l, hl, h⟩ := cr_exists_uniformCover (H := H) j hj hO
  have hl' : IsOrd (H.chkEmb (n l)) := H.chkEmb.isOrd_iff.2 (n.isOrd_iff.2 hl)
  have hω : omega ⊆ H.chkEmb (n l) ∪ omega := fun z hz => mem_union.2 (.inr hz)
  have h1 := (cardSucc_spec (leC_of_subset hω)).1
  obtain ⟨P, R, g, h2, -⟩ := (theorem6_5 hI h1.1 h1.2.1).1 (h _ (hl'.union isOrd_omega) hω
    fun z hz => mem_union.2 (.inl hz))
  exact ⟨P, R, g, h2⟩

end Woodin2019
