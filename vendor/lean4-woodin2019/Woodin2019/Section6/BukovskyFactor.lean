module

public import Woodin2019.Section6.ChainCondition
public import Woodin2019.Section6.ClassMaps
public import Woodin2019.Section1.ConstructibleHOD
public import SetModel.SetTheory.Mostowski

/-!
# Intermediate models

* `exists_ord_code`: every set `x` has a set `A` of ordinals that codes it over `N`: every inner model
  that contains `N` and `A` contains `x`.
* `isInnerModel_inL_ords`: the class `L[A]` is an inner model, for a set `A` of ordinals;
  `IsInnerModel.of_inL`: it is included in every inner model that contains `A`.
* `exists_ord_code_inL`: every set belongs to `L[A]` for a set `A` of ordinals.
* `exists_ord_code_subset`: a set `A` of ordinals that codes a subset `G` of a set of `N`, such that `N[A] = N[G]`.
* `GenData.hasUniformCover_extCls`: if `N` has the uniform `δ`-cover property, then every generic
  extension `N[H]` has the uniform `δ`-cover property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop}

/-- Every set `x` is coded over `N` by a set `A` of ordinals: every inner model that contains `N` and
`A` contains `x`. The set `A` codes the membership relation on the transitive closure of `{x}`. -/
theorem exists_ord_code (hN : IsInnerModel N) (x : V) : ∃ A : V, (∀ α, α ∈ A → IsOrd α) ∧
    ∀ M : V → Prop, IsInnerModel M → (∀ y, N y → M y) → M A → M x := by
  have := hN.zfc
  let t := tc (upair x x)
  have hx : x ∈ t := subset_tc _ _ (mem_upair.2 (.inl rfl))
  obtain ⟨α, f, hα, hf, hfr, hfi⟩ := exists_ordinal_enum t
  have hft : ∀ {y}, y ∈ t ↔ ∃ ξ, ξ ∈ α ∧ y = app f ξ := fun {y} => by
    rw [← hfr, mem_ran]
    constructor
    · rintro ⟨ξ, h⟩
      have h1 := (opair_mem_prod.1 (hf.1 _ h)).1
      exact ⟨ξ, h1, (hf.opair_mem_iff h1).1 h⟩
    · rintro ⟨ξ, h, rfl⟩; exact ⟨ξ, hf.opair_app_mem h⟩
  let a : classSub N := ⟨α, hN.ord α hα⟩
  obtain ⟨β, b, hβ, hb, hbr, -⟩ := exists_ordinal_enum (prod a a)
  have hβ' : IsOrd (β : V) := hN.emb.isOrd_iff.2 hβ
  -- `b` enumerates `α × α`
  have hbs : ∀ ξ η, ξ ∈ α → η ∈ α → ∃ γ, γ ∈ (β : V) ∧ app (b : V) γ = opair ξ η := by
    intro ξ η hξ hη
    obtain ⟨ξ, hξ', rfl⟩ := (hN.emb.mem_map (x := a)).1 hξ
    obtain ⟨η, hη', rfl⟩ := (hN.emb.mem_map (x := a)).1 hη
    obtain ⟨γ, hγ⟩ := mem_ran.1 (hbr.symm ▸ opair_mem_prod.2 ⟨hξ', hη'⟩ : opair ξ η ∈ ran b)
    have h1 := (opair_mem_prod.1 (hb.1 _ hγ)).1
    refine ⟨γ, hN.emb.mem_iff.2 h1, ?_⟩
    have h2 := congrArg hN.emb ((hb.opair_mem_iff h1).1 hγ)
    rw [hN.emb.map_app, hN.emb.map_opair] at h2
    exact h2.symm
  let A := sep (β : V) fun γ => ∃ ξ η, app (b : V) γ = opair ξ η ∧ app f ξ ∈ app f η
  have hA : ∀ γ, γ ∈ A ↔ γ ∈ (β : V) ∧ ∃ ξ η, app (b : V) γ = opair ξ η ∧ app f ξ ∈ app f η :=
    fun γ => mem_sep
  refine ⟨A, fun γ hγ => hβ'.mem ((hA γ).1 hγ).1, fun M hM hNM hAM => ?_⟩
  have := hM.zfc
  have hR : ∀ ξ η, ξ ∈ α → η ∈ α →
      ((∃ γ, γ ∈ A ∧ app (b : V) γ = opair ξ η) ↔ app f ξ ∈ app f η) := by
    intro ξ η hξ hη
    constructor
    · rintro ⟨γ, h1, h2⟩
      obtain ⟨-, ξ', η', h3, h4⟩ := (hA γ).1 h1
      obtain ⟨rfl, rfl⟩ := opair_inj.1 (h2.symm.trans h3)
      exact h4
    · intro h
      obtain ⟨γ, h1, h2⟩ := hbs ξ η hξ hη
      exact ⟨γ, (hA γ).2 ⟨h1, ξ, η, h2, h⟩, h2⟩
  let α' : classSub M := ⟨α, hM.ord α hα⟩
  let b' : classSub M := ⟨b, hNM _ b.property⟩
  let A' : classSub M := ⟨A, hAM⟩
  have hR' : ∀ ξ η : classSub M, ξ ∈ α' → η ∈ α' →
      ((∃ γ, γ ∈ A' ∧ app b' γ = opair ξ η) ↔ app f (hM.emb ξ) ∈ app f (hM.emb η)) := by
    intro ξ η hξ hη
    rw [← hR _ _ (hM.emb.mem_iff.2 hξ) (hM.emb.mem_iff.2 hη)]
    have h1 := hM.emb.exists_mem (x := A') (P := fun γ => app (b : V) γ = opair (hM.emb ξ) (hM.emb η))
    refine Iff.trans (exists_congr fun γ => and_congr_right fun _ => ?_) h1.symm
    rw [← hM.emb.eq_iff, hM.emb.map_app, hM.emb.map_opair]; rfl
  obtain ⟨c, hc⟩ := exists_collapse (S := α')
    (R := fun ξ η => ∃ γ, γ ∈ A' ∧ app b' γ = opair ξ η) (by prove_def) (by
      intro B hB ⟨ξ₀, hξ₀⟩
      have hfd : DT fun c : Fin 1 → V => app f (c 0) := by prove_def
      obtain ⟨y, hy, hy'⟩ := exists_disjoint (x := repl (hM.emb B) (app f))
        (nonempty_iff.2 ⟨_, mem_repl_of_mem (hM.emb.mem_iff.2 hξ₀) hfd⟩)
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hfd).1 hy
      obtain ⟨ξ, hξ', rfl⟩ := hM.emb.mem_map.1 hξ
      refine ⟨ξ, hξ', fun η hη h => ?_⟩
      exact hy' _ ((hR' η ξ (hB _ hη) (hB _ hξ')).1 h) (mem_repl_of_mem (hM.emb.mem_iff.2 hη) hfd))
  have key : ∀ y, ∀ ξ, ξ ∈ α → app f ξ = y → app (c : V) ξ = y := fun y => by
    refine mem_induction (P := fun y => ∀ ξ, ξ ∈ α → app f ξ = y → app (c : V) ξ = y)
      (by prove_def) (fun y ih ξ hξ hy => ?_) y
    obtain ⟨ξ, hξ', rfl⟩ := (hM.emb.mem_map (x := α')).1 hξ
    have h1 : app (c : V) (hM.emb ξ) = hM.emb (app c ξ) := (hM.emb.map_app _ _).symm
    refine ext fun z => ?_
    rw [h1]
    constructor
    · intro hz
      obtain ⟨z, hz', rfl⟩ := hM.emb.mem_map.1 hz
      obtain ⟨η, hη, h2, rfl⟩ := (hc ξ hξ' z).1 hz'
      have h3 := (hR' η ξ hη hξ').1 h2
      rw [hy] at h3
      have h4 := ih _ h3 (hM.emb η) (hM.emb.mem_iff.2 hη) rfl
      have h5 : app (c : V) (hM.emb η) = hM.emb (app c η) := (hM.emb.map_app _ _).symm
      rw [← h5, h4]; exact h3
    · intro hz
      have hyt : y ∈ t := hft.2 ⟨_, hξ, hy.symm⟩
      obtain ⟨η, hη, rfl⟩ := hft.1 (isTrans_tc _ y hyt z hz)
      obtain ⟨η, hη', rfl⟩ := (hM.emb.mem_map (x := α')).1 hη
      have h4 := ih _ hz (hM.emb η) hη rfl
      have h5 : app (c : V) (hM.emb η) = hM.emb (app c η) := (hM.emb.map_app _ _).symm
      rw [← h4, h5, hM.emb.mem_iff]
      refine (hc ξ hξ' _).2 ⟨η, hη', (hR' η ξ hη' hξ').2 ?_, rfl⟩
      rw [hy]; exact hz
  obtain ⟨ξ, hξ, hx'⟩ := hft.1 hx
  rw [hx', ← key _ ξ hξ rfl]
  exact hM.app c.property (hM.ord ξ (hα.mem hξ))

/-- If `A` is a set of ordinals, then `L[A]` is an inner model. It is here the class `L(A)`, the least inner
model that contains `A`. -/
theorem isInnerModel_inL_ords {A : V} (hA : ∀ α, α ∈ A → IsOrd α) : IsInnerModel (InL A) where
  definable := by prove_def
  trans := fun _ _ h hy => h.mem hy
  ord := fun _ h => InL.ord _ h
  zfc := isZFC_inL_of_HD (HD.of_subset (.self _) fun u hu =>
    .ord ((InL.emb A).isOrd_iff.1 (hA _ (SetModel.coe_mem_coe.2 hu))))

/-- An inner model that contains `X` includes `L(X)`. -/
theorem _root_.Woodin2019.IsInnerModel.of_inL (hN : IsInnerModel N) {X x : V} (hX : N X) (hx : InL X x) :
    N x := by
  have := hN.zfc
  obtain ⟨y, rfl⟩ := InL.exists_of_emb hN.emb (fun α hα => ⟨⟨α, hN.ord α hα⟩, rfl⟩) ⟨⟨X, hX⟩, rfl⟩ hx
  exact y.property

/-- Every set `x` belongs to `L[A]` for a set `A` of ordinals. -/
theorem exists_ord_code_inL (x : V) : ∃ A : V, (∀ α, α ∈ A → IsOrd α) ∧ InL A x := by
  obtain ⟨A, hA, h⟩ := exists_ord_code (remark1_32 (V := V)).1 x
  have hI := isInnerModel_inL_ords hA
  exact ⟨A, hA, h _ hI (fun y hy => hI.of_inL (InL.ord _ isOrd_empty) (isL_iff.1 hy)) (inL_self A)⟩

/-- Every subset `G` of a set of `N` is coded over `N` by a set `A` of ordinals: an inner model that contains `N`
contains `A` if and only if it contains `G`. -/
theorem exists_ord_code_subset (hN : IsInnerModel N) {P G : V} (hP : N P) (hG : G ⊆ P) :
    ∃ A : V, (∀ α, α ∈ A → IsOrd α) ∧
      ∀ M : V → Prop, IsInnerModel M → (∀ y, N y → M y) → (M A ↔ M G) := by
  have := hN.zfc
  let p : classSub N := ⟨P, hP⟩
  obtain ⟨ζ, e, hζ, he, hr, -⟩ := exists_ordinal_enum p
  have hζ' : IsOrd (ζ : V) := hN.emb.isOrd_iff.2 hζ
  have hs : ∀ x, x ∈ P → ∃ ξ, ξ ∈ (ζ : V) ∧ app (e : V) ξ = x := fun x hx => by
    obtain ⟨x, hx', rfl⟩ := (hN.emb.mem_map (x := p)).1 hx
    obtain ⟨ξ, hξ⟩ := mem_ran.1 (hr.symm ▸ hx' : x ∈ ran e)
    have h1 := (opair_mem_prod.1 (he.1 _ hξ)).1
    refine ⟨ξ, hN.emb.mem_iff.2 h1, ?_⟩
    have h2 := congrArg hN.emb ((he.opair_mem_iff h1).1 hξ)
    rw [hN.emb.map_app] at h2
    exact h2.symm
  have hA : ∀ ξ, ξ ∈ sep (ζ : V) (fun ξ => app (e : V) ξ ∈ G) ↔ ξ ∈ (ζ : V) ∧ app (e : V) ξ ∈ G := fun ξ => mem_sep
  refine ⟨sep (ζ : V) fun ξ => app (e : V) ξ ∈ G, fun ξ hξ => hζ'.mem ((hA ξ).1 hξ).1, fun M hM hNM => ⟨fun h => ?_,
    fun h => hM.s1T_mem₄ (F := fun _ ζ e G _ => sep ζ fun ξ => app e ξ ∈ G) (by prove_s1) (hNM _ ζ.property)
      (hNM _ e.property) h h⟩⟩
  have h1 : G = repl (sep (ζ : V) fun ξ => app (e : V) ξ ∈ G) (app (e : V)) := SetModel.ext fun x => by
    rw [mem_repl (by prove_def)]
    constructor
    · intro hx
      obtain ⟨ξ, hξ, rfl⟩ := hs x (hG x hx)
      exact ⟨ξ, (hA ξ).2 ⟨hξ, hx⟩, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩
      exact ((hA ξ).1 hξ).2
  rw [h1]
  exact hM.s1T_mem₄ (F := fun _ A e _ _ => repl A (app e)) (by prove_s1) h (hNM _ e.property) h h

namespace GenData

variable {P R H δ : V} (h : GenData N P R H)

include h

/-- If `N` has the uniform `δ`-cover property, then the extension `N[H]` has it: cover the names of
the elements. -/
theorem hasUniformCover_extCls (hc : HasUniformCover N δ) : HasUniformCover (extCls N H) δ := by
  have := h.inner.zfc
  have hI := h.isInnerModel
  have := hI.zfc
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := h.inner.dp
  intro θ F hθ hF hval
  have hFd : DT fun c : Fin 1 → V => app F (c 0) := by prove_def
  -- a name for every element of a value of `F`
  obtain ⟨ν, hν, hν'⟩ := exists_fn (R := fun x τ => N τ ∧ x = ev H τ) (bigU θ (app F))
    (fun x hx => by
      obtain ⟨α, hα, hx⟩ := (mem_bigU hFd).1 hx; exact (hval α hα).1 x hx) (by prove_def)
  have hνd : DT fun c : Fin 1 → V => app ν (c 0) := by prove_def
  have hF'd : DT fun c : Fin 1 → V => repl (app F (c 0)) (app ν) := by prove_def
  obtain ⟨K, hK, hKf, hK'⟩ := hc θ (lam θ fun α => repl (app F α) (app ν)) hθ (isFn_lam _ hF'd)
    fun α hα => by
      rw [app_lam hα hF'd]
      refine ⟨fun τ hτ => ?_, SmallCard.repl hνd (hval α hα).2⟩
      obtain ⟨x, hx, rfl⟩ := (mem_repl hνd).1 hτ
      exact (hν' x ((mem_bigU hFd).2 ⟨α, hα, hx⟩)).1
  -- the values of the names in the cover
  let k : classSub (extCls N H) := ⟨K, h.extCls_of_mem hK⟩
  let g : classSub (extCls N H) := ⟨H, h.extCls_filter⟩
  let t : classSub (extCls N H) := ⟨θ, hI.ord θ hθ⟩
  let J := lam t fun α => repl (app k α) (ev g)
  have hJ : hI.emb J = lam θ fun α => repl (app K α) (ev H) := by
    refine hI.emb.map_lam (x := t) (F' := fun α => repl (app K α) (ev H)) fun α _ => ?_
    have h1 : app K (hI.emb α) = hI.emb (app k α) := (hI.emb.map_app k α).symm
    rw [h1]
    exact hI.emb.map_repl (F' := ev H) fun τ _ => hI.emb.map_ev g τ
  have hKd : DT fun c : Fin 1 → V => repl (app K (c 0)) (ev H) := by prove_def
  refine ⟨hI.emb J, J.property, hJ ▸ isFn_lam _ hKd, fun α hα => ?_⟩
  have h1 := hK' α hα
  rw [app_lam hα hF'd] at h1
  rw [hJ, app_lam hα hKd]
  refine ⟨fun x hx => ?_, SmallCard.repl (by prove_def) h1.2⟩
  have h2 := hν' x ((mem_bigU hFd).2 ⟨α, hα, hx⟩)
  exact (mem_repl).2 ⟨app ν x, h1.1 _ (mem_repl_of_mem hx hνd), h2.2⟩

end GenData

end Woodin2019
