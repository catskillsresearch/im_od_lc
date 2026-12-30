module

public import Woodin2019.Section6.BukovskyFactor

/-!
# New subsets of `δ` in an extension by a forcing notion with the `δ`-chain condition

Let `(P, R)` be `δ`-cc and let `G` be a generic filter. The proof that a nontrivial extension has a new
subset of `δ` follows the notes. Assume that every subset of `δ` in the extension is in the ground
model.

* `exists_isElem`: elementary submodels `X ≺ V_Θ` with `δ ⊆ X` and `|X| = δ`.
* `eq_chk_of_leC`: subsets in the extension of a set `W` of size at most `δ` are in the ground model. So
  `G ∩ X` is in the ground model.
* `exists_mem_maximal_ac`: `G` meets the maximal antichains.
* `exists_values`: a function on an ordinal `μ ≤ δ`, whose values are forced by conditions of `G`, is in
  the ground model, since it is computed from `G ∩ X`.
* `eq_chk_of_pieces`: a subset of a limit ordinal `λ`, whose proper initial segments are in the ground
  model, is in the ground model.
* `GenData.exists_new_subset`: if `N[G] ≠ N`, then `N[G]` has a subset of `δ` that is not in `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Ground

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- There is an elementary submodel `X` of some `V_Θ`, with parameters `e` and `δ`, such that `δ ⊆ X`
and `|X| ≤ δ`. If `x ∈ X` is related by `e` to some set, then `x` is related by `e` to an element of
`X`. -/
theorem exists_isElem {δ : V} (hω : omega ≼ᶜ δ) (h0 : ∃ α, α ∈ δ) (e : V) :
    ∃ Θ g X, IsLim Θ ∧ IsAlg (Vs Θ) g (opair e δ) ∧ IsElem (Vs Θ) g (opair e δ) X ∧ δ ⊆ X ∧
      X ≼ᶜ δ ∧ ∀ x u, x ∈ X → opair x u ∈ e → ∃ u', u' ∈ X ∧ opair x u' ∈ e := by
  obtain ⟨Θ, g, hΘ, hc, hB⟩ := exists_isAlg_mem (opair e δ)
  have he : e ∈ Vs Θ := by have := hB.pfst_mem hc; rwa [pfst_opair] at this
  have hδ : δ ∈ Vs Θ := by have := hB.psnd_mem hc; rwa [psnd_opair] at this
  have htr := isTrans_Vs hΘ.1
  have hδB : δ ⊆ Vs Θ := htr _ hδ
  have hX := isElem_Hull hB hδB h0
  obtain ⟨hκ, hκ'⟩ := cardSucc_spec hω
  have hdκ : SizeLt δ (cardSucc δ) := by
    obtain ⟨μ, hμ, h1, h2⟩ := SetModel.exists_card δ
    exact ⟨μ, (hκ' μ).2 ⟨hμ.1, h2⟩, h1⟩
  refine ⟨Θ, g, Hull (Vs Θ) g (opair e δ) δ, hΘ, hB, hX, subset_Hull, ?_, fun x u hx hu => ?_⟩
  · obtain ⟨α, hα, h1⟩ := sizeLt_Hull (B := Vs Θ) (g := g) (c := opair e δ) hκ hdκ
    exact h1.trans ((hκ' α).1 hα).2
  · have h1 := isElem_iff.1 hX
    have h2 : SkP (Vs Θ) g (opair e δ) fun z => opair (pfst z) (psnd z) ∈ pfst (opair e δ) :=
      .mem hB (.pair (.fst hB .id) (.snd hB .id)) (.fst hB .const)
    have hou : opair x u ∈ Vs Θ := htr _ he _ hu
    have huB : u ∈ Vs Θ := by have := hB.psnd_mem hou; rwa [psnd_opair] at this
    obtain ⟨u', h3, h4⟩ := h1.exists_mem hB (P := fun x u => opair x u ∈ pfst (opair e δ)) h2 hx
      ⟨u, huB, by rwa [pfst_opair]⟩
    exact ⟨u', h3, by rwa [pfst_opair] at h4⟩

end Ground

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} {G : Generic ℙ} {δ : V}

/-- The generic filter meets a maximal antichain in an open set of conditions that it meets. -/
theorem exists_mem_maximal_ac {A : V} {D : V → Prop}
    (hD : ∀ p q, D p → Le ℙ.P ℙ.R q p → D q)
    (hmax : ∀ d, D d → ∃ a, a ∈ A ∧ ∃ r, Le ℙ.P ℙ.R r a ∧ Le ℙ.P ℙ.R r d) {p : V} (hp : p ∈ G)
    (hpD : D p) : ∃ a, a ∈ A ∧ a ∈ G := by
  obtain ⟨q, hq, ⟨a, ha, h1⟩ | h1⟩ := G.meets' (D := fun q => (∃ a, a ∈ A ∧ Le ℙ.P ℙ.R q a) ∨
      ∀ a, a ∈ A → ¬ ∃ r, Le ℙ.P ℙ.R r a ∧ Le ℙ.P ℙ.R r q) (by prove_def) fun q hq => by
    by_cases h : ∃ a, a ∈ A ∧ ∃ r, Le ℙ.P ℙ.R r a ∧ Le ℙ.P ℙ.R r q
    · obtain ⟨a, ha, r, h1, h2⟩ := h; exact ⟨r, h2, .inl ⟨a, ha, h1⟩⟩
    · exact ⟨q, ℙ.isPoset.refl hq, .inr fun a ha hr => h ⟨a, ha, hr⟩⟩
  · exact ⟨a, ha, G.up hq h1⟩
  · obtain ⟨r, hr, h2, h3⟩ := G.dir hp hq
    obtain ⟨a, ha, s, h4, h5⟩ := hmax r (hD p r hpD h2)
    exact (h1 a ha ⟨s, h4, ℙ.isPoset.trans h5 h3⟩).elim

/-- Every subset in the extension of a set `W` of size at most `δ` is in the ground model, if this
holds for `δ`. -/
theorem eq_chk_of_leC (hno : ∀ Z : G.Ext, Z ⊆ G.chkEmb δ → ∃ z, Z = G.chkEmb z) {W : V}
    (hW : W ≼ᶜ δ) {Y : G.Ext} (hY : Y ⊆ G.chkEmb W) : ∃ y, Y = G.chkEmb y := by
  obtain ⟨i, hi, hinj⟩ := hW
  have hd : DT fun c : Fin 1 → G.Ext => app (G.chkEmb i) (c 0) := by prove_def
  have hmem : ∀ {w}, w ∈ W → app (G.chkEmb i) (G.chkEmb w) = G.chkEmb (app i w) := fun _ =>
    (G.chkEmb.map_app _ _).symm
  obtain ⟨z, hz⟩ := hno (repl Y (app (G.chkEmb i))) fun u hu => by
    obtain ⟨y, hy, rfl⟩ := (mem_repl hd).1 hu
    obtain ⟨w, hw, rfl⟩ := G.chkEmb.mem_map.1 (hY y hy)
    rw [hmem hw, G.chkEmb.mem_iff]; exact hi.app_mem hw
  have hy : ∀ w, w ∈ sep W (fun w => app i w ∈ z) ↔ w ∈ W ∧ app i w ∈ z := fun w => mem_sep
  refine ⟨sep W fun w => app i w ∈ z, (G.chkEmb.eq_of fun u => ?_).symm⟩
  constructor
  · intro hu
    obtain ⟨w, hw, rfl⟩ := G.chkEmb.mem_map.1 (hY u hu)
    refine ⟨w, (hy w).2 ⟨hw, ?_⟩, rfl⟩
    rw [← G.chkEmb.mem_iff, ← hz, ← hmem hw]; exact mem_repl_of_mem hu hd
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw, h1⟩ := (hy w).1 hw
    rw [← G.chkEmb.mem_iff, ← hz] at h1
    obtain ⟨v, hv, h2⟩ := (mem_repl hd).1 h1
    obtain ⟨w', hw', rfl⟩ := G.chkEmb.mem_map.1 (hY v hv)
    rw [hmem hw', G.chkEmb.eq_iff] at h2
    rwa [hinj w w' hw hw' h2]

/-- Let `(P, R)` be `δ`-cc, and let every subset of `δ` in the extension be in the ground model. If the
condition `p` forces that the value at `ξ` is `y` when `K ξ p y`, and conditions of `G` force values at
all `ξ < μ`, where `μ ≤ δ`, then the function of the values is in the ground model. It is computed from
`G ∩ X`, for an elementary submodel `X` that contains maximal antichains of conditions that force the
values. -/
theorem exists_values (hδ : SmallCard δ) (hcc : IsCC ℙ.P ℙ.R δ)
    (hno : ∀ Z : G.Ext, Z ⊆ G.chkEmb δ → ∃ z, Z = G.chkEmb z) {μ : V} (hμ : μ ⊆ δ)
    {K : V → V → V → Prop} (hK : DP fun c : Fin 3 → V => K (c 0) (c 1) (c 2))
    (hmono : ∀ ξ p q y, K ξ p y → Le ℙ.P ℙ.R q p → K ξ q y)
    (hG : ∀ ξ, ξ ∈ μ → ∃ p, p ∈ G ∧ ∃ y, K ξ p y) :
    ∃ h, IsFn h μ ∧ ∀ ξ, ξ ∈ μ → ∃ p, p ∈ G ∧ K ξ p (app h ξ) := by
  have hK' : ∀ {n : ℕ} {f g k : (Fin n → V) → V}, DT f → DT g → DT k →
      DP fun c => K (f c) (g c) (k c) := fun hf hg hk => DP.comp₃ hK hf hg hk
  have hωδ : omega ≼ᶜ δ := leC_of_subset (hδ.isOrd.1 _ hδ.2.1)
  -- maximal antichains of conditions that force a value at `ξ`
  obtain ⟨A, -, hA⟩ := exists_fn (R := fun ξ A => (∀ a, a ∈ A → ∃ y, K ξ a y) ∧ A ≼ᶜ δ ∧
      ∀ d, d ∈ ℙ.P → (∃ y, K ξ d y) → ∃ a, a ∈ A ∧ ∃ r, Le ℙ.P ℙ.R r a ∧ Le ℙ.P ℙ.R r d) μ
    (fun ξ _ => by
      have hD : ∀ p, p ∈ sep ℙ.P (fun p => ∃ y, K ξ p y) ↔ p ∈ ℙ.P ∧ ∃ y, K ξ p y :=
        fun p => mem_sep
      obtain ⟨A, h1, h2, h3⟩ := exists_maximal_ac ℙ.isPoset fun p hp => ((hD p).1 hp).1
      obtain ⟨α, hα, h4⟩ := hcc A h2
      exact ⟨A, fun a ha => ((hD a).1 (h1 a ha)).2, h4.trans (leC_of_subset (hδ.isOrd.1 _ hα)),
        fun d hd hy => h3 d ((hD d).2 ⟨hd, hy⟩)⟩) (by prove_def)
  obtain ⟨i, -, hi⟩ := exists_fn (R := fun ξ i => IsInj i (app A ξ) δ) μ
    (fun ξ hξ => (hA ξ hξ).2.1) (by prove_def)
  -- the elementary submodel `X` contains the elements of the antichains
  let e := sep (prod (prod μ δ) ℙ.P) fun z => psnd z ∈ app A (pfst (pfst z)) ∧
    app (app i (pfst (pfst z))) (psnd z) = psnd (pfst z)
  have he : ∀ ξ β p, opair (opair ξ β) p ∈ e ↔ ((ξ ∈ μ ∧ β ∈ δ) ∧ p ∈ ℙ.P) ∧ p ∈ app A ξ ∧
      app (app i ξ) p = β := fun ξ β p => by
    have h1 : opair (opair ξ β) p ∈ e ↔ opair (opair ξ β) p ∈ prod (prod μ δ) ℙ.P ∧
      psnd (opair (opair ξ β) p) ∈ app A (pfst (pfst (opair (opair ξ β) p))) ∧
      app (app i (pfst (pfst (opair (opair ξ β) p)))) (psnd (opair (opair ξ β) p)) =
        psnd (pfst (opair (opair ξ β) p)) := mem_sep
    rw [h1]; simp only [opair_mem_prod, pfst_opair, psnd_opair]
  obtain ⟨Θ, g, X, -, -, hX, hδX, hXδ, hcl⟩ := exists_isElem hωδ ⟨_, hδ.2.1⟩ e
  have hAX : ∀ ξ p, ξ ∈ μ → p ∈ app A ξ → p ∈ ℙ.P → p ∈ X := fun ξ p hξ hp hpP => by
    have h1 := (hi ξ hξ).1.app_mem hp
    obtain ⟨u, hu, h2⟩ := hcl (opair ξ (app (app i ξ) p)) p
      ((isElem_iff.1 hX).opair _ _ (hδX _ (hμ _ hξ)) (hδX _ h1)) ((he _ _ _).2 ⟨⟨⟨hξ, h1⟩, hpP⟩, hp, rfl⟩)
    have h3 := (he _ _ _).1 h2
    rwa [(hi ξ hξ).2 p u hp h3.2.1 h3.2.2.symm]
  -- the set `G ∩ X` belongs to the ground model
  have hgX : ∀ u, u ∈ sep (G.chkEmb X) (fun p => p ∈ G.gen) ↔ u ∈ G.chkEmb X ∧ u ∈ G.gen :=
    fun u => mem_sep
  obtain ⟨s, hs⟩ := eq_chk_of_leC hno hXδ fun u hu => ((hgX u).1 hu).1
  have hs' : ∀ p, p ∈ s ↔ p ∈ X ∧ p ∈ G := fun p => by
    rw [← G.chkEmb.mem_iff, ← hs, hgX, G.chkEmb.mem_iff]
    exact and_congr_right fun _ => G.chk_mem_gen
  have hex : ∀ ξ, ξ ∈ μ → ∃ y, ∃ p, p ∈ s ∧ K ξ p y := fun ξ hξ => by
    obtain ⟨p, hp, hy⟩ := hG ξ hξ
    obtain ⟨a, ha, haG⟩ := exists_mem_maximal_ac (A := app A ξ) (D := fun p => p ∈ ℙ.P ∧ ∃ y, K ξ p y)
      (fun p q ⟨_, y, h1⟩ hq => ⟨hq.1, y, hmono _ _ _ _ h1 hq⟩)
      (fun d hd => (hA ξ hξ).2.2 d hd.1 hd.2) hp ⟨G.mem_P hp, hy⟩
    obtain ⟨y, h1⟩ := (hA ξ hξ).1 a ha
    exact ⟨y, a, (hs' a).2 ⟨hAX ξ a hξ ha (G.mem_P haG), haG⟩, h1⟩
  obtain ⟨h, hh, hh'⟩ := exists_fn μ hex (by prove_def)
  exact ⟨h, hh, fun ξ hξ => let ⟨p, hp, h1⟩ := hh' ξ hξ; ⟨p, ((hs' p).1 hp).2, h1⟩⟩

/-- A small subset of `B` in a `δ`-cc extension is covered by a small subset of `B` in the ground
model. -/
theorem IsCC.exists_cover_set (hδ : SmallCard δ) (hcc : IsCC ℙ.P ℙ.R δ) {B : V} {Y : G.Ext}
    (hY : Y ⊆ G.chkEmb B) (hYδ : SizeLt Y (G.chkEmb δ)) :
    ∃ C, C ⊆ B ∧ SizeLt C δ ∧ Y ⊆ G.chkEmb C := by
  have h0 : (∅ : V) ∈ succ (∅ : V) := mem_succ.2 (.inr rfl)
  have hd : DT fun _ : Fin 1 → G.Ext => Y := by prove_def
  have h1 : ∀ α, α ∈ succ (∅ : V) →
      app (lam (G.chkEmb (succ ∅)) fun _ => Y) (G.chkEmb α) = Y := fun α hα =>
    app_lam (G.chkEmb.mem_iff.2 hα) hd
  obtain ⟨H, -, hH⟩ := hcc.exists_uniform_cover hδ (θ := succ ∅) (B := B)
    (F := lam (G.chkEmb (succ ∅)) fun _ => Y) fun α hα => by rw [h1 α hα]; exact ⟨hY, hYδ⟩
  have h2 := hH ∅ h0
  rw [h1 ∅ h0] at h2
  exact ⟨_, h2⟩

/-- Let `(P, R)` be `δ`-cc, and let every subset of `δ` in the extension be in the ground model. Let
`Z` be a subset of a limit ordinal `λ` whose proper initial segments are in the ground model. Then `Z`
is in the ground model.

If `cof(λ) ≤ δ`, then `Z` is computed from `G ∩ X`. If `cof(λ) > δ` and `Z` is new, then the forcing
notion is not `δ`-cc in the extension, and an antichain of size `δ` is computed from `G ∩ X`. -/
theorem eq_chk_of_pieces (hδ : SmallCard δ) (hcc : IsCC ℙ.P ℙ.R δ)
    (hno : ∀ Z : G.Ext, Z ⊆ G.chkEmb δ → ∃ z, Z = G.chkEmb z) {l : V} (hl : IsLim l) {Z : G.Ext}
    (hZ : Z ⊆ G.chkEmb l) (hp : ∀ α, α ∈ l → ∃ t, Z ∩ G.chkEmb α = G.chkEmb t) :
    ∃ z, Z = G.chkEmb z := by
  rcases hδ.isOrd.mem_or_subset (isOrd_cof l) with hcof | hcof
  · -- `cof(λ) > δ`
    by_contra hnew
    push Not at hnew
    have hdc : ¬ IsCC (G.chkEmb ℙ.P) (G.chkEmb ℙ.R) (G.chkEmb δ) := by
      refine not_isCC_of_new hZ hnew fun Y hY hYδ => ?_
      obtain ⟨C, hC, hCδ, hYC⟩ := IsCC.exists_cover_set hδ hcc hY hYδ
      obtain ⟨β, hβ, h1⟩ := bounded_of_sizeLt_cof hl (a := C) (F := fun x => x)
        (let ⟨α, hα, h⟩ := hCδ; ⟨α, (isOrd_cof l).trans hα hcof, h⟩) (by prove_def) hC
      obtain ⟨t, ht⟩ := hp β hβ
      exact ⟨β, t, fun y hy => G.chkEmb.subset_iff.2 h1 y (hYC y hy), ht⟩
    unfold IsCC at hdc
    push Not at hdc
    obtain ⟨A, hA, hAδ⟩ := hdc
    have hreg := hcc.isReg_chk (G := G) hδ
    obtain ⟨q, hq, hinj⟩ : G.chkEmb δ ≼ᶜ A := by
      by_contra h; exact hAδ (hreg.isCard.sizeLt_iff.2 h)
    obtain ⟨b, rfl⟩ := G.val_surjective q
    have hq' : IsFunc (G.val b) (G.chkEmb δ) (G.chkEmb ℙ.P) :=
      IsFn.isFunc hq.isFn fun ξ hξ => hA.1 _ (hq.app_mem hξ)
    -- the antichain is a function of the ground model
    obtain ⟨h, hh, hh'⟩ := exists_values (G := G) hδ hcc hno (μ := δ) (fun _ h => h)
      (K := fun ξ p y => FMem ℙ.P ℙ.R p (chk (opair ξ y)) b) (by prove_def)
      (fun ξ p q y h1 h2 => h1.mono ℙ.isPoset h2) fun ξ hξ => by
        have h1 := hq'.opair_app_mem (G.chkEmb.mem_iff.2 hξ)
        obtain ⟨y, hy, h2⟩ := G.chkEmb.mem_map.1 (hq'.app_mem (G.chkEmb.mem_iff.2 hξ))
        rw [h2, ← G.chkEmb.map_opair] at h1
        obtain ⟨p, hp, h1⟩ := h1
        exact ⟨p, hp, y, h1⟩
    have hval : ∀ ξ, ξ ∈ δ → app (G.val b) (G.chkEmb ξ) = G.chkEmb (app h ξ) := fun ξ hξ => by
      obtain ⟨p, hp, h1⟩ := hh' ξ hξ
      have h2 : G.chkEmb (opair ξ (app h ξ)) ∈ G.val b := ⟨p, hp, h1⟩
      rw [G.chkEmb.map_opair] at h2
      exact ((hq'.opair_mem_iff (G.chkEmb.mem_iff.2 hξ)).1 h2).symm
    have hhd : DT fun c : Fin 1 → V => app h (c 0) := by prove_def
    have hmem : ∀ ξ, ξ ∈ δ → G.chkEmb (app h ξ) ∈ A := fun ξ hξ => by
      rw [← hval ξ hξ]; exact hq.app_mem (G.chkEmb.mem_iff.2 hξ)
    have hAC : IsAC ℙ.P ℙ.R (repl δ (app h)) := by
      refine ⟨fun p hp => ?_, fun p p' hp hp' ⟨r, h1, h2⟩ => ?_⟩
      · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hhd).1 hp
        exact G.chkEmb.mem_iff.1 (hA.1 _ (hmem ξ hξ))
      · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hhd).1 hp
        obtain ⟨η, hη, rfl⟩ := (mem_repl hhd).1 hp'
        exact G.chkEmb.inj (hA.2 _ _ (hmem ξ hξ) (hmem η hη)
          ⟨G.chkEmb r, G.chkEmb.le_iff.2 h1, G.chkEmb.le_iff.2 h2⟩)
    refine hδ.1.isCard.sizeLt_iff.1 (hcc _ hAC) (leC_of (F := app h)
      (fun ξ hξ => mem_repl_of_mem hξ hhd) (fun ξ η hξ hη hξη => ?_) hhd)
    refine G.chkEmb.inj (hinj _ _ (G.chkEmb.mem_iff.2 hξ) (G.chkEmb.mem_iff.2 hη) ?_)
    rw [hval ξ hξ, hval η hη, hξη]
  · -- `cof(λ) ≤ δ`
    obtain ⟨f, hf, hf'⟩ := exists_isCofFn hl.1
    obtain ⟨a, rfl⟩ := G.val_surjective Z
    obtain ⟨h, hh, hh'⟩ := exists_values (G := G) hδ hcc hno hcof
      (K := fun ξ p y => Fval ℙ.P ℙ.R p (app f ξ) y a) (by prove_def)
      (fun ξ p q y h1 h2 => h1.mono ℙ.isPoset h2) fun ξ hξ => by
        obtain ⟨t, ht⟩ := hp _ (hf.app_mem hξ)
        obtain ⟨p, hp, h1⟩ := exists_fval ht
        exact ⟨p, hp, t, h1⟩
    have hhd : DT fun c : Fin 1 → V => app h (c 0) := by prove_def
    refine ⟨bigU (cof l) (app h), (G.chkEmb.eq_of fun u => ?_).symm⟩
    constructor
    · intro hu
      obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 (hZ u hu)
      obtain ⟨ξ, hξ, h1⟩ := hf' _ (hl.2.2 x hx)
      obtain ⟨p, hp, h2⟩ := hh' ξ hξ
      refine ⟨x, (mem_bigU hhd).2 ⟨ξ, hξ, ?_⟩, rfl⟩
      rw [← G.chkEmb.mem_iff, ← h2.inter_eq hp]
      exact mem_inter.2 ⟨hu, G.chkEmb.mem_iff.2 (h1 x (mem_succ.2 (.inr rfl)))⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨ξ, hξ, h1⟩ := (mem_bigU hhd).1 hx
      obtain ⟨p, hp, h2⟩ := hh' ξ hξ
      rw [← G.chkEmb.mem_iff, ← h2.inter_eq hp] at h1
      exact (mem_inter.1 h1).1

namespace GenData

variable {N : V → Prop} {P R H δ : V} (h : GenData N P R H)

include h

/-- Let `δ` be an uncountable regular cardinal of `N` and let `N[H]` be an extension by a forcing
notion that is `δ`-cc in `N`. If `N[H] ≠ N`, then `N[H]` has a subset of `δ` that is not in `N`. -/
theorem exists_new_subset (hδ : IsRegIn N δ) (hω : omega ∈ δ) (hcc : IsCCIn N P R δ)
    (hne : ∃ x, extCls N H x ∧ ¬ N x) : ∃ Z, Z ⊆ δ ∧ extCls N H Z ∧ ¬ N Z := by
  have hN := h.inner
  have := hN.zfc
  have hI := h.isInnerModel
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hId : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => extCls N H (f c) := hI.dp
  by_contra hno
  push Not at hno
  have hin : ∀ {X : h.filter.Ext}, N (h.emb X) → ∃ t, X = h.filter.chkEmb t := fun {X} hX =>
    ⟨⟨_, hX⟩, h.emb.inj (h.emb_chk ⟨_, hX⟩).symm⟩
  have hin' : ∀ t, N (h.emb (h.filter.chkEmb t)) := fun t => by rw [h.emb_chk]; exact t.property
  -- a new subset of `N`
  obtain ⟨x, hx, hxN, hxs⟩ : ∃ x, extCls N H x ∧ ¬ N x ∧ ∀ y, y ∈ x → N y := by
    obtain ⟨x, hx, hxN⟩ := hne
    by_contra hc
    push Not at hc
    refine hxN (mem_induction (P := fun x => extCls N H x → N x) (by prove_def)
      (fun x ih hx => ?_) x hx)
    by_contra hxN
    obtain ⟨y, hy, hyN⟩ := hc x hx hxN
    exact hyN (ih y hy (hI.trans _ _ hx hy))
  -- a new set of ordinals
  obtain ⟨α, hα, hα'⟩ : ∃ α, IsOrd α ∧ ∃ Z, Z ⊆ α ∧ extCls N H Z ∧ ¬ N Z := by
    obtain ⟨B, hB, hxB⟩ := hN.exists_superset hxs
    obtain ⟨α, f, hα, hf, hfr, -⟩ := exists_ordinal_enum (⟨B, hB⟩ : classSub N)
    have hα' : IsOrd (α : V) := hN.emb.isOrd_iff.2 hα
    have := hI.zfc
    have hfd : DT fun c : Fin 1 → V => app (f : V) (c 0) := by prove_def
    have hZ : ∀ ξ, ξ ∈ sep (α : V) (fun ξ => app (f : V) ξ ∈ x) ↔ ξ ∈ (α : V) ∧ app (f : V) ξ ∈ x :=
      fun ξ => mem_sep
    refine ⟨α, hα', sep (α : V) fun ξ => app (f : V) ξ ∈ x, fun ξ hξ => ((hZ ξ).1 hξ).1, ?_,
      fun hn => hxN ?_⟩
    · let f' : classSub (extCls N H) := ⟨f, h.extCls_of_mem f.property⟩
      let x' : classSub (extCls N H) := ⟨x, hx⟩
      have h1 : DP fun c : Fin 1 → classSub (extCls N H) => app f' (c 0) ∈ x' := by prove_def
      refine hI.sep_mem (h.extCls_of_mem α.property) (P := fun ξ => app (f : V) ξ ∈ x)
        (h1.congr fun c => ?_) (by prove_def)
      rw [← hI.emb.mem_iff, hI.emb.map_app]; rfl
    · let z : classSub N := ⟨_, hn⟩
      have h1 : x = hN.emb (repl z (app f)) := by
        refine (hN.emb.eq_of fun u => ?_).symm
        constructor
        · intro hu
          have huB := hxB u hu
          let u' : classSub N := ⟨u, hN.trans _ _ hB huB⟩
          obtain ⟨ξ, hξ⟩ := mem_ran.1 (hfr.symm ▸ (hN.emb.mem_iff.1 huB) : u' ∈ ran f)
          have hξα := (opair_mem_prod.1 (hf.1 _ hξ)).1
          have h2 : u' = app f ξ := (hf.opair_mem_iff hξα).1 hξ
          have h3 : app (f : V) (hN.emb ξ) = u := by
            rw [show u = hN.emb u' from rfl, h2]; exact (hN.emb.map_app _ _).symm
          refine ⟨u', (mem_repl (by prove_def)).2 ⟨ξ, ?_, h2⟩, rfl⟩
          exact hN.emb.mem_iff.1 ((hZ _).2 ⟨hN.emb.mem_iff.2 hξα, by rw [h3]; exact hu⟩)
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hw
          rw [hN.emb.map_app]
          exact ((hZ _).1 (hN.emb.mem_iff.2 hξ)).2
      rw [h1]; exact Subtype.property _
  -- the least ordinal with a new subset
  obtain ⟨l, hl, ⟨Z, hZl, hZ, hZN⟩, hmin⟩ := hα.exists_least
    (P := fun α => ∃ Z, Z ⊆ α ∧ extCls N H Z ∧ ¬ N Z) hα' (by prove_def)
  have hpieces : ∀ α, α ∈ l → N (Z ∩ α) := fun α hα => by
    by_contra hn
    exact hmin α hα ⟨Z ∩ α, fun x hx => (mem_inter.1 hx).2,
      hI.inter hZ (hI.ord _ (hl.mem hα)), hn⟩
  have hlim : IsLim l := by
    rcases hl.cases with rfl | ⟨β, hβ, rfl⟩ | hlim
    · exact (hZN (by rw [show Z = ∅ from eq_empty_iff.2 fun x hx => notMem_empty x (hZl x hx)]
                     exact hN.empty)).elim
    · have hβs : β ∈ succ β := mem_succ.2 (.inr rfl)
      have hβN := hN.ord β hβ
      refine (hZN ?_).elim
      by_cases h1 : β ∈ Z
      · rw [show Z = (Z ∩ β) ∪ upair β β from ext fun x => ?_]
        · exact hN.union (hpieces β hβs) (hN.upair hβN hβN)
        · simp only [mem_union, mem_inter, mem_upair, or_self]
          constructor
          · exact fun hx => (mem_succ.1 (hZl x hx)).imp (fun h => ⟨hx, h⟩) id
          · rintro (hx | rfl)
            · exact hx.1
            · exact h1
      · rw [show Z = Z ∩ β from ext fun x => ?_]
        · exact hpieces β hβs
        · rw [mem_inter]
          refine ⟨fun hx => ⟨hx, (mem_succ.1 (hZl x hx)).resolve_right ?_⟩, fun hx => hx.1⟩
          rintro rfl; exact h1 hx
    · exact hlim
  let d : classSub N := ⟨δ, hN.ord δ hδ.1.1⟩
  let l' : classSub N := ⟨l, hN.ord l hl⟩
  have hd : h.emb (h.filter.chkEmb d) = δ := h.emb_chk d
  have hl' : h.emb (h.filter.chkEmb l') = l := h.emb_chk l'
  have hsm : SmallCard d := ((isRegIn_iff hN.trans d).1 hδ).smallCard
    (hN.emb.mem_iff.1 (by rw [hN.emb.map_omega]; exact hω))
  have hcc' : IsCC h.notion.P h.notion.R d := (isCCIn_iff hN.trans h.notion.P h.notion.R d).1 hcc
  obtain ⟨Z, rfl⟩ := h.extCls_iff.1 hZ
  obtain ⟨z, rfl⟩ := eq_chk_of_pieces (G := h.filter) hsm hcc' (fun Y hY => hin (hno _ (by
      rw [← hd]; exact h.emb.subset_iff.2 hY) (h.extCls_iff.2 ⟨Y, rfl⟩))) (l := l')
    (hN.emb.isLim_iff.1 hlim) (Z := Z) (by rw [← h.emb.subset_iff, hl']; exact hZl) fun α hα =>
      hin (by
        have h1 := hpieces α (hN.emb.mem_iff.2 hα)
        rw [h.emb.map_inter, h.emb_chk α]; exact h1)
  exact hZN (hin' z)

end GenData

end Woodin2019
