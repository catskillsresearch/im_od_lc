module

public import Woodin2019.Section6.CorrectnessModel
public import Woodin2019.Section4.SealingSmall
public import Woodin2019.Section4.Interpretation
public import Woodin2019.Section4.InterpretationGeneric
public import Woodin2019.Section4.WoodinGeneric
public import SetModel.UniversallyBaire.CollapseReduction
public import SetModel.Reflection.WoodinModelTrees
public import Woodin2019.Section6.CorrectnessInclusion
public import Woodin2019.Section4.ProjectiveExtensions
public import Woodin2019.Section2.CountableTransfer

/-!
# Trees that complement each other below a supercompact cardinal

Let `δ` be supercompact, and let there be a proper class of Woodin cardinals.

* `cr_hasBP_of_isCompl`: trees that complement each other in the extensions by the nonempty open sets of a space give
  the property of Baire of the preimage in this space.
* `cr_isUB_of_supercompact`: if trees with the projections `A` and `ℝ \ A` complement each other in the extensions by
  the forcing notions in `V_δ`, then `A` is universally Baire.
* `cr_isUB_of_stage`: let `G ⊆ Coll(ω, <δ)` be `V`-generic. A set of reals of `V[G]` that is, with its complement, the
  projection of a tree of a model `V[G ∩ Coll(ω, <γ)]`, `γ < δ`, is universally Baire in `V[G]`.
* `cr_isUB_of_codes`: the same for trees that are given by `ω`-sequences of elements of `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

section Baire

open SetModel.OpenForcing

variable [Countable V] {X τ f A T₀ T₁ α : V}

/-- **The property of Baire from trees** (Feng, Magidor and Woodin), for one space. Let `f` be a continuous function
from the space `(X, τ)` to the reals, and let `T₀` and `T₁` be trees with the projections `A` and `ℝ \ A` that
complement each other in the extensions by the nonempty open sets of the space. Then `f⁻¹[A]` has the property of Baire.
A maximal family of disjoint open sets decides which tree has a branch over the generic real, and at a point `x` outside
countably many nowhere dense sets the decided values of the branch form a branch over `f(x)`. -/
theorem cr_hasBP_of_isCompl (hτ : IsTop X τ) (hf : IsContR X τ f) (hX : ∃ x, x ∈ X)
    (hT : SetModel.IsCompl (opF hτ hX) A T₀ T₁ α) : HasBP X τ (pre X f A) := by
  let ℙ := opF hτ hX
  obtain ⟨F₀, hF₀, hF₀a, hF₀b, hF₀c⟩ := exists_forcesBranch hτ hX f T₀ α
  obtain ⟨F₁, hF₁, hF₁a, hF₁b, hF₁c⟩ := exists_forcesBranch hτ hX f T₁ α
  obtain ⟨D, hD, hDa, hDb, hDc⟩ := exists_forcesRst ℙ
  have hF₀' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F₀ (f c) (g c) :=
    fun hf hg => DP.comp₂ hF₀ hf hg
  have hF₁' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F₁ (f c) (g c) :=
    fun hf hg => DP.comp₂ hF₁ hf hg
  have hD' : ∀ {n : ℕ} {f g h k : (Fin n → V) → V},
      DT f → DT g → DT h → DT k → DP fun c => D (f c) (g c) (h c) (k c) :=
    fun hf hg hh hk => hD.subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption
  -- a maximal disjoint family of open sets that decide the tree
  let S : V := sep ℙ.P fun U => ∃ σ, F₀ U σ ∨ F₁ U σ
  have hS : ∀ U, U ∈ S ↔ U ∈ ℙ.P ∧ ∃ σ, F₀ U σ ∨ F₁ U σ := fun U => mem_sep
  have hSd : ∀ W, W ∈ ℙ.P → ∃ U, Le ℙ.P ℙ.R U W ∧ U ∈ S := fun W hW => by
    obtain ⟨H, hH⟩ := exists_generic ℙ hW
    have h1 : gR H f ∈ proj (H.chkEmb T₀) (H.chkEmb α) ∨
        gR H f ∈ proj (H.chkEmb T₁) (H.chkEmb α) := by
      by_cases h : gR H f ∈ proj (H.chkEmb T₁) (H.chkEmb α)
      · exact .inr h
      · exact .inl (hT.generic H ▸ mem_sdiff.2 ⟨mem_Rl.2 (isFunc_gR H hf), h⟩)
    obtain ⟨σ, U, hU, h2⟩ : ∃ σ U, U ∈ H ∧ (F₀ U σ ∨ F₁ U σ) := by
      rcases h1 with h1 | h1
      · obtain ⟨-, y, hy⟩ := mem_proj.1 h1
        obtain ⟨σ, rfl⟩ := H.val_surjective y
        obtain ⟨U, hU, h2⟩ := hF₀b H σ hy
        exact ⟨σ, U, hU, .inl h2⟩
      · obtain ⟨-, y, hy⟩ := mem_proj.1 h1
        obtain ⟨σ, rfl⟩ := H.val_surjective y
        obtain ⟨U, hU, h2⟩ := hF₁b H σ hy
        exact ⟨σ, U, hU, .inr h2⟩
    obtain ⟨Z, -, h3, h4⟩ := H.dir hH hU
    exact ⟨Z, h3, (hS _).2 ⟨h3.1, σ, h2.imp (hF₀c _ _ _ · h4) (hF₁c _ _ _ · h4)⟩⟩
  obtain ⟨M, hMS, hMd, hMm⟩ := exists_max_disjoint S fun U hU => (mem_opF.1 ((hS U).1 hU).1).2
  have hMP : ∀ U, U ∈ M → U ∈ τ ∧ ∃ x, x ∈ U := fun U hU => mem_opF.1 ((hS U).1 (hMS U hU)).1
  obtain ⟨g, -, hg⟩ :=
    exists_fn (R := fun U σ => F₀ U σ ∨ F₁ U σ) M fun U hU => ((hS U).1 (hMS U hU)).2
  -- the open sets that decide the restriction to `n`
  let E : V → V → V → Prop :=
    fun n W U => W ⊆ U ∧ (∃ s, ∀ z, z ∈ W → rst (app f z) n = s) ∧ ∃ t, D W (app g U) n t
  have hE : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => E (f c) (g c) (h c) := fun h1 h2 h3 => by
    simp only [E]; prove_def
  let O : V → V := fun n => sUnion (sep τ fun W => ∃ U, U ∈ M ∧ E n W U)
  have hO : ∀ n x, x ∈ O n ↔ ∃ W, (W ∈ τ ∧ ∃ U, U ∈ M ∧ E n W U) ∧ x ∈ W := fun n x => by
    simp only [O]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  have hOd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => O (f c) := fun h1 => by
    simp only [O]; prove_def
  let N : V := lam omega fun n => X \ O n
  have hN : ∀ n, n ∈ (omega : V) → app N n = X \ O n := fun n hn => app_lam hn
  let Q : V := sUnion (sep M fun U => F₀ U (app g U))
  have hQ : ∀ x, x ∈ Q ↔ ∃ U, (U ∈ M ∧ F₀ U (app g U)) ∧ x ∈ U := fun x => by
    simp only [Q]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  refine ⟨Q, hτ.2.2.2 _ fun U hU => (hMP U ((mem_sep).1 hU).1).1, N,
    isFn_lam _, fun n hn W hW ⟨x, hx⟩ => ?_, fun x hx hxN => ?_⟩
  · -- the complement of `O n` is nowhere dense
    have hWP : W ∈ ℙ.P := mem_opF.2 ⟨hW, x, hx⟩
    obtain ⟨U', hU', hU'S⟩ := hSd W hWP
    obtain ⟨U, hU, x₁, hx₁, hx₁'⟩ := hMm U' hU'S
    have hI : U' ∩ U ∈ τ := hτ.2.2.1 _ _ (mem_opF.1 hU'.1).1 (hMP U hU).1
    obtain ⟨Z, hZ, hxZ, hZI, hZc⟩ := exists_const_rst hτ hf hI (mem_inter.2 ⟨hx₁, hx₁'⟩) hn
    have hZP : Z ∈ ℙ.P := mem_opF.2 ⟨hZ, x₁, hxZ⟩
    obtain ⟨H, hH⟩ := exists_generic ℙ hZP
    have hZU : Le ℙ.P ℙ.R Z U :=
      le_opF.2 ⟨hZP, mem_opF.2 (hMP U hU), fun z hz => (mem_inter.1 (hZI z hz)).2⟩
    have hUH : U ∈ H := H.up hH hZU
    have hn' := H.chkEmb.mem_omega_iff.2 hn
    have h1 : IsFunc (H.val (app g U)) omega (H.chkEmb α) :=
      (hg U hU).elim (fun h => (hF₀a _ _ h H hUH).1) fun h => (hF₁a _ _ h H hUH).1
    obtain ⟨t, -, ht⟩ := H.chkEmb.exists_fin_func hn (h1.rst (mem_omega_subset hn'))
    obtain ⟨Z₁, hZ₁, h2⟩ := hDb H _ _ _ ht
    obtain ⟨Z₂, -, h3, h4⟩ := H.dir hH hZ₁
    obtain ⟨h5, x₂, hx₂⟩ := mem_opF.1 h3.1
    have h6 : Z₂ ⊆ Z := (le_opF.1 h3).2.2
    refine ⟨Z₂, h5, ⟨x₂, hx₂⟩, fun z hz => (le_opF.1 hU').2.2 z (mem_inter.1 (hZI z (h6 z hz))).1,
      fun z hz hz' => ?_⟩
    rw [hN n hn, mem_sdiff] at hz'
    exact hz'.2 ((hO _ _).2 ⟨Z₂, ⟨h5, U, hU, fun z hz => (mem_inter.1 (hZI z (h6 z hz))).2,
      ⟨_, fun z hz => hZc z (h6 z hz)⟩, t, hDc _ _ _ _ _ h2 h4⟩, hz⟩)
  · -- outside these sets, membership in `A` is membership in `Q`
    have h1 : ∀ n, n ∈ (omega : V) → ∃ W, (W ∈ τ ∧ ∃ U, U ∈ M ∧ E n W U) ∧ x ∈ W := fun n hn => by
      by_contra h
      exact hxN n hn (by rw [hN n hn]; exact mem_sdiff.2 ⟨hx, fun h' => h ((hO _ _).1 h')⟩)
    obtain ⟨W₀, ⟨-, U, hU, hWU, -⟩, hxW₀⟩ := h1 ∅ empty_mem_omega
    have hxU := hWU x hxW₀
    have h2 : ∀ n, n ∈ (omega : V) →
        ∃ W, (W ∈ τ ∧ x ∈ W) ∧ W ⊆ U ∧ (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) ∧
          ∃ t, D W (app g U) n t := fun n hn => by
      obtain ⟨W, ⟨hW, U₁, hU₁, h2, ⟨s, h3⟩, h4⟩, hxW⟩ := h1 n hn
      obtain rfl := hMd U₁ U x hU₁ hU (h2 x hxW) hxU
      exact ⟨W, ⟨hW, hxW⟩, h2, fun z hz => (h3 z hz).trans (h3 x hxW).symm, h4⟩
    have hUτ := (hMP U hU).1
    have h3 : ∀ {T}, IsTreeOn T α →
        (∀ H : Generic ℙ, U ∈ H → IsBranch (H.chkEmb T) (H.chkEmb α) (gR H f) (H.val (app g U))) →
          app f x ∈ proj T α := fun hT' hB =>
      mem_proj_of_decided hf hUτ hB hx (D := fun W n t => D W (app g U) n t) (by prove_def)
        (fun W n t h H hH => hDa _ _ _ _ h H hH) h2
    have h4 : F₀ U (app g U) → app f x ∈ A := fun h => hT.proj₀ ▸ h3 hT.tree₀ (hF₀a _ _ h)
    rw [mem_pre, and_iff_right hx, hQ]
    refine ⟨fun h5 => ⟨U, ⟨hU, (hg U hU).resolve_right fun h6 => ?_⟩, hxU⟩,
      fun ⟨U₁, ⟨hU₁, h5⟩, hxU₁⟩ => ?_⟩
    · have h7 := h3 hT.tree₁ (hF₁a _ _ h6)
      rw [hT.proj₁] at h7
      exact (mem_sdiff.1 h7).2 h5
    · obtain rfl := hMd U₁ U x hU₁ hU hxU₁ hxU
      exact h4 h5

end Baire

section Supercompact

variable [Countable V] {δ A S T α : V}

/-- **Trees below a supercompact cardinal.** Let `δ` be supercompact, and let there be a proper class of Woodin
cardinals. If the trees `S` and `T` have the projections `A` and `ℝ \ A` and complement each other in the extensions by
the forcing notions in `V_δ`, then `A` is universally Baire: a failure of the property of Baire would reflect to a space
of filters on `Coll(ω, <κ)`, for some `κ < δ`. -/
theorem cr_isUB_of_supercompact (hδ : IsSupercompact δ) (hW : ManyWoodin V) (hA : A ⊆ Rl V)
    (h : ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs δ → SetModel.IsCompl ℙ A S T α) : IsUB A := by
  by_contra hUB
  obtain ⟨κ, τ, hκδ, hκ, hτ, hF⟩ := hδ.exists_failBP hW hA hUB
  refine hF ?_
  have hP := (levyCol κ).isPoset
  have hL : IsLim δ := hδ.isInacc.1.1
  have hBP : HasBP (spc (colP κ) (colR κ) τ) (opn (colP κ) (colR κ) τ)
      (pre (spc (colP κ) (colR κ) τ) (rdF (colP κ) (colR κ) τ) A) := by
    by_cases hX : ∃ x, x ∈ spc (colP κ) (colR κ) τ
    · refine cr_hasBP_of_isCompl isTop_opn (isContR_rdF hP) hX (h _ ?_)
      have h1 : colP κ ∈ Vs δ := colP_mem_Vs hL hδ.isInacc.2.1 hκδ
      exact isTrans_mem_Vs hL (fun U hU => mem_power.2 fun g hg => mem_power.2
        (mem_spc.1 ((mem_opn.1 (OpenForcing.mem_opP.1 hU).1).1 g hg)).1.1) (power_mem_Vs hL (power_mem_Vs hL h1))
    · refine ⟨_, isTop_opn.2.1, lam omega fun _ => ∅, isFn_lam _, fun k hk U hU hU' => ?_,
        fun x hx => (hX ⟨x, hx⟩).elim⟩
      rw [app_lam hk]
      exact ⟨U, hU, hU', Subset.refl _, fun x _ => notMem_empty x⟩
  obtain ⟨U, hU, N, -, h1, h2⟩ := hBP
  refine ⟨U, N, hU, fun k hk q hq => exists_avoid hP (h1 k hk) hq, fun g hg h3 => ?_⟩
  rw [← h2 g hg h3, mem_pre, and_iff_right hg, show app (rdF (colP κ) (colR κ) τ) g = _ from app_lam hg]

end Supercompact

section Codes

variable [Countable V] {δ : V}

omit [Countable V] in
/-- **Small stages of the collapse.** Let `δ` be inaccessible and let `G ⊆ Coll(ω, <δ)` be `V`-generic. An `ω`-sequence
of `V[G]` with values in `V` belongs to the models `V[G ∩ Coll(ω, <γ)]` for all large `γ < δ`. -/
theorem cr_exists_stage (hδ : IsInacc δ) (G : Generic (levyCol δ)) {F : G.Ext} (hF : IsFn F omega)
    (hv : ∀ n, n ∈ (omega : G.Ext) → ∃ v, app F n = G.chkEmb v) : ∃ γ, γ ∈ δ ∧ ∀ γ', γ' ∈ δ → γ ⊆ γ' →
      ∀ (h : Generic (levyCol γ')) (e : EndEmb h.Ext G.Ext), (∀ x, e (h.chkEmb x) = G.chkEmb x) →
        e h.gen = G.gen ∩ G.chkEmb (colP γ') → ∃ a, F = e a := by
  let j := G.chkEmb
  obtain ⟨B, hB⟩ := cr_exists_superset (e := j) (X := ran F) (fun a ha =>
    let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩) fun x hx => by
    obtain ⟨n, hn, rfl⟩ := hF.mem_ran_iff.1 hx
    exact hv n hn
  have hB : ∀ n, n ∈ (omega : G.Ext) → app F n ∈ j B := fun n hn => hB _ (hF.mem_ran_iff.2 ⟨n, hn, rfl⟩)
  obtain ⟨γ, T, hγ, hT, -, hTF⟩ := cr_exists_name hδ G (a := omega) (B := B) ⟨_, hδ.2.1, .refl _⟩ (y := F)
    fun n hn => hB _ (j.mem_omega_iff.2 hn)
  refine ⟨γ, hγ, fun γ' hγ' hγγ h e he heg =>
    ⟨sep (h.chkEmb (prod omega B)) fun w => ∃ q, q ∈ h.gen ∧ opair q w ∈ h.chkEmb T, ?_⟩⟩
  have hgen : ∀ q, q ∈ h ↔ q ∈ G ∧ q ∈ colP γ' := fun q => by
    rw [← h.chk_mem_gen (p := q), ← e.mem_iff, heg, mem_inter]
    change e (h.chkEmb q) ∈ _ ∧ e (h.chkEmb q) ∈ _ ↔ _
    rw [he]
    exact and_congr G.chk_mem_gen j.mem_iff
  have h1 : ∀ n v, n ∈ (omega : V) → ((∃ q, q ∈ h.gen ∧ opair q (h.chkEmb (opair n v)) ∈ h.chkEmb T) ↔
      app F (j n) = j v) := fun n v hn => by
    rw [← hTF n v hn]
    constructor
    · rintro ⟨q, hq, h2⟩
      obtain ⟨q, hq', rfl⟩ := h.mem_gen.1 hq
      exact ⟨q, ((hgen q).1 hq').1, h.chkEmb.mem_iff.1 (by rw [h.chkEmb.map_opair]; exact h2)⟩
    · rintro ⟨q, hq, h2⟩
      refine ⟨h.chkEmb q, h.chk_mem_gen.2 ((hgen q).2 ⟨hq, colP_mono hγγ _ (opair_mem_prod.1 (hT _ h2)).1⟩), ?_⟩
      rw [← h.chkEmb.map_opair]
      exact h.chkEmb.mem_iff.2 h2
  symm
  refine e.eq_of fun u => ?_
  rw [hF.mem_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨v, hv'⟩ := hv n hn
    have hvB := hB n hn
    obtain ⟨n, hn', rfl⟩ := j.exists_omega hn
    rw [hv', j.mem_iff] at hvB
    refine ⟨h.chkEmb (opair n v), (mem_sep).2 ⟨h.chkEmb.mem_iff.2 (opair_mem_prod.2 ⟨hn', hvB⟩),
      (h1 _ _ hn').2 hv'⟩, ?_⟩
    rw [he, G.chkEmb.map_opair, hv']
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw1, hw2⟩ := (mem_sep).1 hw
    obtain ⟨w, hw3, rfl⟩ := h.chkEmb.mem_map.1 hw1
    obtain ⟨n, v, hn, hv', rfl⟩ := mem_prod.1 hw3
    refine ⟨j n, j.mem_omega_iff.2 hn, ?_⟩
    rw [he, G.chkEmb.map_opair]
    exact congrArg (opair _) ((h1 _ _ hn).1 hw2).symm

omit [Countable V] in
/-- The sequences that give a tree belong to the models `V[G ∩ Coll(ω, <γ)]` for all large `γ < δ`. -/
theorem CrCode.exists_stage (hδ : IsInacc δ) (G : Generic (levyCol δ)) {E ν ρ : G.Ext}
    (hC : CrCode G.chkEmb (fun _ => True) E ν ρ) : ∃ γ, γ ∈ δ ∧ ∀ γ', γ' ∈ δ → γ ⊆ γ' →
      ∀ (h : Generic (levyCol γ')) (e : EndEmb h.Ext G.Ext), (∀ x, e (h.chkEmb x) = G.chkEmb x) →
        e h.gen = G.gen ∩ G.chkEmb (colP γ') → ∃ E' ν' ρ', E = e E' ∧ ν = e ν' ∧ ρ = e ρ' := by
  let j := G.chkEmb
  have hδO := hδ.1.1.1
  let C : V := prod omega (fins (prod omega omega))
  have hjC : j C = prod omega (fins (prod omega omega)) := by simp only [C]; simp
  obtain ⟨f, hf⟩ := cr_countable_fins V
  have hjf : IsInj (j f) (j C) omega := by rw [← j.map_omega]; exact j.isInj_iff.2 hf
  -- the characteristic function of `E`
  let F : G.Ext := lam omega fun n => sep (succ ∅) fun _ => ∃ w, w ∈ E ∧ app (j f) w = n
  have hF : ∀ w, w ∈ j C → ((∃ z, z ∈ app F (app (j f) w)) ↔ w ∈ E) := fun w hw => by
    rw [show app F (app (j f) w) = _ from app_lam (hjf.1.app_mem hw)]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨-, w', hw', h1⟩ := (mem_sep).1 hz
      have hw₁ : w' ∈ j C := by rw [hjC]; exact hC.sub _ hw'
      exact hjf.2 w' w hw₁ hw h1 ▸ hw'
    · exact fun hw' => ⟨∅, (mem_sep).2 ⟨mem_succ.2 (.inr rfl), w, hw', rfl⟩⟩
  obtain ⟨γ₁, hγ₁, h1⟩ := cr_exists_stage hδ G (F := F) (isFn_lam _) fun n hn => by
    rw [show app F n = _ from app_lam hn]
    by_cases h : ∃ w, w ∈ E ∧ app (j f) w = n
    · refine ⟨succ ∅, SetModel.ext fun z => ?_⟩
      rw [mem_sep, G.chkEmb.map_succ, G.chkEmb.map_empty]
      exact and_iff_left h
    · refine ⟨∅, SetModel.ext fun z => ?_⟩
      rw [mem_sep, G.chkEmb.map_empty]
      exact ⟨fun h' => (h h'.2).elim, fun h' => (notMem_empty z h').elim⟩
  obtain ⟨γ₂, hγ₂, h2⟩ := cr_exists_stage hδ G hC.enum.isFn fun n hn => by
    have h3 := hC.enum.app_mem hn
    rw [show fins (prod (omega : G.Ext) omega) = j (fins (prod omega omega)) by simp] at h3
    obtain ⟨v, -, hv⟩ := j.mem_map.1 h3
    exact ⟨v, hv⟩
  obtain ⟨γ₃, hγ₃, h3⟩ := cr_exists_stage hδ G hC.isFn fun n hn => let ⟨r, _, hr⟩ := hC.mem n hn; ⟨r, hr⟩
  refine ⟨γ₁ ∪ (γ₂ ∪ γ₃), hδO.union_mem hγ₁ (hδO.union_mem hγ₂ hγ₃), fun γ' hγ' hγγ h e he heg => ?_⟩
  obtain ⟨F', hF'⟩ := h1 γ' hγ' (fun z hz => hγγ z (mem_union.2 (.inl hz))) h e he heg
  obtain ⟨ν', hν'⟩ := h2 γ' hγ' (fun z hz => hγγ z (mem_union.2 (.inr (mem_union.2 (.inl hz))))) h e he heg
  obtain ⟨ρ', hρ'⟩ := h3 γ' hγ' (fun z hz => hγγ z (mem_union.2 (.inr (mem_union.2 (.inr hz))))) h e he heg
  refine ⟨sep (h.chkEmb C) fun w => ∃ z, z ∈ app F' (app (h.chkEmb f) w), ν', ρ', ?_, hν', hρ'⟩
  rw [e.map_sep (P' := fun w => ∃ z, z ∈ app F (app (j f) w)) fun w hw => ?_, he]
  · refine SetModel.ext fun w => ?_
    rw [mem_sep]
    exact ⟨fun hw => ⟨hjC ▸ hC.sub _ hw, (hF w (hjC ▸ hC.sub _ hw)).2 hw⟩, fun hw => (hF w hw.1).1 hw.2⟩
  · rw [hF', show j f = e (h.chkEmb f) from (he f).symm, ← e.map_app, ← e.map_app]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨z₀, hz₀, rfl⟩ := e.mem_map.1 hz
      exact ⟨z₀, hz₀⟩
    · rintro ⟨z, hz⟩; exact ⟨e z, e.mem_iff.2 hz⟩

/-- **Trees of a small stage of the collapse.** Let `δ` be supercompact, let there be a proper class of Woodin
cardinals, and let `G ⊆ Coll(ω, <δ)` be `V`-generic. Let `S` and `T` be trees on an ordinal in the model
`X = V[G ∩ Coll(ω, <γ)]`, `γ < δ`, whose projections in `V[G]` are a set `A` and `ℝ \ A`. Then `A` is universally Baire
in `V[G]`.

Every forcing notion of `X` in `V_δ` has generic filters in `V[G]`, where the projections of the trees cover the reals,
so the trees complement each other in the extensions of `X` by these forcing notions. Since `δ` is supercompact in `X`,
the projection of `S` in `X` is universally Baire, and `A` is its interpretation in `V[G]`. -/
theorem cr_isUB_of_stage (hδ : IsSupercompact δ) (hW : ManyWoodin V) (G : Generic (levyCol δ)) {γ : V} (hγ : γ ∈ δ)
    (k : Generic (levyCol γ)) (e : EndEmb k.Ext G.Ext) (he : ∀ x, e (k.chkEmb x) = G.chkEmb x) {θ S T : k.Ext}
    (hθ : IsOrd θ) (hS : IsTreeOn S θ) (hS' : IsTreeOn T θ)
    (h : proj (e T) (e θ) = Rl G.Ext \ proj (e S) (e θ)) : IsUB (proj (e S) (e θ)) := by
  have hδi := hδ.isInacc
  -- the trees complement each other in the extensions by the forcing notions in `V_δ`
  have hP : (levyCol γ).P ∈ Vs δ := colP_mem_Vs hδi.1.1 hδi.2.1 hγ
  have hsc := se_isSupercompact_chk k hδ hP
  have hl : CtblLevels e (EndEmb.id G.Ext) (k.chkEmb δ) := by
    refine ⟨hsc.isInacc.1.1, hsc.isInacc.2.1, fun ξ hξ => ⟨e (Vs ξ), ?_, rfl⟩⟩
    exact EndEmb.countable_of_sizeLt (e := e) (δ := k.chkEmb δ) (by rw [he]; exact cr_isOmega1_chk hδi G)
      (hsc.isInacc.sizeLt_Vs hξ)
  have hd : ∀ x, x ∈ proj S θ → x ∉ proj T θ := fun x hx hx' => by
    have h3 := (e.mem_proj_iff hS').2 hx'
    rw [h] at h3
    exact (mem_sdiff.1 h3).2 ((e.mem_proj_iff hS).2 hx)
  have hUB : IsUB (proj S θ) := by
    refine cr_isUB_of_supercompact hsc (ld_manyWoodin_ext hW k) (fun x hx => mem_Rl.2 (mem_proj.1 hx).1)
      fun ℙ hℙ => hl.isCompl hθ hS hS' hd (fun z hz => ?_) hℙ
    by_cases h3 : z ∈ proj (e S) (e θ)
    · exact .inl h3
    · exact .inr (h ▸ mem_sdiff.2 ⟨hz, h3⟩)
  -- the interpretation in `V[G]`
  obtain ⟨𝕋, K, F, hF⟩ := pr_exists_quotient e he
  have h4 : proj (K.chkEmb T) (K.chkEmb θ) = Rl K.Ext \ proj (K.chkEmb S) (K.chkEmb θ) := by
    refine (UP.compl_proj.map_iff F.toElementaryEmbedding ![K.chkEmb T, K.chkEmb S, K.chkEmb θ]).1 ?_
    change proj (F (K.chkEmb T)) (F (K.chkEmb θ)) = Rl G.Ext \ proj (F (K.chkEmb S)) (F (K.chkEmb θ))
    rw [hF, hF, hF]; exact h
  have h5 : proj (K.chkEmb S) (K.chkEmb θ) = Rl K.Ext \ proj (K.chkEmb T) (K.chkEmb θ) := by
    rw [h4]
    refine SetModel.ext fun x => ?_
    rw [mem_sdiff, mem_sdiff]
    exact ⟨fun hx => ⟨mem_Rl.2 (mem_proj.1 hx).1, fun hx' => hx'.2 hx⟩,
      fun hx => by_contra fun hx' => hx.2 ⟨hx.1, hx'⟩⟩
  have h6 := (remark4_1 hUB K).2.2 _ ⟨θ, S, T, hθ, hS, hS', rfl, (e.compl_proj hθ hS' hS h).symm, h5, rfl⟩
  have hU : UP.{u} fun _ (c : Fin 2 → _) => IsUB (proj (c 0) (c 1)) := by prove_up
  have h7 := (hU.map_iff F.toElementaryEmbedding ![K.chkEmb S, K.chkEmb θ]).2 h6
  change IsUB (proj (F (K.chkEmb S)) (F (K.chkEmb θ))) at h7
  rwa [hF, hF] at h7

omit [Countable V] in
/-- **The restriction of the collapse to a small stage**, as a generic filter with the embedding of its extension. -/
theorem cr_exists_restrict (hδ : IsOrd δ) (G : Generic (levyCol δ)) {γ : V} (hγ : γ ∈ δ) :
    ∃ (k : Generic (levyCol γ)) (e : EndEmb k.Ext G.Ext), (∀ x, e (k.chkEmb x) = G.chkEmb x) ∧
      e k.gen = G.gen ∩ G.chkEmb (colP γ) ∧ ∀ q, q ∈ k ↔ q ∈ G ∧ q ∈ colP γ := by
  let j := G.chkEmb
  obtain ⟨k, hk⟩ := G.exists_restrict_levyCol hδ hγ
  have hk' : IsImg j k (G.gen ∩ j (colP γ)) := fun u => by
    rw [mem_inter, G.mem_gen]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h3⟩; exact ⟨q, (hk q).2 ⟨hq, j.mem_iff.1 h3⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, ((hk q).1 hq).1, rfl⟩, j.mem_iff.2 ((hk q).1 hq).2⟩
  exact ⟨k, hk'.emb, hk'.emb_chk, hk'.emb_gen, hk⟩

/-- **Trees given by `ω`-sequences of elements of `V`.** Let `δ` be supercompact, let there be a proper class of Woodin
cardinals, and let `G ⊆ Coll(ω, <δ)` be `V`-generic. If `A` and `ℝ \ A` are, in `V[G]`, the projections of trees on an
ordinal that are given by `ω`-sequences of elements of `V`, then `A` is universally Baire in `V[G]`, since the sequences
belong to `V[G ∩ Coll(ω, <γ)]` for some `γ < δ`. -/
theorem cr_isUB_of_codes (hδ : IsSupercompact δ) (hW : ManyWoodin V) (G : Generic (levyCol δ)) {θ : V} (hθ : IsOrd θ)
    {E E' ν ν' ρ ρ' : G.Ext} (hC : CrCode G.chkEmb (fun _ => True) E ν ρ)
    (hC' : CrCode G.chkEmb (fun _ => True) E' ν' ρ')
    (h : proj (iniTree (G.chkEmb θ) (CrCond E' ν' ρ')) (G.chkEmb θ) =
      Rl G.Ext \ proj (iniTree (G.chkEmb θ) (CrCond E ν ρ)) (G.chkEmb θ)) :
    IsUB (proj (iniTree (G.chkEmb θ) (CrCond E ν ρ)) (G.chkEmb θ)) := by
  have hδi := hδ.isInacc
  have hδO := hδi.1.1.1
  let j := G.chkEmb
  obtain ⟨γ₁, hγ₁, h1⟩ := hC.exists_stage hδi G
  obtain ⟨γ₂, hγ₂, h2⟩ := hC'.exists_stage hδi G
  have hγ := hδO.union_mem hγ₁ hγ₂
  obtain ⟨k, e, he, heg, -⟩ := cr_exists_restrict hδO G hγ
  obtain ⟨E, ν, ρ, rfl, rfl, rfl⟩ := h1 _ hγ (fun z hz => mem_union.2 (.inl hz)) k e he heg
  obtain ⟨E', ν', ρ', rfl, rfl, rfl⟩ := h2 _ hγ (fun z hz => mem_union.2 (.inr hz)) k e he heg
  have hT : ∀ E ν ρ, iniTree (j θ) (CrCond (e E) (e ν) (e ρ)) = e (iniTree (k.chkEmb θ) (CrCond E ν ρ)) :=
    fun E ν ρ => by rw [e.map_iniTree_crCond, he]
  change proj (iniTree (j θ) _) (j θ) = Rl G.Ext \ proj (iniTree (j θ) _) (j θ) at h
  change IsUB (proj (iniTree (j θ) _) (j θ))
  rw [hT, hT] at h
  rw [hT]
  rw [← he θ] at h ⊢
  have ht : ∀ E ν ρ, IsTreeOn (iniTree (k.chkEmb θ) (CrCond E ν ρ)) (k.chkEmb θ) := fun E ν ρ =>
    isTreeOn_iniTree (by prove_def)
  exact cr_isUB_of_stage hδ hW G hγ k e he (k.chkEmb.isOrd_iff.2 hθ) (ht E ν ρ) (ht E' ν' ρ') h

end Codes

end Woodin2019
