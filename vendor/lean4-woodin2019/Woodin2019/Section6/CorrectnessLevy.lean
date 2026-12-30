module

public import SetModel.Forcing.Descent
public import SetModel.Forcing.SymmetricCollapse
public import SetModel.Reflection.SymmetricLevel
public import SetModel.StationaryTower.OmegaClosed
public import Woodin2019.Section6.BukovskyNewSubset

/-!
# The Levy collapse of an inaccessible cardinal

Let `δ` be an inaccessible cardinal and let `G ⊆ Coll(ω, <δ)` be `V`-generic.

* `cr_exists_name`: a function in `V[G]` with values in `V` whose domain is a set of `V` of size less than
  `δ` has a name of size less than `δ` for `Coll(ω, <γ)`, for some `γ < δ`.
* `cr_isOmega1_chk`: the cardinal `δ` is `ω₁` in `V[G]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.Descent

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V}

/-- **Closure points.** For a definable relation `Q` and a set `a` of size less than `δ` there is `γ < δ`
such that every condition of `Coll(ω, <γ)` that has an extension `q` with `Q q n` has one in
`Coll(ω, <γ)`, for each `n ∈ a`. -/
theorem cr_exists_closure_point (hδ : IsInacc δ) {a : V} (ha : SizeLt a δ) {Q : V → V → Prop}
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) : ∃ γ, γ ∈ δ ∧ ∀ p, p ∈ colP γ →
      ∀ n, n ∈ a → (∃ q, q ∈ colP δ ∧ p ⊆ q ∧ Q q n) → ∃ q, q ∈ colP γ ∧ p ⊆ q ∧ Q q n := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  have hs := hδ.smallCard
  have hlim : IsLim δ := hδ.1.1
  obtain ⟨θ, -, hθ⟩ := exists_fn (R := fun x y => y ∈ δ ∧ succ x ⊆ y ∧
      ∀ p, p ∈ colP x → ∀ n, n ∈ a → (∃ q, q ∈ colP δ ∧ p ⊆ q ∧ Q q n) →
        ∃ q, q ∈ colP y ∧ p ⊆ q ∧ Q q n) δ (fun x hx => by
    obtain ⟨g, -, hg⟩ := exists_fn (R := fun z y =>
        y ∈ δ ∧ ((∃ q, q ∈ colP δ ∧ pfst z ⊆ q ∧ Q q (psnd z)) →
          ∃ q, q ∈ colP y ∧ pfst z ⊆ q ∧ Q q (psnd z))) (prod (colP x) a) (fun z _ => by
      by_cases h : ∃ q, q ∈ colP δ ∧ pfst z ⊆ q ∧ Q q (psnd z)
      · obtain ⟨q, hq, h1⟩ := h
        obtain ⟨α, hα, h2⟩ := exists_mem_colP hlim hq
        exact ⟨α, hα, fun _ => ⟨q, h2, h1⟩⟩
      · exact ⟨x, hx, fun h' => (h h').elim⟩) (by prove_def)
    obtain ⟨β, hβ, h1⟩ := SmallCard.bounded hs (SmallCard.prod hs (hδ.sizeLt_colP hx) ha)
      (F := app g) (by prove_def) fun z hz => (hg z hz).1
    refine ⟨succ x ∪ β, hlim.1.union_mem (hlim.2.2 _ hx) hβ, fun z hz => mem_union.2 (.inl hz),
      fun p hp n hn h => ?_⟩
    have hz : opair p n ∈ prod (colP x) a := opair_mem_prod.2 ⟨hp, hn⟩
    obtain ⟨q, h2, h3⟩ := (hg _ hz).2 (by simpa using h)
    simp only [pfst_opair, psnd_opair] at h3
    exact ⟨q, colP_mono (fun w hw => mem_union.2 (.inr ((hlim.1.mem hβ).trans hw (h1 _ hz))))
      _ h2, h3⟩) (by prove_def)
  obtain ⟨C, hCm, hCl, hCθ⟩ :=
    hδ.exists_closed_lim (θ := app θ) (by prove_def) fun x hx => (hθ x hx).1
  have hCδ := hlim.1.1 C hCm
  refine ⟨C, hCm, fun p hp n hn h => ?_⟩
  obtain ⟨x, hx, hpx⟩ := exists_mem_colP hCl hp
  obtain ⟨q, hq, h1⟩ := (hθ x (hCδ x hx)).2.2 p hpx n hn h
  exact ⟨q, colP_mono (hCl.1.1 _ (hCθ x hx)) _ hq, h1⟩

/-- **Small names.** Let `y ∈ V[G]` be a function on `a` with values in `B`, where `a, B ∈ V` and `a` has
size less than `δ`. There are `γ < δ` and a set `T ⊆ Coll(ω, <γ) × (a × B)` of `V` of size less than `δ` such
that `y(n) = v` if and only if `(q, (n, v)) ∈ T` for some `q ∈ G`. -/
theorem cr_exists_name (hδ : IsInacc δ) (G : Generic (levyCol δ)) {a B : V} (ha : SizeLt a δ)
    {y : G.Ext} (hy : ∀ n, n ∈ a → app y (G.chkEmb n) ∈ G.chkEmb B) :
    ∃ γ T, γ ∈ δ ∧ T ⊆ prod (colP γ) (prod a B) ∧ SizeLt T δ ∧
      ∀ n v, n ∈ a → ((∃ q, q ∈ G ∧ opair q (opair n v) ∈ T) ↔
        app y (G.chkEmb n) = G.chkEmb v) := by
  have hδO : IsOrd δ := hδ.1.1.1
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := G.exists_decides y
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => Q (f c) (g c) (h c) := fun hf hg hh =>
    hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨γ, hγ, hγQ⟩ := cr_exists_closure_point hδ ha (Q := fun q n => ∃ v, Q q n v) (by prove_def)
  have hγδ := hδO.1 γ hγ
  -- the conditions of `Coll(ω, <γ)` decide the values
  have hdec : ∀ n, n ∈ a → ∃ q, q ∈ G ∧ q ∈ colP γ ∧ ∃ v, Q q n v := fun n hn => by
    obtain ⟨q, hq, h1⟩ := G.meets' (D := fun q => q ∈ colP δ ∧ ((∃ v, Q (q ∩ colS γ) n v) ∨
        ¬ ∃ r, r ∈ colP δ ∧ q ∩ colS γ ⊆ r ∧ ∃ v, Q r n v)) (by prove_def) fun q hq => by
      by_cases h1 : ∃ r, r ∈ colP δ ∧ q ∩ colS γ ⊆ r ∧ ∃ v, Q r n v
      · obtain ⟨r, hr, h2, h3⟩ := hγQ _ (inter_colS_mem hq γ) n hn h1
        have h4 := union_mem_colP (hδO.mem hγ) hγδ hr (Subset.refl _) hq h2
        refine ⟨r ∪ q, le_colR.2 ⟨h4, hq, fun z hz => mem_union.2 (.inr hz)⟩, h4, .inl ?_⟩
        rwa [show (r ∪ q) ∩ colS γ = r from SetModel.ext fun z =>
          ⟨fun hz => (mem_union.1 (mem_inter.1 hz).1).elim (fun h => h) fun h5 =>
            h2 z (mem_inter.2 ⟨h5, (mem_inter.1 hz).2⟩),
            fun hz => mem_inter.2 ⟨mem_union.2 (.inl hz), colP_subset hr hz⟩⟩]
      · exact ⟨q, (levyCol δ).isPoset.refl hq, hq, .inr h1⟩
    have hqγ := inter_colS_mem h1.1 γ
    have h2 : q ∩ colS γ ∈ G :=
      G.up hq (le_colR.2 ⟨h1.1, colP_mono hγδ _ hqγ, fun z hz => (mem_inter.1 hz).1⟩)
    rcases h1.2 with h3 | h3
    · exact ⟨_, h2, hqγ, h3⟩
    · obtain ⟨v, -, h4⟩ := G.chkEmb.mem_map.1 (hy n hn)
      obtain ⟨r, hr, h5⟩ := (hQ1 n v).2 h4
      obtain ⟨t, ht, h6, h7⟩ := G.dir hr h2
      exact (h3 ⟨t, G.mem_P ht, (le_colR.1 h7).2.2, v, hQ2 _ _ _ _ h5 h6⟩).elim
  let T : V := sep (prod (colP γ) (prod a B)) fun w =>
    Q (pfst w) (pfst (psnd w)) (psnd (psnd w)) ∧
      ∀ v, Q (pfst w) (pfst (psnd w)) v → v = psnd (psnd w)
  have hT : ∀ q n v, opair q (opair n v) ∈ T ↔ (q ∈ colP γ ∧ n ∈ a ∧ v ∈ B) ∧
      Q q n v ∧ ∀ v', Q q n v' → v' = v := fun q n v => by
    rw [show opair q (opair n v) ∈ T ↔ _ from mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]
  refine ⟨γ, T, hγ, fun w hw => ((mem_sep).1 hw).1, ?_, fun n v hn => ?_⟩
  · obtain ⟨c, -, hc⟩ := exists_fn (R := fun z v => ∀ v', opair (pfst z) (opair (psnd z) v') ∈ T →
        v' = v) (prod (colP γ) a) fun z _ => by
      by_cases h : ∃ v', opair (pfst z) (opair (psnd z) v') ∈ T
      · obtain ⟨v, hv⟩ := h
        exact ⟨v, fun v' hv' => ((hT _ _ _).1 hv).2.2 v' ((hT _ _ _).1 hv').2.1⟩
      · exact ⟨∅, fun v' hv' => (h ⟨v', hv'⟩).elim⟩
    refine SmallCard.subset (y := repl (prod (colP γ) a) fun z =>
      opair (pfst z) (opair (psnd z) (app c z))) (fun w hw => ?_)
      (SmallCard.repl (by prove_def) (hδ.smallCard.prod (hδ.sizeLt_colP hγ) ha))
    obtain ⟨q, z, h1, h2, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
    obtain ⟨n, v, h3, h4, rfl⟩ := mem_prod.1 h2
    have h5 : opair q n ∈ prod (colP γ) a := opair_mem_prod.2 ⟨h1, h3⟩
    refine (mem_repl).2 ⟨_, h5, ?_⟩
    rw [← hc _ h5 v (by simpa using hw), pfst_opair, psnd_opair]
  · constructor
    · rintro ⟨q, hq, h⟩
      exact (hQ1 n v).1 ⟨q, hq, ((hT _ _ _).1 h).2.1⟩
    · intro h
      obtain ⟨q, hq, hqγ, v', h1⟩ := hdec n hn
      obtain rfl : v' = v := G.chkEmb.inj (((hQ1 n v').1 ⟨q, hq, h1⟩).symm.trans h)
      exact ⟨q, hq, (hT _ _ _).2 ⟨⟨hqγ, hn, G.chkEmb.mem_iff.1 (h ▸ hy n hn)⟩, h1,
        fun v'' h2 => G.chkEmb.inj (((hQ1 n v'').1 ⟨q, hq, h2⟩).symm.trans h)⟩⟩

/-- The ordinals less than `δ` are countable in `V[G]`. -/
theorem cr_chk_leC_omega (hδ : IsLim δ) (G : Generic (levyCol δ)) {β : V} (hβ : β ∈ δ) :
    G.chkEmb β ≼ᶜ omega := by
  by_cases h0 : ∃ ξ, ξ ∈ β
  swap
  · exact leC_of_subset fun x hx => by
      obtain ⟨y, hy, -⟩ := G.chkEmb.mem_map.1 hx; exact (h0 ⟨y, hy⟩).elim
  -- the generic function at the coordinate `β`
  have hf : ∀ ξ, ξ ∈ β → ∃ n p, n ∈ (omega : V) ∧ p ∈ G ∧ opair (opair β n) ξ ∈ p := fun ξ hξ => by
    obtain ⟨p, hp, n, hn, h⟩ := G.meets' (D := fun p => ∃ n, n ∈ (omega : V) ∧
        opair (opair β n) ξ ∈ p) (by prove_def) fun p hp => by
      obtain ⟨m, hm, h1, -⟩ := exists_isGap hp β
      have h2 := insert_mem_colP hp hβ hm hξ (hδ.1.trans hξ hβ) h1
      exact ⟨_, le_colR.2 ⟨h2, hp, fun z hz => mem_union.2 (.inl hz)⟩, m, hm,
        mem_union.2 (.inr (mem_upair.2 (.inl rfl)))⟩
    exact ⟨n, p, hn, hp, h⟩
  have hdef : DP fun c : Fin 2 → G.Ext => ∃ p, p ∈ G.gen ∧ opair (opair (G.chkEmb β) (c 0)) (c 1) ∈ p := by
    prove_def
  have huniq : ∀ n, n ∈ (omega : G.Ext) → ∀ x y,
      (∃ p, p ∈ G.gen ∧ opair (opair (G.chkEmb β) n) x ∈ p) →
      (∃ p, p ∈ G.gen ∧ opair (opair (G.chkEmb β) n) y ∈ p) → x = y := by
    rintro n - x y ⟨p, hp, h1⟩ ⟨q, hq, h2⟩
    obtain ⟨p, hp', rfl⟩ := G.mem_gen.1 hp
    obtain ⟨q, hq', rfl⟩ := G.mem_gen.1 hq
    obtain ⟨a, x, h3, h4, rfl⟩ := G.chkEmb.opair_mem.1 h1
    obtain ⟨b, y, h5, h6, rfl⟩ := G.chkEmb.opair_mem.1 h2
    obtain rfl := G.chkEmb.inj (h4.symm.trans h6)
    obtain ⟨r, hr, h7, h8⟩ := G.dir hp' hq'
    exact congrArg _ ((mem_colP.1 (G.mem_P hr)).2.1 a x y ((le_colR.1 h7).2.2 _ h3)
      ((le_colR.1 h8).2.2 _ h5))
  obtain ⟨ξ₀, hξ₀⟩ := h0
  classical
  obtain ⟨f, -, hf'⟩ := exists_fn (R := fun n x => ∀ y,
    (∃ p, p ∈ G.gen ∧ opair (opair (G.chkEmb β) n) y ∈ p) → y = x) (omega : G.Ext) fun n hn => by
      by_cases h : ∃ y p, p ∈ G.gen ∧ opair (opair (G.chkEmb β) n) y ∈ p
      · obtain ⟨y, hy⟩ := h; exact ⟨y, fun z hz => huniq n hn z y hz hy⟩
      · exact ⟨∅, fun z hz => (h ⟨z, hz⟩).elim⟩
  refine (leC_of_subset fun x hx => ?_).trans (repl_leC omega (F := app f))
  obtain ⟨ξ, hξ, rfl⟩ := G.chkEmb.mem_map.1 hx
  obtain ⟨n, p, hn, hp, h⟩ := hf ξ hξ
  have hn' := G.chkEmb.mem_omega_iff.2 hn
  refine (mem_repl).2 ⟨_, hn', hf' _ hn' _ ⟨_, G.chk_mem_gen.2 hp, ?_⟩⟩
  rw [← G.chkEmb.map_opair, ← G.chkEmb.map_opair]
  exact G.chkEmb.mem_iff.2 h

/-- The cardinal `δ` is regular in `V[G]`. -/
theorem cr_isReg_chk (hδ : IsInacc δ) (G : Generic (levyCol δ)) : IsReg (G.chkEmb δ) := by
  refine ⟨G.chkEmb.isLim_iff.2 hδ.1.1, fun α hα f hf => ?_⟩
  obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
  obtain ⟨γ, T, hγ, hT, hTs, h⟩ := cr_exists_name hδ G (a := α) (B := δ) ⟨α, hα', .refl _⟩ (y := f)
    fun n hn => hf.app_mem (G.chkEmb.mem_iff.2 hn)
  obtain ⟨β, hβ, h1⟩ := hδ.smallCard.bounded hTs (F := fun w => psnd (psnd w)) (by prove_def)
    fun w hw => by
      obtain ⟨q, z, -, h2, rfl⟩ := mem_prod.1 (hT w hw)
      obtain ⟨n, v, -, h3, rfl⟩ := mem_prod.1 h2
      simpa using h3
  refine ⟨G.chkEmb β, G.chkEmb.mem_iff.2 hβ, fun ξ hξ => ?_⟩
  obtain ⟨n, hn, rfl⟩ := G.chkEmb.mem_map.1 hξ
  obtain ⟨v, -, hv⟩ := G.chkEmb.mem_map.1 (hf.app_mem hξ)
  obtain ⟨q, -, h2⟩ := (h n v hn).2 hv
  rw [hv]
  simpa using G.chkEmb.mem_iff.2 (h1 _ h2)

/-- **The Levy collapse of `δ` to `ω₁`.** Let `δ` be an inaccessible cardinal and let `G ⊆ Coll(ω, <δ)` be
`V`-generic. Then `δ` is `ω₁` in `V[G]`. -/
theorem cr_isOmega1_chk (hδ : IsInacc δ) (G : Generic (levyCol δ)) : IsOmega1 (G.chkEmb δ) := by
  have h := cr_isReg_chk hδ G
  refine ⟨h.1.1, fun α => ⟨fun hα => ⟨h.1.1.mem hα, ?_⟩, fun ⟨hα, h1⟩ => ?_⟩⟩
  · obtain ⟨β, hβ, rfl⟩ := G.chkEmb.mem_map.1 hα
    exact cr_chk_leC_omega hδ.1.1 G hβ
  · refine (hα.mem_or_subset h.1.1).resolve_right fun h2 => ?_
    refine h.isCard.2 omega ?_ ((leC_of_subset h2).trans h1)
    rw [← G.chkEmb.map_omega]
    exact G.chkEmb.mem_iff.2 hδ.2.1

end Woodin2019
