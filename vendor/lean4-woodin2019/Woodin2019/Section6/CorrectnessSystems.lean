module

public import SetModel.Determinacy.WeakHomogeneity
public import SetModel.UniversallyBaire.Closure
public import Woodin2019.Section6.CorrectnessTrees

/-!
# Trees on ordinals for a universally Baire set and its complement

Let `V` have a proper class of Woodin cardinals, let `G` be `V`-generic, and let `N` be an inner model of `V` with the
`δ`-cover and the `δ`-approximation properties. A universally Baire set `A` of `V[G]` and its complement are the
projections of two trees `iniTree θ (CrCond E ν ρ)` on ordinals which complement each other in the extensions by a given
forcing notion. The sets `E` and `ν` are countable sets of finite sequences of numbers, and `ρ` is an `ω`-sequence of
elements of `N` (`cr_exists_isCompl`). Hence the trees belong to every transitive class model of `V[G]` that contains
these `ω`-sequences.

* `cr_exists_ordinal_tree`: the tree that projects to the complement of the set coded by a sequence of measures.
* `cr_exists_homogeneous_tree`: the tree that projects to the coded set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ ℙ' : ForcingNotion V} (G : Generic ℙ)

/-- A cardinal above the size of a level of the universe. -/
theorem cr_exists_smallCard {κ : V} (hκ : IsLim κ) (hω : omega ∈ κ) : ∃ μ, SmallCard μ ∧ SizeLt (Vs κ) μ := by
  obtain ⟨μ, hμc, hμm⟩ := exists_hartogs (Vs κ)
  refine ⟨μ, smallCard_hartogs (A := Vs κ) (leC_of_subset fun n hn => ord_mem_Vs hκ (hκ.1.trans hn hω))
    (leC_of_subset fun z hz => ?_) hμc.1 hμm, ?_⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz; exact opair_mem_Vs hκ ha hb
  · obtain ⟨β, hβ, h1, h2⟩ := exists_card (Vs κ)
    exact ⟨β, (hμm β).2 ⟨hβ.1, h2⟩, h1⟩

/-- An enumeration of the finite sequences of numbers. -/
theorem cr_exists_enum (V : Type u) [L.Structure V] [IsZFC V] : ∃ ν : V, IsFunc ν omega (fins (prod omega omega)) ∧
    ∀ s, s ∈ fins (prod (omega : V) omega) → ∃ j, j ∈ (omega : V) ∧ app ν j = s := by
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have hs := hω₁.smallCard
  have hω' : SizeLt (omega : V) ω₁ := SmallCard.of_countable hs (.refl _)
  obtain ⟨ν, hν, hν1, hν2⟩ :=
    exists_enum_omega ∅ (hω₁.sizeLt_iff.1 (fins_sizeLt hs (SmallCard.prod hs hω' hω')))
  exact ⟨ν, hν.isFunc fun n hn => (hν1 n hn).elim (fun h => h) fun h => by rw [h]; exact empty_mem_fins _, hν2⟩

/-- An index function for the elements of a set. -/
theorem cr_exists_index (S : V) : ∃ α π ρ : V, IsOrd α ∧ ∀ z, z ∈ S → app ρ z ∈ α ∧ app π (app ρ z) = z := by
  obtain ⟨α, π, hα, hπ, hran, -⟩ := exists_ordinal_enum S
  obtain ⟨ρ, -, hρ⟩ := exists_fn (R := fun z ξ => ξ ∈ α ∧ app π ξ = z) S fun z hz => by
    obtain ⟨ξ, hξ⟩ := mem_ran.1 (hran ▸ hz)
    obtain ⟨ξ', hξ', h1⟩ := hπ.mem_iff.1 hξ
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨ξ, hξ', rfl⟩
  exact ⟨α, π, ρ, hα, hρ⟩

/-- **The tree on ordinals of a countable system of measures**, whose projection is the complement of the coded set in
all extensions by a small forcing notion. -/
theorem cr_exists_ordinal_tree {N : V → Prop} {δ κ : V} (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover N δ) (ha : HasApprox N δ) (hκ : IsLim κ) (hδκ : δ ∈ κ) (hP' : ℙ'.P ∈ Vs κ)
    {σ E ν : G.Ext} (hσ : IsFunc σ omega (G.chkEmb (cms κ (Vs κ))))
    (hν : IsFunc ν omega (fins (prod omega omega)))
    (hν2 : ∀ s, s ∈ fins (prod (omega : G.Ext) omega) → ∃ j, j ∈ (omega : G.Ext) ∧ app ν j = s) :
    ∃ θ ρ, IsOrd θ ∧ IsFn ρ omega ∧ (∀ n, n ∈ (omega : G.Ext) → ∃ r, N r ∧ app ρ n = G.chkEmb r) ∧
      (∀ Y x, x ∈ proj (iniTree Y (CrCond E ν ρ)) Y → ¬ Coded σ E x) ∧
      ∀ (K : Generic ℙ') (j : EndEmb G.Ext K.Ext), (∀ a, j (G.chkEmb a) = K.chkEmb a) → ∀ x,
        IsFunc x omega omega → ¬ Coded (j σ) (j E) x →
          x ∈ proj (j (iniTree (G.chkEmb θ) (CrCond E ν ρ))) (j (G.chkEmb θ)) := by
  have hωκ : omega ∈ κ := hκ.1.trans hω hδκ
  obtain ⟨μ, hμ, hκμ⟩ := cr_exists_smallCard hκ hωκ
  have hμO : IsOrd μ := hμ.isOrd
  obtain ⟨θ, Cl, R, hr, hR⟩ := cr_exists_relations hN hδ hω hc ha hκ hδκ hμO.succ
    ((isOrd_empty.mem_succ_iff hμO).2 fun z hz => (notMem_empty z hz).elim)
  let S : G.Ext := G.chkEmb (funcs (Vs κ) (succ μ))
  obtain ⟨α, π, ρ₀, -, hρ₀⟩ := cr_exists_index S
  refine ⟨θ, crRho (G.chkEmb R) σ, hr.isOrd, isFn_lam _, fun n hn => ?_, fun Y x hx =>
    cr_not_coded hκ hωκ hr hσ hν2 hx, fun K j hj x hx hxE => ?_⟩
  · obtain ⟨D, hD, h2⟩ := G.chkEmb.mem_map.1 (hσ.app_mem (prl_mem (prl n)))
    obtain ⟨D', hD', h3⟩ := G.chkEmb.mem_map.1 (hσ.app_mem (prr_mem (prl n)))
    obtain ⟨m, hm, h4⟩ := G.chkEmb.exists_omega (prr_mem n)
    refine ⟨_, hR D D' m hD hD' hm, ?_⟩
    rw [crRho, app_lam hn, h2, h3, h4, ← G.chkEmb.map_opair, ← G.chkEmb.map_opair, ← G.chkEmb.map_app]
  · refine cr_mem_of_mem_proj₂ j hκ hωκ hr hσ (K.mem_proj₂ hκ hωκ hP' hμ hκμ
      (SmallCard.subset ((isTrans_Vs hκ.1) _ hP') hκμ) j hj hσ (Subset.refl S) hρ₀ hν hx fun e he h1 h2 => ?_)
    exact hxE ⟨e, he, h2, h1⟩

/-- **The homogeneous tree of a countable system of measures**, whose projection is the coded set. -/
theorem cr_exists_homogeneous_tree {κ : V} (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) {σ E : G.Ext}
    (hσ : IsFunc σ omega (G.chkEmb (cms κ (Vs κ)))) (hE : E ⊆ prod omega (fins (prod omega omega))) :
    ∃ α T : G.Ext, IsTreeOn T α ∧ (∀ x, x ∈ proj T α → Coded σ E x) ∧
      ∀ {X : Type u} [L.Structure X] [IsZFC X] (j : EndEmb G.Ext X) (x : X), IsFunc x omega omega →
        Coded (j σ) (j E) x → x ∈ proj (j T) (j α) := by
  let i := G.chkEmb
  have hYt := isTrans_Vs hκ.1
  obtain ⟨B, hB, hB'⟩ := G.exists_uniform hκ hω hP hσ
  obtain ⟨α, π, ρ, -, hρ⟩ := cr_exists_index (prod (prod omega omega) (i (Vs κ)))
  refine ⟨α, iniTree α (Cond₁ π E B), isTreeOn_iniTree (by prove_def), fun x hx =>
    exists_of_mem_proj₁ hE hB' hx, fun {X _ _} j x hx => ?_⟩
  rintro ⟨e, he, hcc, heE⟩
  have h3 : ∀ n, n ∈ (omega : X) → app (j B) (rst e (succ n)) ∈ app (j σ) (app e n) ∧
      app (j B) (rst e (succ n)) ⊆ j (i (Vs κ)) := fun n hn => by
    obtain ⟨n, hn', rfl⟩ := j.exists_omega hn
    have hn1 := succ_mem_omega hn'
    have hns : j n ∈ succ (j n) := mem_succ.2 (.inr rfl)
    obtain ⟨s, hs, h4⟩ :=
      j.exists_fin_func hn1 (t := rst e (j (succ n)))
        (by rw [j.map_omega]; exact he.rst (mem_omega_subset (j.mem_omega_iff.2 hn1)))
    rw [j.map_succ] at h4
    have h5 : app e (j n) = j (app s n) := by
      rw [j.map_app, ← h4, he.app_rst (mem_omega_subset (succ_mem_omega hn)) hns]
    rw [h4, h5, ← j.map_app, ← j.map_app, j.mem_iff, j.subset_iff]
    have h6 := hB n s hn' hs
    refine ⟨h6, ?_⟩
    obtain ⟨U, hU, h7⟩ :=
      i.mem_map.1 (hσ.app_mem (hs.app_mem (mem_succ.2 (.inr rfl) : n ∈ succ n)))
    rw [h7] at h6
    obtain ⟨Z, hZ, h8⟩ := i.mem_map.1 h6
    rw [h8]; exact i.subset_iff.2 ((mem_cms.1 hU).sub _ hZ)
  refine j.mem_proj₁ (i.isTrans_iff.2 hYt) (Subset.refl _) hρ hx he heE (fun n hn => (h3 n hn).2)
    (hcc _ fun n hn => ?_)
  rw [app_lam hn, app_lam hn]; exact (h3 n hn).1

theorem cr_proj_iniTree_mono {W : Type u} [L.Structure W] [IsZF W] {X : Type v} [L.Structure X] [IsZF X]
    (j : EndEmb W X) {C : W → W → W → Prop} (hC : DP fun c : Fin 3 → W => C (c 0) (c 1) (c 2)) {Y Y' : W}
    (h : Y ⊆ Y') {x : X} (hx : x ∈ proj (j (iniTree Y C)) (j Y)) : x ∈ proj (j (iniTree Y' C)) (j Y') := by
  obtain ⟨hx, y, hy, h1⟩ := mem_proj.1 hx
  refine mem_proj.2 ⟨hx, y, hy.isFn.isFunc fun n hn => j.subset_iff.2 h _ (hy.app_mem hn), fun n hn =>
    j.subset_iff.2 (fun z hz => ?_) _ (h1 n hn)⟩
  obtain ⟨n, hn, s, t, hs, ht, rfl, h2⟩ := (mem_iniTree hC).1 hz
  exact (mem_iniTree hC).2 ⟨n, hn, s, t, hs, ht.isFn.isFunc fun n hn => h _ (ht.app_mem hn), rfl, h2⟩

/-- The code of a tree on ordinals: `E` is a set of pairs of a number and a finite sequence of numbers, `ν` is a
sequence of finite sequences of numbers, and `ρ` is an `ω`-sequence of elements of the class `N` of `V`. -/
structure CrCode {U : Type u} [L.Structure U] [IsZF U] (k : EndEmb V U) (N : V → Prop) (E ν ρ : U) : Prop where
  sub : E ⊆ prod omega (fins (prod omega omega))
  enum : IsFunc ν omega (fins (prod omega omega))
  isFn : IsFn ρ omega
  mem : ∀ n, n ∈ (omega : U) → ∃ r, N r ∧ app ρ n = k r

/-- **Trees on ordinals for a universally Baire set and its complement.** Suppose that there is a proper class of Woodin
cardinals, and that `N` has the `δ`-cover and the `δ`-approximation properties. Let `A` be a universally Baire set of
`V[G]`, and let `𝕊` be a forcing notion of `V[G]`. Then `A` and `ℝ \\ A` are the projections of trees on an ordinal that
complement each other in the extensions of `V[G]` by `𝕊` and that are given by `ω`-sequences of elements of `N`. -/
theorem cr_exists_isCompl [Countable V] (hW : ManyWoodin V) {N : V → Prop} {δ : V} (hN : IsInnerModel N)
    (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ) {A : G.Ext} (hA : IsUB A)
    (𝕊 : ForcingNotion G.Ext) :
    ∃ (θ : V) (E E' ν ρ ρ' : G.Ext), IsOrd θ ∧ CrCode G.chkEmb N E ν ρ ∧ CrCode G.chkEmb N E' ν ρ' ∧
      SetModel.IsCompl 𝕊 A (iniTree (G.chkEmb θ) (CrCond E ν ρ)) (iniTree (G.chkEmb θ) (CrCond E' ν ρ'))
        (G.chkEmb θ) := by
  obtain ⟨ℙ', hℙ'⟩ := G.exists_iteration 𝕊
  -- the system of measures of a universally Baire set
  have key : ∀ {A : G.Ext}, IsUB A → ∃ κ, IsLim κ ∧ δ ∈ κ ∧ ℙ.P ∈ Vs κ ∧ ℙ'.P ∈ Vs κ ∧
      ((∀ x, x ∉ A) ∨ ∃ σ E : G.Ext, IsFunc σ omega (G.chkEmb (cms κ (Vs κ))) ∧
        E ⊆ prod omega (fins (prod omega omega)) ∧ ∀ x, IsFunc x omega omega → (x ∈ A ↔ Coded σ E x)) :=
      fun {A} hA => by
    let α : V := δ ∪ (rk ℙ'.P ∪ (rk ℙ.P ∪ rk ℙ.R))
    have hα : IsOrd α := hδ.1.1.union ((isOrd_rk _).union ((isOrd_rk _).union (isOrd_rk _)))
    obtain ⟨δ', hαδ, hδ'⟩ := hW α hα
    have hl : IsLim δ' := hδ'.hasStrongEmb.1.1.1
    have h1 : ∀ {β κ : V}, IsOrd β → β ⊆ α → IsOrd κ → α ∈ κ → β ∈ κ :=
      fun hβ h1 hκ h2 => hβ.mem_of_subset_of_mem hκ h1 h2
    have hP₁ : rk ℙ.P ⊆ α :=
      fun z hz => mem_union.2 (.inr (mem_union.2 (.inr (mem_union.2 (.inl hz)))))
    have hR₁ : rk ℙ.R ⊆ α :=
      fun z hz => mem_union.2 (.inr (mem_union.2 (.inr (mem_union.2 (.inr hz)))))
    have hP₂ : rk ℙ'.P ⊆ α := fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))
    obtain ⟨κ, hακ, hPκ, hκ, h2⟩ :=
      G.exists_measures hδ'.hasStrongEmb ((mem_Vs hl.1).2 (h1 (isOrd_rk _) hP₁ hl.1 hαδ))
        ((mem_Vs hl.1).2 (h1 (isOrd_rk _) hR₁ hl.1 hαδ)) hA hαδ
    exact ⟨κ, hκ, h1 hδ.1.1 (fun z hz => mem_union.2 (.inl hz)) hκ.1 hακ, hPκ,
      (mem_Vs hκ.1).2 (h1 (isOrd_rk _) hP₂ hκ.1 hακ), h2⟩
  obtain ⟨ν, hν, hν2⟩ := cr_exists_enum G.Ext
  -- the two trees of a universally Baire set
  have side : ∀ {A : G.Ext}, IsUB A → ∃ (θ : V) (E ρ α T : G.Ext), IsOrd θ ∧ CrCode G.chkEmb N E ν ρ ∧
      IsTreeOn T α ∧ (∀ Y x, x ∈ proj (iniTree Y (CrCond E ν ρ)) Y → x ∉ A) ∧ (∀ x, x ∈ proj T α → x ∈ A) ∧
        ∀ (K : Generic ℙ') (j : EndEmb G.Ext K.Ext), (∀ a, j (G.chkEmb a) = K.chkEmb a) → ∀ x,
          IsFunc x omega omega → x ∈ proj (j (iniTree (G.chkEmb θ) (CrCond E ν ρ))) (j (G.chkEmb θ)) ∨
            x ∈ proj (j T) (j α) := fun {A} hA => by
    obtain ⟨κ, hκ, hδκ, hP, hP', h1 | ⟨σ, E, hσ, hE, h1⟩⟩ := key hA
    · refine ⟨succ ∅, ∅, lam omega fun _ => ∅, ∅, ∅, isOrd_empty.succ, ⟨fun z hz => (notMem_empty z hz).elim, hν,
        isFn_lam _, fun n hn => ⟨∅, hN.empty, by rw [app_lam hn, G.chkEmb.map_empty]⟩⟩, ⟨fun z hz =>
          (notMem_empty z hz).elim, fun s t m h => (notMem_empty _ h).elim⟩, fun _ x _ => h1 x, fun x hx => ?_,
            fun K j _ x hx => .inl ?_⟩
      · obtain ⟨-, y, -, h2⟩ := mem_proj.1 hx
        exact (notMem_empty _ (h2 ∅ empty_mem_omega)).elim
      · refine j.mem_proj_iniTree (y := lam omega fun _ => ∅) (by prove_def) hx ((isFn_lam _).isFunc fun n hn => ?_)
          fun l s t _ _ _ _ _ j₁ j₂ n _ _ _ _ _ h2 => ?_
        · rw [app_lam hn, G.chkEmb.map_succ, G.chkEmb.map_empty, j.map_succ, j.map_empty]
          exact mem_succ.2 (.inr rfl)
        · exact (notMem_empty _ (h2 _ (mem_succ.2 (.inr rfl)))).elim
    · obtain ⟨θ, ρ, hθ, hρ, hρN, h2, h3⟩ :=
        cr_exists_ordinal_tree (ℙ' := ℙ') G hN hδ hω hc ha hκ hδκ hP' (E := E) hσ hν hν2
      obtain ⟨α, T, hT, h4, h5⟩ := cr_exists_homogeneous_tree G hκ (hκ.1.trans hω hδκ) hP hσ hE
      refine ⟨θ, E, ρ, α, T, hθ, ⟨hE, hν, hρ, hρN⟩, hT, fun Y x hx hxA =>
        h2 Y x hx ((h1 x (mem_proj.1 hx).1).1 hxA), fun x hx => (h1 x (mem_proj.1 hx).1).2 (h4 x hx),
          fun K j hj x hx => ?_⟩
      by_cases h6 : Coded (j σ) (j E) x
      · exact .inr (h5 j x hx h6)
      · exact .inl (h3 K j hj x hx h6)
  obtain ⟨θ', E', ρ', α', T', hθ', hC', hT', h1', h2', h3'⟩ := side hA
  obtain ⟨θ, E, ρ, α, T, hθ, hC, hT, h1, h2, h3⟩ := side hA.compl
  have hθθ := hθ.union hθ'
  have ht : ∀ E ρ, IsTreeOn (iniTree (G.chkEmb (θ ∪ θ')) (CrCond E ν ρ)) (G.chkEmb (θ ∪ θ')) := fun E ρ =>
    isTreeOn_iniTree (by prove_def)
  refine ⟨θ ∪ θ', E, E', ν, ρ, ρ', hθθ, hC, hC', IsCompl.of_forall hA.1 (G.chkEmb.isOrd_iff.2 hθθ) (ht _ _)
    (ht _ _) (fun x hx => ?_) (fun x hx => h1' _ x hx) fun H x hx => ?_⟩
  · by_contra hxA
    exact h1 _ x hx (mem_sdiff.2 ⟨mem_Rl.2 (mem_proj.1 hx).1, hxA⟩)
  · obtain ⟨K, e', he'⟩ := hℙ' H
    let j : EndEmb G.Ext K.Ext := e'.comp H.chkEmb
    have hx' : IsFunc (e' x) omega omega := e'.isReal_iff.2 hx
    have h4 : ∀ E ρ, e' x ∈ proj (j (iniTree (G.chkEmb (θ ∪ θ')) (CrCond E ν ρ))) (j (G.chkEmb (θ ∪ θ'))) →
        x ∈ proj (H.chkEmb (iniTree (G.chkEmb (θ ∪ θ')) (CrCond E ν ρ))) (H.chkEmb (G.chkEmb (θ ∪ θ'))) :=
      fun E ρ h => (e'.mem_proj_iff (H.chkEmb.isTreeOn (ht E ρ))).1 h
    have h5 : G.chkEmb θ ⊆ G.chkEmb (θ ∪ θ') := G.chkEmb.subset_iff.2 fun z hz => mem_union.2 (.inl hz)
    have h5' : G.chkEmb θ' ⊆ G.chkEmb (θ ∪ θ') := G.chkEmb.subset_iff.2 fun z hz => mem_union.2 (.inr hz)
    rcases h3 K j he' _ hx' with h6 | h6
    · exact .inl (h4 _ _ (cr_proj_iniTree_mono j (by prove_def) h5 h6))
    rcases h3' K j he' _ hx' with h7 | h7
    · exact .inr (h4 _ _ (cr_proj_iniTree_mono j (by prove_def) h5' h7))
    obtain ⟨y, h8, h9⟩ := (j.disjoint_proj hT hT').1 ⟨_, h6, h7⟩
    exact ((mem_sdiff.1 (h2 y h8)).2 (h2' y h9)).elim

end Woodin2019
