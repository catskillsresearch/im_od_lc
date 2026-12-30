module

public import SetModel.Forcing.Distributive
public import SetModel.Reflection.PointedCodes
public import Woodin2019.Basic.Cardinals

/-!
# The collapse of a set to `ω₁`

* `crCol κ X`: the forcing notion `Coll(κ, X)` of the functions from an ordinal less than `κ` to `X`, ordered by
  extension. For `κ = ω₁` it is the dense set of the conditions of the partial functions with countable domains
  whose domain is an ordinal.
* `crCol_dirClosed`: for a regular cardinal `κ` the union of a directed set of fewer than `κ` conditions is a
  condition; so for `κ = ω₁` the forcing notion adds no `ω`-sequences (`crCol_seq`).
* `crCol_onto`: a generic filter gives a function from `κ` onto `X`, without the axiom of choice.
* `map_crCol`: a transitive submodel that contains the countable sequences of its elements computes
  `Coll(ω₁, X)` correctly.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {κ X : V}

/-- The conditions of `Coll(κ, X)`: the functions from an ordinal `α < κ` to `X`. The clause `p = ∅` matters only
for `κ = ∅`. -/
noncomputable def crColP (κ X : V) : V :=
  sep (power (prod κ X)) fun p => p = ∅ ∨ ∃ α, α ∈ κ ∧ IsFunc p α X

@[defn] protected theorem DT.crColP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => crColP (f c) (g c) := by unfold Woodin2019.crColP; prove_def

/-- The order of `Coll(κ, X)`. -/
noncomputable def crColR (κ X : V) : V :=
  sep (prod (crColP κ X) (crColP κ X)) fun z => psnd z ⊆ pfst z

theorem le_crColR {q p : V} : Le (crColP κ X) (crColR κ X) q p ↔
    q ∈ crColP κ X ∧ p ∈ crColP κ X ∧ p ⊆ q := by
  rw [Le, crColR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨h1, h2⟩, h3⟩⟩

/-- The forcing notion `Coll(κ, X)`: the functions from an ordinal less than `κ` to `X`, ordered by extension. -/
noncomputable def crCol (κ X : V) : ForcingNotion V where
  P := crColP κ X
  R := crColR κ X
  isPoset := ⟨⟨∅, (mem_sep).2 ⟨mem_power.2 fun z hz => (notMem_empty z hz).elim, .inl rfl⟩⟩,
    fun p hp => le_crColR.2 ⟨hp, hp, Subset.refl _⟩, fun p q r h h' => by
      obtain ⟨h1, -, h2⟩ := le_crColR.1 h
      obtain ⟨-, h3, h4⟩ := le_crColR.1 h'
      exact le_crColR.2 ⟨h1, h3, fun x hx => h2 x (h4 x hx)⟩⟩

theorem mem_crColP (hκ : IsLim κ) {p : V} : p ∈ crColP κ X ↔ ∃ α, α ∈ κ ∧ IsFunc p α X := by
  have h0 : ∅ ∈ κ := by
    obtain ⟨α, hα⟩ := hκ.2.1
    exact (isOrd_empty.mem_or_subset hκ.1).resolve_right fun h => notMem_empty α (h α hα)
  rw [crColP, mem_sep]
  constructor
  · rintro ⟨-, rfl | h⟩
    · exact ⟨∅, h0, fun z hz => (notMem_empty z hz).elim, fun a ha => (notMem_empty a ha).elim⟩
    · exact h
  · rintro ⟨α, hα, h⟩
    refine ⟨mem_power.2 fun z hz => ?_, .inr ⟨α, hα, h⟩⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h.1 z hz)
    exact opair_mem_prod.2 ⟨hκ.1.trans ha hα, hb⟩

/-- A condition can be extended to a larger domain, with a given value at its domain. -/
theorem crColP_extend (hκ : IsLim κ) {p α β x : V} (hp : IsFunc p α X) (hα : α ∈ κ) (hβ : β ∈ κ)
    (hx : x ∈ X) : ∃ q, q ∈ crColP κ X ∧ p ⊆ q ∧ opair α x ∈ q ∧ ∃ y, opair β y ∈ q := by
  have hαO := hκ.1.mem hα
  have hβO := hκ.1.mem hβ
  let γ : V := succ α ∪ succ β
  have hγ : γ ∈ κ := hκ.1.union_mem (hκ.2.2 _ hα) (hκ.2.2 _ hβ)
  have hγO := hκ.1.mem hγ
  have hαγ : α ⊆ γ := fun z hz => mem_union.2 (.inl (mem_succ.2 (.inl hz)))
  let q : V := p ∪ sep (prod γ (upair x x)) fun z => pfst z ∉ α
  have hq : ∀ a b, opair a b ∈ q ↔ opair a b ∈ p ∨ (a ∈ γ ∧ b = x) ∧ a ∉ α := fun a b => by
    simp only [q]
    rw [mem_union, mem_sep, opair_mem_prod, pfst_opair, mem_upair, or_self]
  have hqf : IsFunc q γ X := by
    refine ⟨fun z hz => ?_, fun a ha => ?_⟩
    · rcases mem_union.1 hz with h | h
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hp.1 z h)
        exact opair_mem_prod.2 ⟨hαγ a ha, hb⟩
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 h).1
        rw [mem_upair, or_self] at hb
        exact opair_mem_prod.2 ⟨ha, hb ▸ hx⟩
    · by_cases h : a ∈ α
      · obtain ⟨b, hb, h1⟩ := hp.2 a h
        exact ⟨b, (hq a b).2 (.inl hb), fun b' hb' =>
          h1 b' (((hq a b').1 hb').resolve_right fun h2 => h2.2 h)⟩
      · refine ⟨x, (hq a x).2 (.inr ⟨⟨ha, rfl⟩, h⟩), fun b' hb' => ?_⟩
        exact ((hq a b').1 hb').elim (fun h2 => (h (opair_mem_prod.1 (hp.1 _ h2)).1).elim)
          fun h2 => h2.1.2
  refine ⟨q, (mem_crColP hκ).2 ⟨γ, hγ, hqf⟩, fun z hz => mem_union.2 (.inl hz),
    (hq α x).2 (.inr ⟨⟨mem_union.2 (.inl (mem_succ.2 (.inr rfl))), rfl⟩, mem_irrefl α⟩), ?_⟩
  obtain ⟨b, hb, -⟩ := hqf.2 β (mem_union.2 (.inr (mem_succ.2 (.inr rfl))))
  exact ⟨b, hb⟩

/-- A generic filter on `Coll(κ, X)` gives a function from `κ` onto `X`. -/
theorem crCol_onto (hκ : IsLim κ) (hX : ∃ x, x ∈ X) (G : Generic (crCol κ X)) :
    ∃ k : G.Ext, IsFunc k (G.chkEmb κ) (G.chkEmb X) ∧
      ∀ x, x ∈ G.chkEmb X → ∃ a, a ∈ G.chkEmb κ ∧ app k a = x := by
  let i := G.chkEmb
  have hG : ∀ {p}, p ∈ G → ∃ α, α ∈ κ ∧ IsFunc p α X := fun hp => (mem_crColP hκ).1 (G.mem_P hp)
  have hmem : ∀ {j z : G.Ext},
      opair j z ∈ sUnion G.gen ↔ ∃ p, p ∈ G ∧ ∃ j' z', opair j' z' ∈ p ∧ j = i j' ∧ z = i z' :=
      fun {j z} => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
      exact ⟨p, hp, i.opair_mem.1 h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨i p, G.mem_gen.2 ⟨p, hp, rfl⟩, i.opair_mem.2 h⟩
  have hagree : ∀ {p q j a b}, p ∈ G → q ∈ G → opair j a ∈ p → opair j b ∈ q → a = b :=
      fun hp hq h h' => by
    obtain ⟨r, hr, h1, h2⟩ := G.dir hp hq
    obtain ⟨α, -, h3⟩ := hG hr
    have h4 := (le_crColR.1 h1).2.2 _ h
    have h5 := (le_crColR.1 h2).2.2 _ h'
    have h6 := (opair_mem_prod.1 (h3.1 _ h4)).1
    exact ((h3.opair_mem_iff h6).1 h4).trans ((h3.opair_mem_iff h6).1 h5).symm
  have hdom : ∀ j, j ∈ κ → ∃ p, p ∈ G ∧ ∃ y, opair j y ∈ p := fun j hj =>
    G.meets' (D := fun p => ∃ y, opair j y ∈ p) (by prove_def) fun q hq => by
      obtain ⟨α, hα, h1⟩ := (mem_crColP hκ).1 hq
      obtain ⟨x, hx⟩ := hX
      obtain ⟨r, hr, h2, -, h3⟩ := crColP_extend hκ h1 hα hj hx
      exact ⟨r, le_crColR.2 ⟨hr, hq, h2⟩, h3⟩
  have hk : IsFunc (sUnion G.gen) (i κ) (i X) := by
    refine ⟨fun w hw => ?_, fun a ha => ?_⟩
    · obtain ⟨t, ht, hwt⟩ := mem_sUnion.1 hw
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 ht
      obtain ⟨w, hw', rfl⟩ := i.mem_map.1 hwt
      obtain ⟨α, hα, h2⟩ := hG hp
      obtain ⟨j, z, hj, hz, rfl⟩ := mem_prod.1 (h2.1 w hw')
      rw [i.map_opair]
      exact opair_mem_prod.2 ⟨i.mem_iff.2 (hκ.1.trans hj hα), i.mem_iff.2 hz⟩
    · obtain ⟨j, hj, rfl⟩ := i.mem_map.1 ha
      obtain ⟨p, hp, y, hy⟩ := hdom j hj
      refine ⟨i y, hmem.2 ⟨p, hp, j, y, hy, rfl, rfl⟩, fun b hb => ?_⟩
      obtain ⟨q, hq, j', z', h1, h2, rfl⟩ := hmem.1 hb
      obtain rfl := i.eq_iff.1 h2
      exact i.eq_iff.2 (hagree hq hp h1 hy)
  refine ⟨sUnion G.gen, hk, fun x hx => ?_⟩
  obtain ⟨x, hx', rfl⟩ := i.mem_map.1 hx
  obtain ⟨p, hp, j, hj, h⟩ := G.meets' (D := fun p => ∃ j, j ∈ κ ∧ opair j x ∈ p) (by prove_def)
    fun q hq => by
      obtain ⟨α, hα, h1⟩ := (mem_crColP hκ).1 hq
      obtain ⟨r, hr, h2, h3, -⟩ := crColP_extend hκ h1 hα hα hx'
      exact ⟨r, le_crColR.2 ⟨hr, hq, h2⟩, α, hα, h3⟩
  have h1 := i.mem_iff.2 hj
  exact ⟨i j, h1, ((hk.opair_mem_iff h1).1 (hmem.2 ⟨p, hp, j, x, h, rfl, rfl⟩)).symm⟩

end ZF

section Closed

variable {V : Type u} [L.Structure V] [IsZFC V] {κ X : V}

/-- The union of a directed set of fewer than `κ` conditions of `Coll(κ, X)` is a condition. -/
theorem crCol_dirClosed (hκ : SmallCard κ) (X : V) : DirClosed κ (crColP κ X) (crColR κ X) := by
  intro D ⟨⟨p₀, hp₀⟩, hDP, hdir⟩ hD
  have hl := hκ.1.1
  have hf : ∀ p, p ∈ D → dom p ∈ κ ∧ IsFunc p (dom p) X := fun p hp => by
    obtain ⟨α, hα, h⟩ := (mem_crColP hl).1 (hDP p hp)
    rw [h.dom_eq]; exact ⟨hα, h⟩
  obtain ⟨β, hβ, hβ'⟩ := hκ.bounded hD (F := dom) (by prove_def) fun p hp => (hf p hp).1
  have hU : ∀ a b, opair a b ∈ sUnion D ↔ ∃ p, p ∈ D ∧ opair a b ∈ p := fun a b => mem_sUnion
  have hdO : IsOrd (sUnion (repl D dom)) := by
    refine isOrd_sUnion fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hz
    exact hl.1.mem (hf p hp).1
  have hd : ∀ a, a ∈ sUnion (repl D dom) ↔ ∃ p, p ∈ D ∧ a ∈ dom p := fun a => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨w, hw, h⟩; obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hw; exact ⟨p, hp, h⟩
    · rintro ⟨p, hp, h⟩; exact ⟨_, (mem_repl).2 ⟨p, hp, rfl⟩, h⟩
  suffices hq : sUnion D ∈ crColP κ X from
    ⟨sUnion D, hq, fun p hp => le_crColR.2 ⟨hq, hDP p hp, fun z hz => mem_sUnion.2 ⟨p, hp, hz⟩⟩⟩
  refine (mem_crColP hl).2 ⟨sUnion (repl D dom), ?_, fun z hz => ?_, fun a ha => ?_⟩
  · refine hdO.mem_of_subset_of_mem hl.1 (β := β) (fun a ha => ?_) hβ
    obtain ⟨p, hp, h⟩ := (hd a).1 ha
    exact (hl.1.mem hβ).1 _ (hβ' p hp) a h
  · obtain ⟨p, hp, h⟩ := mem_sUnion.1 hz
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((hf p hp).2.1 z h)
    exact opair_mem_prod.2 ⟨(hd a).2 ⟨p, hp, ha⟩, hb⟩
  · obtain ⟨p, hp, h⟩ := (hd a).1 ha
    refine ⟨app p a, (hU _ _).2 ⟨p, hp, (hf p hp).2.opair_app_mem h⟩, fun b hb => ?_⟩
    obtain ⟨q, hq, h1⟩ := (hU _ _).1 hb
    obtain ⟨r, hr, h2, h3⟩ := hdir p q hp hq
    have h4 := (le_crColR.1 h2).2.2 _ ((hf p hp).2.opair_app_mem h)
    have h5 := (le_crColR.1 h3).2.2 _ h1
    have h6 := (opair_mem_prod.1 ((hf r hr).2.1 _ h4)).1
    exact (((hf r hr).2.opair_mem_iff h6).1 h5).trans (((hf r hr).2.opair_mem_iff h6).1 h4).symm

/-- `Coll(ω₁, X)` adds no functions from `ω` to a set of the ground model. -/
theorem crCol_seq (hκ : IsOmega1 κ) (G : Generic (crCol κ X)) {f : G.Ext} {Y : V}
    (hf : IsFunc f omega (G.chkEmb Y)) : ∃ f₀, IsFunc f₀ omega Y ∧ f = G.chkEmb f₀ := by
  have h : IsFunc f (G.val (chk omega)) (G.val (chk Y)) := by
    have h1 := G.chkEmb.map_omega
    change G.val (chk omega) = omega at h1
    rw [h1]; exact hf
  exact G.exists_eq_chk hκ.smallCard (crCol_dirClosed hκ.smallCard X)
    ((hκ.sizeLt_iff).2 (.refl _)) h

end Closed

section Absolute

variable {M U : Type u} [L.Structure M] [L.Structure U] [IsZF M]

/-- The submodel `M` of `U` contains the `ω`-sequences of its elements that belong to `U`. -/
def CrClosed [IsZF U] (i : EndEmb M U) : Prop :=
  ∀ F : U, IsFn F omega → (∀ n, n ∈ (omega : U) → ∃ y, app F n = i y) → ∃ y, F = i y

theorem CrClosed.real [IsZF U] {i : EndEmb M U} (hi : CrClosed i) {x : U} (hx : IsFunc x omega omega) : ∃ y, x = i y :=
  hi x hx.isFn fun _ hn => let ⟨m, _, h⟩ := i.exists_omega (hx.app_mem hn); ⟨m, h⟩

variable [IsZFC U] {i : EndEmb M U} {κ X : M}

/-- The submodel `M` contains the functions of `U` with countable domain from an ordinal to one of its sets. -/
theorem CrClosed.exists_fn (hi : CrClosed i) {α : M} {p : U} (hα : i α ≼ᶜ omega)
    (hp : IsFunc p (i α) (i X)) : ∃ q, p = i q := by
  by_cases h0 : ∃ a, a ∈ i α
  swap
  · refine ⟨∅, SetModel.ext fun z => ?_⟩
    rw [i.map_empty]
    refine ⟨fun hz => ?_, fun hz => (notMem_empty z hz).elim⟩
    obtain ⟨a, b, ha, -, -⟩ := mem_prod.1 (hp.1 z hz)
    exact (h0 ⟨a, ha⟩).elim
  obtain ⟨s, hs, hs'⟩ := exists_surj hα h0
  obtain ⟨s₀, rfl⟩ := hi s hs.isFn fun n hn => by
    obtain ⟨v, -, hv⟩ := i.mem_map.1 (hs.app_mem hn); exact ⟨v, hv⟩
  have h1 : ∀ n, n ∈ (omega : U) → app (lam omega fun n => app p (app (i s₀) n)) n = app p (app (i s₀) n) :=
    fun n hn => app_lam hn
  obtain ⟨F, hF⟩ := hi (lam omega fun n => app p (app (i s₀) n)) (isFn_lam _) fun n hn => by
    rw [h1 n hn]
    obtain ⟨v, -, hv⟩ := i.mem_map.1 (hp.app_mem (hs.app_mem hn)); exact ⟨v, hv⟩
  refine ⟨repl omega fun n => opair (app s₀ n) (app F n), SetModel.ext fun z => ?_⟩
  rw [i.mem_map]
  constructor
  · intro hz
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hp.1 z hz)
    obtain ⟨n, hn, rfl⟩ := hs' a ha
    obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
    refine ⟨_, (mem_repl).2 ⟨n, hn', rfl⟩, ?_⟩
    rw [i.map_opair, i.map_app, i.map_app, ← hF, h1 _ hn]
    exact congrArg _ ((hp.opair_mem_iff ha).1 hz)
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hw
    have hn' := i.mem_omega_iff.2 hn
    rw [i.map_opair, i.map_app, i.map_app, ← hF, h1 _ hn']
    exact hp.opair_app_mem (hs.app_mem hn')

/-- The submodel `M` computes the order `Coll(ω₁, X)` correctly. -/
theorem CrClosed.map_crColP (hi : CrClosed i) (hκ : IsOmega1 (i κ)) :
    i (crColP κ X) = crColP (i κ) (i X) := by
  have hl : IsLim (i κ) := hκ.smallCard.1.1
  have hl' : IsLim κ := i.isLim_iff.1 hl
  refine i.eq_of fun p => ⟨fun hp => ?_, ?_⟩
  · obtain ⟨α, hα, h⟩ := (mem_crColP hl).1 hp
    obtain ⟨α, hα', rfl⟩ := i.mem_map.1 hα
    obtain ⟨q, rfl⟩ := hi.exists_fn ((hκ.2 _).1 hα).2 h
    exact ⟨q, (mem_crColP hl').2 ⟨α, hα', i.isFunc_iff.1 h⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨α, hα, h⟩ := (mem_crColP hl').1 hq
    exact (mem_crColP hl).2 ⟨i α, i.mem_iff.2 hα, i.isFunc_iff.2 h⟩

theorem CrClosed.map_crColR (hi : CrClosed i) (hκ : IsOmega1 (i κ)) :
    i (crColR κ X) = crColR (i κ) (i X) := by
  rw [crColR, crColR, ← hi.map_crColP hκ, ← i.map_prod]
  exact i.map_sep fun w _ => by rw [← i.map_pfst, ← i.map_psnd, i.subset_iff]

end Absolute

end Woodin2019
