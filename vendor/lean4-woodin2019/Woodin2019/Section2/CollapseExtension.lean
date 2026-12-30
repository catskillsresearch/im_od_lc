module

public import Woodin2019.Defs
public import SetModel.Reflection.HullLevel

/-!
# Symmetric collapses that extend a given filter

Let `g` be a chain of `V`-generic filters for posets in `V_l` (`IsChain`), with `l` a strong limit.
If `k₀` is a generic filter for `Col(ω, <α₀)`, `α₀ < l`, in the extension by one of the filters of
the chain, then there is a generic filter `H ⊇ k₀` for `Col(ω, <l)` such that the reals of the chain
are the reals of the extensions `V[H ↾ α]`, `α < l` (`ub_exists_collapse_ext`). For a hull pair this
gives a generic filter over the collapse of the first submodel for which the reals of the symmetric
extension are the reals of the collapse of the second submodel (`ub_exists_filter_ext`).

## References

* J. R. Steel, *The derived model theorem*, Section 7 (Section 6 of the author's version).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Collapse

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZFC U] [Countable V]
  {e : EndEmb V U} {l q : V} {g : U}

/-- **The symmetric collapse of a chain, extending a given filter.** Let `l > ω` be a strong limit
in `V`, `g` a chain, and let the set of the subsets of `Col(ω, <l)` in `V` be countable in `U`. Let
`k₀` be a generic filter for `Col(ω, <α₀)`, `α₀ < l`, in the extension by a filter of the chain, and
`q` a condition of `Col(ω, <l)` with `q ↾ α₀ ∈ k₀`. There is in `U` a `V`-generic filter `H ⊇ k₀`
for `Col(ω, <l)` that contains `q`, such that the sets in the extensions of `V` by the filters of
the chain are the sets in the extensions `V[H ↾ α]`, `α < l`. -/
theorem ub_exists_collapse_ext (h : IsChain e l g) (hl : IsLim l) (hω : omega ∈ l)
    (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) (hD : e (power (colP l)) ≼ᶜ omega) (hq : q ∈ colP l)
    {n₀ s₀ : U} (hn₀ : n₀ ∈ (omega : U)) {α₀ : V} (hα₀ : α₀ ∈ l) {k₀ : Generic (levyCol α₀)}
    (hk₀ : IsImg e k₀ s₀) (hs₀ : InExt e (app g n₀) s₀) (hqk : q ∩ colS α₀ ∈ k₀) :
    ∃ (H : Generic (levyCol l)) (S : U), (∀ x, x ∈ S ↔ ∃ q, q ∈ H ∧ x = e q) ∧ q ∈ H ∧
    (∀ p, p ∈ k₀ → p ∈ H) ∧
    ∀ y, (∃ n, n ∈ (omega : U) ∧ ∃ a, y = ev (app g n) (e a)) ↔
    ∃ α, α ∈ l ∧ ∃ a, y = ev (S ∩ e (colP α)) (e a) := by
  have hlO := hl.1
  -- the states of the construction
  let T : U := sep (prod omega (prod (e l) (prod (power (e (colP l))) (e (colP l))))) fun z =>
    GenIn (app (e (lam l colP)) (pfst (psnd z))) (app (e (lam l colR)) (pfst (psnd z)))
      (app (e (lam l fun α => power (colP α))) (pfst (psnd z))) (pfst (psnd (psnd z))) ∧
      psnd (psnd (psnd z)) ∩ colS (pfst (psnd z)) ∈ pfst (psnd (psnd z)) ∧
        ∃ t, t ∈ e (power (prod (colP l) (Vs l))) ∧
          pfst (psnd (psnd z)) = ev (app g (pfst z)) (selN t)
  have key : ∀ {α s}, α ∈ l →
      (GenIn (app (e (lam l colP)) (e α)) (app (e (lam l colR)) (e α))
        (app (e (lam l fun α => power (colP α))) (e α)) s ↔
        ∃ k : Generic (levyCol α), IsImg e k s) := fun {α s} hα => by
    rw [← e.map_app, ← e.map_app, ← e.map_app, app_lam hα, app_lam hα, app_lam hα]
    exact e.genIn_iff («ℚ» := levyCol α)
  have hT : ∀ {z}, z ∈ T ↔
      ∃ n α s q, z = opair n (opair (e α) (opair s (e q))) ∧ n ∈ (omega : U) ∧ α ∈ l ∧ q ∈ colP l ∧
        InExt e (app g n) s ∧ ∃ k : Generic (levyCol α), IsImg e k s ∧ q ∩ colS α ∈ k :=
        fun {z} => by
    rw [show z ∈ T ↔ _ from mem_sep]
    constructor
    · rintro ⟨h1, h2, h3, t, ht, h4⟩
      obtain ⟨n, w, hn, hw, rfl⟩ := mem_prod.1 h1
      obtain ⟨α', w, hα, hw', rfl⟩ := mem_prod.1 hw
      obtain ⟨s, q', -, hq, rfl⟩ := mem_prod.1 hw'
      obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
      obtain ⟨q, hq', rfl⟩ := e.mem_map.1 hq
      obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
      simp only [pfst_opair, psnd_opair] at h2 h3 h4
      obtain ⟨k, hk⟩ := (key hα').1 h2
      refine ⟨n, α, s, q, rfl, hn, hα', hq', h4 ▸ inExt_selN _ t, k, hk, ?_⟩
      rwa [← e.map_colS, ← e.map_inter, IsImg.mem_iff hk] at h3
    · rintro ⟨n, α, s, q, rfl, hn, hα, hq, h1, k, hk, h2⟩
      have hsC : s ⊆ e (colP l) := fun x hx => by
        obtain ⟨p, hp, rfl⟩ := (hk x).1 hx
        exact e.mem_iff.2 (colP_mono (hlO.1 α hα) _ (k.mem_P hp))
      simp only [pfst_opair, psnd_opair]
      refine ⟨opair_mem_prod.2 ⟨hn,
        opair_mem_prod.2 ⟨e.mem_iff.2 hα, opair_mem_prod.2 ⟨mem_power.2 hsC, e.mem_iff.2 hq⟩⟩⟩,
        (key hα).2 ⟨k, hk⟩, ?_, h.exists_selN hlO hn h1 hsC⟩
      rw [← e.map_colS, ← e.map_inter, IsImg.mem_iff hk]; exact h2
  obtain ⟨d, -, hd', hd⟩ := exists_enum_omega (e ∅) hD
  -- the first state
  have h0 : ∅ ∈ (omega : U) := empty_mem_omega
  obtain ⟨F, hF, hF0, hFs⟩ :=
      exists_dc (S := T) (s₀ := opair n₀ (opair (e α₀) (opair s₀ (e q)))) (R := fun i x y =>
      pfst x ∈ pfst y ∧ pfst (psnd x) ⊆ pfst (psnd y) ∧
        pfst (psnd (psnd x)) ⊆ pfst (psnd (psnd y)) ∧ psnd (psnd (psnd x)) ⊆ psnd (psnd (psnd y)) ∧
          psnd (psnd (psnd y)) ∈ pfst (psnd (psnd y)) ∧
            (∃ t, t ∈ e (power (prod (Vs l) (colP l))) ∧
              app g (pfst x) = ev (pfst (psnd (psnd y))) (selN t)) ∧
              ((∀ a, a ∈ e (colP l) → ∃ b, b ∈ app d i ∧ b ∈ e (colP l) ∧ a ⊆ b) →
                psnd (psnd (psnd y)) ∈ app d i)) (by prove_def)
                (hT.2 ⟨n₀, α₀, _, q, rfl, hn₀, hα₀, hq, hs₀, k₀, hk₀, hqk⟩) fun i hi x hx => by
      obtain ⟨n, α, s, q, rfl, hn, hα, hq, h1, k, hk, h2⟩ := hT.1 hx
      obtain ⟨b, hbl, hqb, hbk, hbd⟩ :
          ∃ b, b ∈ colP l ∧ q ⊆ b ∧ b ∩ colS α ∈ k ∧
            ((∀ a, a ∈ e (colP l) → ∃ b, b ∈ app d i ∧ b ∈ e (colP l) ∧ a ⊆ b) →
              e b ∈ app d i) := by
        obtain ⟨Q, hQ⟩ : ∃ Q, app d i = e Q := by
          rcases hd' i hi with h4 | h4
          · obtain ⟨Q, -, h5⟩ := e.mem_map.1 h4; exact ⟨Q, h5⟩
          · exact ⟨_, h4⟩
        by_cases h3 : ∀ a, a ∈ e (colP l) → ∃ b, b ∈ app d i ∧ b ∈ e (colP l) ∧ a ⊆ b
        · obtain ⟨b, hb, h4, h5, h6⟩ := k.exists_colP_ext hlO hα hq h2 (Q := Q) fun a ha => by
            obtain ⟨b, hb, hb', hab⟩ := h3 (e a) (e.mem_iff.2 ha)
            obtain ⟨b, hbl, rfl⟩ := e.mem_map.1 hb'
            exact ⟨b, e.mem_iff.1 (hQ ▸ hb), hbl, e.subset_iff.1 hab⟩
          exact ⟨b, h4, h5, h6, fun _ => by rw [hQ]; exact e.mem_iff.2 hb⟩
        · exact ⟨q, hq, Subset.refl _, h2, fun h4 => (h3 h4).elim⟩
      obtain ⟨m, hm, hnm, β, hβ, hαβ, k', s', h3, h4, h5, h6, h7⟩ :=
        h.exists_step hl hω hs hn hα hk h1 hbl hbk
      refine ⟨_, hT.2 ⟨m, β, s', b, rfl, hm, hβ, hbl, h4, k', h3,
        k'.up h6 (le_colR.2 ⟨k'.mem_P h6, inter_colS_mem hbl β, fun z hz => (mem_inter.1 hz).1⟩)⟩,
        ?_⟩
      simp only [pfst_opair, psnd_opair]
      refine ⟨hnm, e.subset_iff.2 hαβ, h5, e.subset_iff.2 hqb, (IsImg.mem_iff h3).2 h6, ?_, hbd⟩
      obtain ⟨t, ht, h8⟩ := IsImg.exists_selN h3 h7 (h.subset_Vs hlO hn)
      refine ⟨e t, e.mem_iff.2 (mem_power.2 fun z hz => ?_), h8⟩
      obtain ⟨u, p, hu, hp, rfl⟩ := mem_prod.1 (mem_power.1 ht z hz)
      exact opair_mem_prod.2 ⟨hu, colP_mono (hlO.1 β hβ) _ hp⟩
  let nF : U → U := fun i => pfst (app F i)
  let aF : U → U := fun i => pfst (psnd (app F i))
  let sF : U → U := fun i => pfst (psnd (psnd (app F i)))
  let qF : U → U := fun i => psnd (psnd (psnd (app F i)))
  have hFi : ∀ i, i ∈ (omega : U) → nF i ∈ (omega : U) ∧ InExt e (app g (nF i)) (sF i) ∧
      (∃ q, q ∈ colP l ∧ qF i = e q) ∧
        ∃ α, α ∈ l ∧ aF i = e α ∧ ∃ k : Generic (levyCol α), IsImg e k (sF i) := fun i hi => by
    obtain ⟨n, α, s, q, h1, hn, hα, hq, h2, k, hk, -⟩ := hT.1 (hF.app_mem hi)
    simp only [nF, aF, sF, qF, h1, pfst_opair, psnd_opair]
    exact ⟨hn, h2, ⟨q, hq, rfl⟩, α, hα, rfl, k, hk⟩
  have hmono : ∀ j, j ∈ (omega : U) → ∀ i, i ∈ succ j → aF i ⊆ aF j ∧ sF i ⊆ sF j := fun j hj => by
    refine omega_induction (P := fun j => ∀ i, i ∈ succ j → aF i ⊆ aF j ∧ sF i ⊆ sF j)
      (by prove_def) (fun i hi => ?_) (fun j hj ih i hi => ?_) hj
    · rcases mem_succ.1 hi with hi | rfl
      · exact (notMem_empty _ hi).elim
      · exact ⟨Subset.refl _, Subset.refl _⟩
    · rcases mem_succ.1 hi with hi | rfl
      · obtain ⟨-, h1, h2, -⟩ := hFs j hj
        obtain ⟨h3, h4⟩ := ih i hi
        exact ⟨fun z hz => h1 z (h3 z hz), fun z hz => h2 z (h4 z hz)⟩
      · exact ⟨Subset.refl _, Subset.refl _⟩
  have hnF : ∀ i, i ∈ (omega : U) → i ⊆ nF i := fun i hi => by
    refine omega_induction (P := fun i => i ⊆ nF i) (by prove_def)
      (fun z hz => (notMem_empty z hz).elim) (fun j hj ih z hz => ?_) hi
    have hO := isOrd_of_mem_omega (hFi _ (succ_mem_omega hj)).1
    rcases mem_succ.1 hz with hz | rfl
    · exact hO.trans (ih z hz) (hFs j hj).1
    · exact (isOrd_of_mem_omega hj).mem_of_subset_of_mem hO ih (hFs _ hj).1
  -- the union of the filters
  let H : Generic (levyCol l) := {
    carrier := {p | ∃ i, i ∈ (omega : U) ∧ e p ∈ sF i}
    mem_P := by
      rintro p ⟨i, hi, hp⟩
      obtain ⟨-, -, -, α, hα, -, k, hk⟩ := hFi i hi
      exact colP_mono (hlO.1 α hα) _ (k.mem_P ((IsImg.mem_iff hk).1 hp))
    up := by
      rintro p r ⟨i, hi, hp⟩ hpr
      obtain ⟨-, -, -, α, hα, -, k, hk⟩ := hFi i hi
      have hp' := (IsImg.mem_iff hk).1 hp
      obtain ⟨-, hr, h2⟩ := le_colR.1 hpr
      have hr' : r ∈ colP α := by
        have := inter_colS_mem hr α
        rwa [show r ∩ colS α = r
          from ext fun z => ⟨fun hz => (mem_inter.1 hz).1,
            fun hz => mem_inter.2 ⟨hz, colP_subset (k.mem_P hp') (h2 z hz)⟩⟩] at this
      exact ⟨i, hi, (IsImg.mem_iff hk).2 (k.up hp' (le_colR.2 ⟨k.mem_P hp', hr', h2⟩))⟩
    dir := by
      rintro p r ⟨i, hi, hp⟩ ⟨j, hj, hr⟩
      have hm := isOrd_omega.union_mem hi hj
      have hmO := isOrd_of_mem_omega hm
      have h1 :=
        (hmono _ hm i (((isOrd_of_mem_omega hi).mem_succ_iff hmO).2 fun z hz =>
          mem_union.2 (.inl hz))).2 _ hp
      have h2 :=
        (hmono _ hm j (((isOrd_of_mem_omega hj).mem_succ_iff hmO).2 fun z hz =>
          mem_union.2 (.inr hz))).2 _ hr
      obtain ⟨-, -, -, α, hα, -, k, hk⟩ := hFi _ hm
      have hp' := (IsImg.mem_iff hk).1 h1
      have hr' := (IsImg.mem_iff hk).1 h2
      obtain ⟨t, ht, h7, h8⟩ := k.dir hp' hr'
      have hm' := colP_mono (hlO.1 α hα)
      exact ⟨t, ⟨_, hm, (IsImg.mem_iff hk).2 ht⟩,
        le_colR.2 ⟨hm' _ (k.mem_P ht), hm' _ (k.mem_P hp'), (le_colR.1 h7).2.2⟩,
        le_colR.2 ⟨hm' _ (k.mem_P ht), hm' _ (k.mem_P hr'), (le_colR.1 h8).2.2⟩⟩
    meets := fun D hD => by
      have hDm : ∀ x, x ∈ sep (colP l) (fun x => x ∈ D) ↔ x ∈ colP l ∧ x ∈ D := fun x => mem_sep
      obtain ⟨i, hi, h1⟩ :=
        hd (e (sep (colP l) fun x => x ∈ D))
          (e.mem_iff.2 (mem_power.2 fun z hz => ((hDm z).1 hz).1))
      obtain ⟨-, -, -, -, h2, -, h3⟩ := hFs i hi
      have h4 := h3 fun a ha => by
        obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
        obtain ⟨b, hb, h5⟩ := hD a ha'
        obtain ⟨hb', -, h6⟩ := le_colR.1 h5
        exact ⟨e b, by rw [h1]; exact e.mem_iff.2 ((hDm b).2 ⟨hb', hb⟩), e.mem_iff.2 hb',
          e.subset_iff.2 h6⟩
      obtain ⟨-, -, ⟨b, -, hb⟩, -⟩ := hFi _ (succ_mem_omega hi)
      change qF (succ i) ∈ _ at h4
      change qF (succ i) ∈ sF (succ i) at h2
      rw [h1, hb, e.mem_iff] at h4
      rw [hb] at h2
      exact ⟨b, ((hDm b).1 h4).2, _, succ_mem_omega hi, h2⟩ }
  have hHm : ∀ p, p ∈ H ↔ ∃ i, i ∈ (omega : U) ∧ e p ∈ sF i := fun p => Iff.rfl
  have hS : ∀ x, x ∈ bigU omega sF ↔ ∃ q, q ∈ H ∧ x = e q := fun x => by
    rw [mem_bigU (by prove_def)]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨-, -, -, α, hα, -, k, hk⟩ := hFi i hi
      obtain ⟨p, hp, rfl⟩ := (hk x).1 hx
      exact ⟨p, ⟨i, hi, hx⟩, rfl⟩
    · rintro ⟨p, ⟨i, hi, hp⟩, rfl⟩; exact ⟨i, hi, hp⟩
  -- the restrictions of the union
  have hres : ∀ {i α β},
      i ∈ (omega : U) → aF i = e α → β ⊆ α → bigU omega sF ∩ e (colP β) = sF i ∩ e (colP β) :=
      fun {i α β} hi ha hβ => ext fun x => by
    rw [mem_inter, mem_inter]
    refine and_congr_left fun hx =>
      ⟨fun h1 => ?_, fun h1 => (mem_bigU (by prove_def)).2 ⟨i, hi, h1⟩⟩
    obtain ⟨p, hp, rfl⟩ := (hS x).1 h1
    obtain ⟨-, -, -, α', hα, h2, k, hk⟩ := hFi i hi
    obtain rfl := e.eq_iff.1 (ha.symm.trans h2)
    exact (IsImg.mem_iff hk).2 (k.mem_of_subset H (fun a ha => ⟨i, hi, (IsImg.mem_iff hk).2 ha⟩)
      (colP_mono hβ _ (e.mem_iff.1 hx)) hp)
  -- the lengths are cofinal in `l`
  have hcof : ∀ α, α ∈ l → ∃ i, i ∈ (omega : U) ∧ e α ⊆ aF i := fun α hα => by
    have hDm : ∀ x, x ∈ sep (colP l) (fun x => x ∉ colP α) ↔ x ∈ colP l ∧ x ∉ colP α :=
      fun x => mem_sep
    obtain ⟨i, hi, h1⟩ :=
      hd (e (sep (colP l) fun x => x ∉ colP α))
        (e.mem_iff.2 (mem_power.2 fun z hz => ((hDm z).1 hz).1))
    obtain ⟨-, -, -, -, h2, -, h3⟩ := hFs i hi
    have h4 := h3 fun a ha => by
      obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
      obtain ⟨b, hb, h5, h6⟩ := exists_notMem_colP hl hα ha'
      exact ⟨e b, by rw [h1]; exact e.mem_iff.2 ((hDm b).2 ⟨hb, h6⟩), e.mem_iff.2 hb,
        e.subset_iff.2 h5⟩
    obtain ⟨-, -, ⟨b, -, hb⟩, β, hβ, h5, k, hk⟩ := hFi _ (succ_mem_omega hi)
    change qF (succ i) ∈ _ at h4
    change qF (succ i) ∈ sF (succ i) at h2
    rw [h1, hb, e.mem_iff] at h4
    rw [hb, IsImg.mem_iff hk] at h2
    refine ⟨_, succ_mem_omega hi, h5 ▸ e.subset_iff.2 ?_⟩
    rcases (hlO.mem hα).mem_or_subset (hlO.mem hβ) with h6 | h6
    · exact (hlO.mem hβ).1 α h6
    · exact (((hDm b).1 h4).2 (colP_mono h6 _ (k.mem_P h2))).elim
  refine ⟨H, bigU omega sF, hS, ?_, fun p hp => ⟨∅, h0, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · -- the given condition
    obtain ⟨-, -, -, h1, h2, -⟩ := hFs ∅ h0
    obtain ⟨-, -, ⟨b, hb', hb⟩, -⟩ := hFi _ (succ_mem_omega h0)
    change qF (succ ∅) ∈ sF (succ ∅) at h2
    change _ ⊆ qF (succ ∅) at h1
    rw [hF0] at h1
    simp only [psnd_opair] at h1
    rw [hb, e.subset_iff] at h1
    exact H.up (p := b) ⟨_, succ_mem_omega h0, hb ▸ h2⟩ (le_colR.2 ⟨hb', hq, h1⟩)
  · -- the given filter
    have h1 : sF ∅ = s₀ := by simp only [sF]; rw [hF0]; simp
    rw [h1]
    exact (IsImg.mem_iff hk₀).2 hp
  · -- a set in the extension by `g_n`
    rintro ⟨n, hn, hy⟩
    have hn' := succ_mem_omega hn
    obtain ⟨hm, -⟩ := hFi n hn
    obtain ⟨-, -, -, α, hα, h1, k, hk⟩ := hFi _ hn'
    obtain ⟨-, -, -, -, -, ⟨t, ht, h2⟩, -⟩ := hFs n hn
    obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
    have h3 : InExt e (sF (succ n)) (app g (nF n)) := h2 ▸ inExt_selN _ t
    obtain ⟨𝕎, -, -, K, hK⟩ := h.small _ hm
    have h4 : bigU omega sF ∩ e (colP α) = sF (succ n) :=
        (hres hn' h1 (Subset.refl _)).trans (ext fun x => by
      rw [mem_inter]
      refine and_iff_left_of_imp fun hx => ?_
      obtain ⟨p, hp, rfl⟩ := (hk x).1 hx
      exact e.mem_iff.2 (k.mem_P hp))
    exact ⟨α, hα, by
        rw [h4]; exact IsImg.trans hk h3 (IsImg.trans hK (h.inExt hlO hn hm (hnF n hn)) hy)⟩
  · -- a set in the extension by a restriction
    rintro ⟨α, hα, hy⟩
    obtain ⟨i, hi, h1⟩ := hcof α hα
    obtain ⟨hm, h2, -, β, hβ, h3, k, hk⟩ := hFi i hi
    rw [h3, e.subset_iff] at h1
    rw [hres hi h3 h1] at hy
    obtain ⟨𝕎, -, -, K, hK⟩ := h.small _ hm
    exact ⟨_, hm, IsImg.trans hK (IsImg.trans hK h2 (IsImg.inExt_inter hk _)) hy⟩

end Collapse

section Hull

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] {i : EndEmb A N}
  {δ l : A}

/-- **The generic filter for the collapse of `X`, extending a given filter.** Let `k₀` be a generic
filter for `Col(ω, <α₀)` over the collapse of `X`, `α₀ < l`, in the extension by one of the filters
of the hull pair. It is contained in a generic filter for `Col(ω, <l)` such that the reals of the
symmetric extension are the reals of the collapse of `Y`. -/
theorem ub_exists_filter_ext [Countable A] (P : HullPair i δ l)
    (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n))
    (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) {q : P.X} (hq : q ∈ colP P.lX) {n₀ s₀ : N}
    (hn₀ : n₀ ∈ (omega : N)) {α₀ : P.X} (hα₀ : α₀ ∈ P.lX) {k₀ : Generic (levyCol α₀)}
    (hk₀ : IsImg P.cX k₀ s₀) (hs₀ : InExt P.cX (app P.g n₀) s₀) (hqk : q ∩ colS α₀ ∈ k₀) :
    ∃ (H : Generic (levyCol P.lX)) (E : EndEmb H.Ext N), q ∈ H ∧ (∀ a, E (H.chkEmb a) = P.cX a) ∧
    E (H.gen ∩ H.chkEmb (colP α₀)) = s₀ ∧
    ∀ y, y ∈ Rl N → (y ∈ E (symR (H.chkEmb P.lX) (H.chkEmb (symD P.lX)) H.gen) ↔
    ∃ r : P.Y, y = P.cY r) := by
  have : Countable P.X := Subtype.countable
  have hlim := P.isLim_lX
  have hω : omega ∈ P.lX :=
    (UP.map_iff (P := fun _ c => omega ∈ c 0) (by prove_up) (Sub.inc P.X) ![P.lX]).1 P.omega_mem_l
  have hsX : ∀ α, α ∈ P.lX → SizeLt (Vs α) P.lX :=
    (UP.map_iff (P := fun _ c => ∀ α, α ∈ c 0 → SizeLt (Vs α) (c 0)) (by unfold SizeLt; prove_up)
      (Sub.inc P.X) ![P.lX]).1 hs
  obtain ⟨H, S, hS, hqH, hkH, h1⟩ := ub_exists_collapse_ext (P.isChain hinc) hlim hω hsX
    (P.ctbl_cX _) hq hn₀ hα₀ hk₀ hs₀ hqk
  have hS' : IsImg P.cX H S := hS
  refine ⟨H, hS'.emb, hqH, hS'.emb_chk, ?_, fun y hy => ?_⟩
  · rw [hS'.emb.map_inter, hS'.emb_gen, hS'.emb_chk]
    refine SetModel.ext fun x => ?_
    rw [mem_inter]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨p, hp, rfl⟩ := (hS x).1 hx
      exact (IsImg.mem_iff hk₀).2 (k₀.mem_of_subset H hkH (P.cX.mem_iff.1 hx') hp)
    · intro hx
      obtain ⟨p, hp, rfl⟩ := (hk₀ x).1 hx
      exact ⟨(hS _).2 ⟨p, hkH p hp, rfl⟩, P.cX.mem_iff.2 (k₀.mem_P hp)⟩
  have h2 : (∃ n a, n ∈ (omega : N) ∧ y = ev (app P.g n) (P.cX a)) ↔
      ∃ α, α ∈ P.lX ∧ ∃ a, y = ev (S ∩ P.cX (colP α)) (P.cX a) := by
    rw [← h1 y]; exact exists_congr fun n => exists_and_left
  rw [← P.real_iff hinc hy, h2]
  constructor
  · intro h3
    obtain ⟨y, h4, rfl⟩ := hS'.emb.mem_map.1 h3
    obtain ⟨-, α, hα, a, rfl⟩ := (H.isImg_gen.mem_symR hlim.1).1 h4
    exact ⟨α, hα, a, by
        rw [hS'.emb.map_ev, hS'.emb.map_inter, hS'.emb_gen, hS'.emb_chk, hS'.emb_chk]⟩
  · rintro ⟨α, hα, a, h2⟩
    have h3 : y = hS'.emb (ev (H.gen ∩ H.chkEmb (colP α)) (H.chkEmb a)) := by
      rw [hS'.emb.map_ev, hS'.emb.map_inter, hS'.emb_gen, hS'.emb_chk, hS'.emb_chk]; exact h2
    rw [h3, hS'.emb.mem_iff]
    exact (H.isImg_gen.mem_symR hlim.1).2 ⟨hS'.emb.mem_Rl_iff.1 (h3 ▸ hy), α, hα, a, rfl⟩

end Hull

end Woodin2019
