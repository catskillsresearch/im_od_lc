module

public import SetModel.UniversallyBaire.SystemTrees
public import SetModel.Determinacy.ConeMeasure

/-!
# A Martin–Solovay tree on ordinals

* `CrCond E ν ρ`: the condition of a tree that searches for a real `x` and for ordinals `β_s`, indexed by the finite
  sequences `s` of numbers, such that `(β_s, β_t) ∈ ρ(s(n), t(n + 1), n)` whenever `t` has the length `n + 2`,
  `s = t ↾ (n + 1)`, and `E` admits `t` at `x`. The sequence `ν` enumerates the finite sequences of numbers.
* `EndEmb.map_iniTree_crCond`: the tree is the same in all transitive models that contain `E`, `ν` and `ρ`.
* `cr_exists_step`: a branch of the tree gives ordinals `β_n` with `(β_n, β_{n+1}) ∈ ρ(e(n), e(n + 1), n)` for each
  sequence `e` that `E` admits at `x`.
* `CC.cr_eventually`: a countably complete sequence of filters has a tail in which each filter projects to the
  previous one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The condition of a Martin–Solovay tree on ordinals. The ordinal `t(j)` belongs to the finite sequence `ν(j)`. -/
def CrCond (E ν ρ k s t : V) : Prop :=
  ∀ j j' n, j ∈ succ k → j' ∈ succ k → n ∈ k → IsFunc (app ν j') (succ (succ n)) omega →
    app ν j = rst (app ν j') (succ n) →
      (∀ l, l ∈ succ (succ n) → opair (app (app ν j') l) (rst s l) ∈ E) →
        opair (app t j) (app t j') ∈ app ρ (pr (pr (app (app ν j') n) (app (app ν j') (succ n))) n)

@[defn] protected theorem DP.crCond {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => CrCond (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold CrCond; prove_def

variable {U : Type v} [L.Structure U] [IsZF U] (e : EndEmb V U)

theorem _root_.SetModel.EndEmb.crCond_iff {E ν ρ k s t : V} :
    CrCond (e E) (e ν) (e ρ) (e k) (e s) (e t) ↔ CrCond E ν ρ k s t := by
  have h1 : ∀ j' n, IsFunc (app (e ν) (e j')) (succ (succ (e n))) omega ↔
      IsFunc (app ν j') (succ (succ n)) omega := fun j' n => by
    rw [← e.map_app, ← e.map_succ, ← e.map_succ, ← e.map_omega, e.isFunc_iff]
  have h2 : ∀ j j' n, app (e ν) (e j) = rst (app (e ν) (e j')) (succ (e n)) ↔
      app ν j = rst (app ν j') (succ n) := fun j j' n => by
    rw [← e.map_app, ← e.map_app, ← e.map_succ, ← e.map_rst, e.eq_iff]
  have h3 : ∀ j' n, (∀ l, l ∈ succ (succ (e n)) → opair (app (app (e ν) (e j')) l) (rst (e s) l) ∈ e E) ↔
      ∀ l, l ∈ succ (succ n) → opair (app (app ν j') l) (rst s l) ∈ E := fun j' n => by
    rw [← e.map_succ, ← e.map_succ, e.forall_mem]
    refine forall₂_congr fun l _ => ?_
    rw [← e.map_app, ← e.map_app, ← e.map_rst, ← e.map_opair, e.mem_iff]
  have h4 : ∀ j j' n, opair (app (e t) (e j)) (app (e t) (e j')) ∈ app (e ρ)
      (pr (pr (app (app (e ν) (e j')) (e n)) (app (app (e ν) (e j')) (succ (e n)))) (e n)) ↔
      opair (app t j) (app t j') ∈ app ρ (pr (pr (app (app ν j') n) (app (app ν j') (succ n))) n) :=
    fun j j' n => by
      rw [← e.map_succ, ← e.map_app, ← e.map_app, ← e.map_app, ← e.map_app, ← e.map_app, ← e.map_pr, ← e.map_pr,
        ← e.map_app, ← e.map_opair, e.mem_iff]
  constructor
  · intro h j j' n hj hj' hn h5 h6 h7
    exact (h4 j j' n).1 (h _ _ _ (by rw [← e.map_succ]; exact e.mem_iff.2 hj)
      (by rw [← e.map_succ]; exact e.mem_iff.2 hj') (e.mem_iff.2 hn) ((h1 _ _).2 h5) ((h2 _ _ _).2 h6)
        ((h3 _ _).2 h7))
  · intro h j j' n hj hj' hn h5 h6 h7
    rw [← e.map_succ] at hj hj'
    obtain ⟨j, hj₀, rfl⟩ := e.mem_map.1 hj
    obtain ⟨j', hj₀', rfl⟩ := e.mem_map.1 hj'
    obtain ⟨n, hn₀, rfl⟩ := e.mem_map.1 hn
    exact (h4 j j' n).2 (h _ _ _ hj₀ hj₀' hn₀ ((h1 _ _).1 h5) ((h2 _ _ _).1 h6) ((h3 _ _).1 h7))

/-- The tree is absolute. -/
theorem _root_.SetModel.EndEmb.map_iniTree_crCond (E ν ρ Y : V) :
    e (iniTree Y (CrCond E ν ρ)) = iniTree (e Y) (CrCond (e E) (e ν) (e ρ)) := by
  have hr : ∀ {n k : V}, n ∈ (omega : V) → k ∈ n → ∀ f : V, rst (e f) (succ (e k)) = e (rst f (succ k)) :=
    fun _ _ f => by rw [e.map_rst, e.map_succ]
  refine e.eq_of fun z => ⟨fun hz => ?_, ?_⟩
  · obtain ⟨n, hn, s, t, hs, ht, rfl, h⟩ := (mem_iniTree (by prove_def)).1 hz
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    obtain ⟨s, hs', rfl⟩ := e.exists_fin_func hn' (by rw [e.map_omega]; exact hs)
    obtain ⟨t, ht', rfl⟩ := e.exists_fin_func hn' ht
    refine ⟨opair s t, (mem_iniTree (by prove_def)).2 ⟨n, hn', s, t, hs', ht', rfl, fun k hk => ?_⟩,
      (e.map_opair _ _).symm⟩
    have h1 := h (e k) (e.mem_iff.2 hk)
    rwa [hr hn' hk, hr hn' hk, e.crCond_iff] at h1
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨n, hn, s, t, hs, ht, rfl, h⟩ := (mem_iniTree (by prove_def)).1 hw
    refine (mem_iniTree (by prove_def)).2 ⟨e n, e.mem_omega_iff.2 hn, e s, e t,
      by rw [← e.map_omega]; exact e.isFunc_iff.2 hs, e.isFunc_iff.2 ht, e.map_opair _ _, fun k hk => ?_⟩
    obtain ⟨k, hk₀, rfl⟩ := e.mem_map.1 hk
    rw [hr hn hk₀, hr hn hk₀, e.crCond_iff]; exact h k hk₀

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A branch of the tree gives a sequence of ordinals for each sequence that `E` admits. -/
theorem cr_exists_step {E ν ρ x e Y : V}
    (hν : ∀ s, s ∈ fins (prod (omega : V) omega) → ∃ j, j ∈ (omega : V) ∧ app ν j = s)
    (hx : x ∈ proj (iniTree Y (CrCond E ν ρ)) Y) (he : IsFunc e omega omega)
    (heE : ∀ n, n ∈ (omega : V) → opair (app e n) (rst x n) ∈ E) :
    ∃ b, IsFn b omega ∧ ∀ n, n ∈ (omega : V) →
      opair (app b n) (app b (succ n)) ∈ app ρ (pr (pr (app e n) (app e (succ n))) n) := by
  obtain ⟨y, hy, hC⟩ := exists_of_mem_proj_iniTree (by prove_def) hx
  have hxf := (mem_proj.1 hx).1
  have her : ∀ {n}, n ∈ (omega : V) → IsFunc (rst e (succ n)) (succ n) omega := fun hn =>
    he.rst (mem_omega_subset (succ_mem_omega hn))
  obtain ⟨J, hJ, hJ'⟩ := exists_fn (R := fun n j => j ∈ (omega : V) ∧ app ν j = rst e (succ n)) omega
    fun n hn => hν _ ((her hn).mem_fins_omega hn)
  refine ⟨lam omega fun n => app y (app J n), isFn_lam _, fun n hn => ?_⟩
  have hn' := succ_mem_omega hn
  rw [app_lam hn, app_lam hn']
  obtain ⟨h1, h2⟩ := hJ' n hn
  obtain ⟨h3, h4⟩ := hJ' _ hn'
  -- a stage of the branch
  obtain ⟨k, hk, hjk, hjk', hnk⟩ : ∃ k, k ∈ (omega : V) ∧ app J n ∈ succ k ∧ app J (succ n) ∈ succ k ∧ n ∈ k := by
    have hk : app J n ∪ (app J (succ n) ∪ succ n) ∈ (omega : V) :=
      isOrd_omega.union_mem h1 (isOrd_omega.union_mem h3 hn')
    have hkO := isOrd_of_mem_omega hk
    refine ⟨_, hk, ((isOrd_of_mem_omega h1).mem_succ_iff hkO).2 fun z hz => ?_,
      ((isOrd_of_mem_omega h3).mem_succ_iff hkO).2 fun z hz => ?_, ?_⟩ <;> simp only [mem_union]
    · exact .inl hz
    · exact .inr (.inl hz)
    · exact .inr (.inr (by simp))
  have hks := mem_omega_subset (succ_mem_omega hk)
  have hsn : succ n ⊆ succ (succ n) := fun z hz => mem_succ.2 (.inl hz)
  have hrn : ∀ l, l ∈ succ (succ n) → app (rst e (succ (succ n))) l = app e l := fun l hl =>
    he.app_rst (mem_omega_subset (succ_mem_omega hn')) hl
  have h5 := hC k hk _ _ n hjk hjk' hnk (by rw [h4]; exact her hn') (by rw [h2, h4, rst_rst hsn])
    fun l hl => by
      have h6 : l ⊆ succ k := by
        have h7 : l ∈ succ k := by
          rcases mem_succ.1 hl with hl | rfl
          · exact (isOrd_of_mem_omega (succ_mem_omega hk)).trans hl
              (((isOrd_of_mem_omega hn').mem_succ_iff (isOrd_of_mem_omega hk)).2 (succ_subset_of_mem hk hnk))
          · exact ((isOrd_of_mem_omega hn').mem_succ_iff (isOrd_of_mem_omega hk)).2 (succ_subset_of_mem hk hnk)
        exact (isOrd_of_mem_omega (succ_mem_omega hk)).1 l h7
      rw [h4, hrn l hl, rst_rst h6]
      exact heE l (mem_omega_subset (succ_mem_omega hn') l hl)
  rwa [h4, hrn n (hsn _ (by simp)), hrn _ (by simp), hy.app_rst hks hjk, hy.app_rst hks hjk'] at h5

/-- In a countably complete sequence `h` of families of sets that are closed under intersections, there are for
large `n` no sets `Z ∈ h(n)` and `W ∈ h(n + 1)` such that `u ↾ n ∉ Z` for all functions `u ∈ W` with domain
`n + 1`. -/
theorem _root_.SetModel.CC.cr_eventually {h : V} (hc : CC h)
    (hi : ∀ n, n ∈ (omega : V) → ∀ Z W, Z ∈ app h n → W ∈ app h n → Z ∩ W ∈ app h n)
    (hne : ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app h n) :
    ∃ m, m ∈ (omega : V) ∧ ∀ n, n ∈ (omega : V) → m ⊆ n → ∀ Z W, Z ∈ app h n → W ∈ app h (succ n) →
      ∃ u, u ∈ W ∧ IsFn u (succ n) ∧ rst u n ∈ Z := by
  -- counterexamples
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun n z => ∃ Z W, z = opair Z W ∧ Z ∈ app h n ∧ W ∈ app h (succ n) ∧
      ((∀ u, u ∈ W → IsFn u (succ n) → rst u n ∉ Z) ∨ ∀ Z W, Z ∈ app h n → W ∈ app h (succ n) →
        ∃ u, u ∈ W ∧ IsFn u (succ n) ∧ rst u n ∈ Z)) omega fun n hn => by
    by_cases h1 : ∀ Z W, Z ∈ app h n → W ∈ app h (succ n) → ∃ u, u ∈ W ∧ IsFn u (succ n) ∧ rst u n ∈ Z
    · obtain ⟨Z, hZ⟩ := hne n hn
      obtain ⟨W, hW⟩ := hne _ (succ_mem_omega hn)
      exact ⟨_, Z, W, rfl, hZ, hW, .inr h1⟩
    · push Not at h1
      obtain ⟨Z, W, hZ, hW, h1⟩ := h1
      exact ⟨_, Z, W, rfl, hZ, hW, .inl h1⟩
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun n b => b ∈ app h n ∧ b ⊆ pfst (app B n) ∧
      ∀ i, i ∈ (omega : V) → n = succ i → b ⊆ psnd (app B i)) omega fun n hn => by
    obtain ⟨Z, W, h1, hZ, -, -⟩ := hB n hn
    rcases omega_cases hn with rfl | ⟨i, hiω, rfl⟩
    · exact ⟨Z, hZ, by rw [h1, pfst_opair]; exact Subset.refl _, fun i _ h => (succ_ne_empty _ h.symm).elim⟩
    · obtain ⟨Z', W', h2, -, hW', -⟩ := hB i hiω
      refine ⟨Z ∩ W', hi _ hn _ _ hZ hW', fun z hz => ?_, fun i' _ h => ?_⟩
      · rw [h1, pfst_opair]; exact (mem_inter.1 hz).1
      · obtain rfl := succ_inj h
        intro z hz
        rw [h2, psnd_opair]; exact (mem_inter.1 hz).2
  obtain ⟨t, ht, m, hm, h1⟩ := hc C fun n hn => (hC n hn).1
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  obtain ⟨Z, W, h2, -, -, h3⟩ := hB n hn
  refine h3.resolve_left fun h3 => ?_
  have hn' := succ_mem_omega hn
  have hsn : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  have h4 := (hC n hn).2.1 _ (h1 n hn hmn)
  have h5 := (hC _ hn').2.2 n hn rfl _ (h1 _ hn' (Subset.trans hmn hsn))
  rw [h2, pfst_opair] at h4
  rw [h2, psnd_opair] at h5
  refine h3 _ h5 (ht.rst (mem_omega_subset hn')) ?_
  rw [rst_rst hsn]; exact h4

end ZFC

end Woodin2019
