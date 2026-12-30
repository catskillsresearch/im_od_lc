module

public import Woodin2019.Section6.IteratedUltrapowerExtender

/-!
# Prikry forcing and the critical sequence of an iterated ultrapower

* `priP U κ`, `priR U κ`: the Prikry forcing of a normal measure `U` on `κ`. The conditions are the pairs
  `(s, A)` of a finite increasing sequence `s` of ordinals below `κ` and a set `A ∈ U` whose elements are
  greater than all terms of `s`. A condition `(t, B)` is stronger than `(s, A)` if `s ⊆ t`, `B ⊆ A` and the new
  terms of `t` belong to `A`.
* `priG U κ c`: the filter of the conditions that are compatible with the sequence `c : ω → κ`.
* `IsPrikrySeq N U κ c`: the sequence `c` is an `N`-generic Prikry sequence for `U`.
* `IsIteration.isPrikrySeq`: the critical sequence `⟨κ_n : n < ω⟩` is an `M_ω`-generic Prikry sequence for
  `j(U)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The conditions of the Prikry forcing of `U`: the pairs `(s, A)` of an increasing finite sequence `s` of
ordinals below `κ` and a set `A ∈ U` whose elements are greater than the terms of `s`. -/
noncomputable def priP (U κ : V) : V := sep (prod (FinSeq κ) U) fun p =>
  pfst p ∈ incS κ (dom (pfst p)) ∧ ∀ ξ, ξ ∈ psnd p → ∀ k, k ∈ dom (pfst p) → app (pfst p) k ∈ ξ

/-- The order of the Prikry forcing: the set of the pairs `(q, p)` with `q ≤ p`. -/
noncomputable def priR (U κ : V) : V := sep (prod (priP U κ) (priP U κ)) fun w =>
  pfst (psnd w) ⊆ pfst (pfst w) ∧ psnd (pfst w) ⊆ psnd (psnd w) ∧
    ∀ k, k ∈ dom (pfst (pfst w)) → k ∉ dom (pfst (psnd w)) → app (pfst (pfst w)) k ∈ psnd (psnd w)

/-- The conditions `(s, A)` of the Prikry forcing such that `s` is an initial segment of the sequence `c` and
the other terms of `c` belong to `A`. -/
noncomputable def priG (U κ c : V) : V := sep (priP U κ) fun p =>
  pfst p ⊆ c ∧ ∀ k, k ∈ (omega : V) → k ∉ dom (pfst p) → app c k ∈ psnd p

/-- The sequence `c` of length `ω` is an `N`-generic Prikry sequence for the measure `U` on `κ`. -/
def IsPrikrySeq (N : V → Prop) (U κ c : V) : Prop :=
  IsFunc c omega κ ∧ IsGenericOver N (priP U κ) (priR U κ) (priG U κ c)

@[defn] protected theorem DT.priP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => priP (f c) (g c) := by unfold Woodin2019.priP; prove_def

@[defn] protected theorem DT.priR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => priR (f c) (g c) := by unfold Woodin2019.priR; prove_def

theorem S1T.priP {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) :
    S1T fun A c => priP (f A c) (g A c) := by
  have hg1 := hg.comp_init
  unfold Woodin2019.priP
  prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.priP ?_ ?_)

theorem S1T.priR {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) :
    S1T fun A c => priR (f A c) (g A c) := by unfold Woodin2019.priR; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.priR ?_ ?_)

theorem S1T.priG {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    S1T fun A c => priG (f A c) (g A c) (h A c) := by
  have hh1 := hh.comp_init
  have hh2 := hh1.comp_init
  unfold Woodin2019.priG
  prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.priG ?_ ?_ ?_)

variable {U κ A B c s t p q : V}

theorem opair_mem_priP : opair s A ∈ priP U κ ↔ s ∈ incS κ (dom s) ∧ A ∈ U ∧
    ∀ ξ, ξ ∈ A → ∀ k, k ∈ dom s → app s k ∈ ξ := by
  rw [priP, mem_sep (by prove_def), opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => ⟨h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨(mem_incS.1 h.1).1, h.2.1⟩, h.1, h.2.2⟩⟩

theorem exists_of_mem_priP (h : p ∈ priP U κ) : ∃ s A, p = opair s A := by
  obtain ⟨s, A, -, -, rfl⟩ := mem_prod.1 ((mem_sep (by prove_def)).1 h).1
  exact ⟨s, A, rfl⟩

theorem isFn_of_mem_incS {k : V} (h : s ∈ incS κ k) : IsFn s (dom s) := by
  obtain ⟨m, -, hm⟩ := mem_FinSeq.1 (mem_incS.1 h).1
  exact hm.dom_eq ▸ hm.isFn

theorem app_eq_of_subset {f g x y a : V} (hf : IsFn f x) (hg : IsFn g y) (h : f ⊆ g) (ha : a ∈ x) :
    app g a = app f a := by
  have h1 := h _ (hf.opair_app_mem ha)
  obtain ⟨b, hb, h2⟩ := hg.mem_iff.1 h1
  obtain ⟨rfl, h3⟩ := opair_inj.1 h2
  exact h3.symm

theorem dom_mono {f g : V} (h : f ⊆ g) : dom f ⊆ dom g := fun _ ha => by
  obtain ⟨b, hb⟩ := mem_dom.1 ha
  exact mem_dom.2 ⟨b, h _ hb⟩

/-- A function is the restriction of each function that extends it. -/
theorem rst_eq_of_fn_subset {f g x y : V} (hf : IsFn f x) (hg : IsFn g y) (h : f ⊆ g) : rst g x = f := by
  refine SetModel.ext fun w => ?_
  rw [mem_rst_iff]
  constructor
  · rintro ⟨h1, a, ha, b, rfl⟩
    obtain ⟨a', ha', h2⟩ := hg.mem_iff.1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    rw [app_eq_of_subset hf hg h ha]
    exact hf.opair_app_mem ha
  · intro hw
    obtain ⟨a, ha, rfl⟩ := hf.mem_iff.1 hw
    exact ⟨h _ hw, a, ha, _, rfl⟩

theorem le_priR : Le (priP U κ) (priR U κ) (opair t B) (opair s A) ↔
    opair t B ∈ priP U κ ∧ opair s A ∈ priP U κ ∧ s ⊆ t ∧ B ⊆ A ∧
      ∀ k, k ∈ dom t → k ∉ dom s → app t k ∈ A := by
  rw [Le, priR, mem_sep (by prove_def), opair_mem_prod]
  simp only [pfst_opair, psnd_opair]
  tauto

theorem opair_mem_priG : opair s A ∈ priG U κ c ↔ opair s A ∈ priP U κ ∧ s ⊆ c ∧
    ∀ k, k ∈ (omega : V) → k ∉ dom s → app c k ∈ A := by
  rw [priG, mem_sep (by prove_def), pfst_opair, psnd_opair]

end Defs

section Poset

variable {V : Type u} [L.Structure V] [IsZFC V] {U κ A B c s t p q : V}

/-- The Prikry forcing of a measure on `κ` is a forcing notion. -/
theorem isPoset_pri (h : κ ∈ U) : IsPoset (priP U κ) (priR U κ) := by
  refine ⟨⟨opair ∅ κ, opair_mem_priP.2 ⟨?_, h, fun ξ _ k hk => ?_⟩⟩, fun p hp => ?_,
    fun p q r hpq hqr => ?_⟩
  · rw [show dom (∅ : V) = ∅ from (isFunc_empty_empty κ).dom_eq]
    exact mem_incS_zero.2 rfl
  · rw [show dom (∅ : V) = ∅ from (isFunc_empty_empty κ).dom_eq] at hk
    exact (notMem_empty _ hk).elim
  · obtain ⟨s, A, rfl⟩ := exists_of_mem_priP hp
    exact le_priR.2 ⟨hp, hp, Subset.refl _, Subset.refl _, fun k h1 h2 => (h2 h1).elim⟩
  · obtain ⟨t₁, B₁, rfl⟩ := exists_of_mem_priP hpq.1
    obtain ⟨t₂, B₂, rfl⟩ := exists_of_mem_priP hpq.2.1
    obtain ⟨t₃, B₃, rfl⟩ := exists_of_mem_priP hqr.2.1
    obtain ⟨h1, h2, h3, h4, h5⟩ := le_priR.1 hpq
    obtain ⟨-, h6, h7, h8, h9⟩ := le_priR.1 hqr
    refine le_priR.2 ⟨h1, h6, Subset.trans h7 h3, Subset.trans h4 h8, fun k hk hk' => ?_⟩
    by_cases h10 : k ∈ dom t₂
    · rw [app_eq_of_subset (isFn_of_mem_incS (opair_mem_priP.1 h2).1)
        (isFn_of_mem_incS (opair_mem_priP.1 h1).1) h3 h10]
      exact h9 k h10 hk'
    · exact h8 _ (h5 k hk h10)

theorem subset_of_dom_subset (hc : IsFn c omega) (hsn : IsFn s (dom s)) (htn : IsFn t (dom t)) (hs : s ⊆ c)
    (ht : t ⊆ c) (h : dom s ⊆ dom t) : s ⊆ t := fun w hw => by
  obtain ⟨a, ha, rfl⟩ := hsn.mem_iff.1 hw
  rw [← app_eq_of_subset hsn hc hs ha, app_eq_of_subset htn hc ht (h _ ha)]
  exact htn.opair_app_mem (h _ ha)

/-- The conditions that are compatible with a sequence are closed upwards. -/
theorem priG_up (hc : IsFn c omega) (hp : p ∈ priG U κ c) (h : Le (priP U κ) (priR U κ) p q) :
    q ∈ priG U κ c := by
  obtain ⟨s, A, rfl⟩ := exists_of_mem_priP h.1
  obtain ⟨t, B, rfl⟩ := exists_of_mem_priP h.2.1
  obtain ⟨h1, h2, h3, h4, h5⟩ := le_priR.1 h
  obtain ⟨-, h6, h7⟩ := opair_mem_priG.1 hp
  refine opair_mem_priG.2 ⟨h2, Subset.trans h3 h6, fun k hk hk' => ?_⟩
  by_cases h8 : k ∈ dom s
  · rw [app_eq_of_subset (isFn_of_mem_incS (opair_mem_priP.1 h1).1) hc h6 h8]
    exact h5 k h8 hk'
  · exact h4 _ (h7 k hk h8)

/-- Any two conditions that are compatible with a sequence have a common extension of this kind. -/
theorem priG_dir (hU : ∀ A, A ∈ U → ∀ B, B ∈ U → A ∩ B ∈ U) (hc : IsFn c omega) (hp : p ∈ priG U κ c)
    (hq : q ∈ priG U κ c) : ∃ r, r ∈ priG U κ c ∧ Le (priP U κ) (priR U κ) r p ∧
      Le (priP U κ) (priR U κ) r q := by
  have key : ∀ {s A t B : V}, opair s A ∈ priG U κ c → opair t B ∈ priG U κ c → dom s ⊆ dom t →
      opair t (A ∩ B) ∈ priG U κ c ∧ Le (priP U κ) (priR U κ) (opair t (A ∩ B)) (opair s A) ∧
        Le (priP U κ) (priR U κ) (opair t (A ∩ B)) (opair t B) := fun {s A t B} hp hq h => by
    obtain ⟨h1, h2, h3⟩ := opair_mem_priG.1 hp
    obtain ⟨h4, h5, h6⟩ := opair_mem_priG.1 hq
    obtain ⟨h7, h8, h9⟩ := opair_mem_priP.1 h1
    obtain ⟨h10, h11, h12⟩ := opair_mem_priP.1 h4
    have hr : opair t (A ∩ B) ∈ priP U κ := opair_mem_priP.2 ⟨h10, hU _ h8 _ h11, fun ξ hξ =>
      h12 ξ (mem_inter.1 hξ).2⟩
    have hs := isFn_of_mem_incS h7
    have ht := isFn_of_mem_incS h10
    refine ⟨opair_mem_priG.2 ⟨hr, h5, fun k hk hk' => mem_inter.2 ⟨h3 k hk fun h' => hk' (h _ h'),
      h6 k hk hk'⟩⟩, le_priR.2 ⟨hr, h1, subset_of_dom_subset hc hs ht h2 h5 h, fun z hz =>
        (mem_inter.1 hz).1, fun k hk hk' => ?_⟩, le_priR.2 ⟨hr, h4, Subset.refl _, fun z hz =>
          (mem_inter.1 hz).2, fun k hk hk' => (hk' hk).elim⟩⟩
    rw [← app_eq_of_subset ht hc h5 hk]
    refine h3 k ?_ hk'
    have h13 := h5 _ (ht.opair_app_mem hk)
    obtain ⟨a, ha, h14⟩ := hc.mem_iff.1 h13
    exact (opair_inj.1 h14).1 ▸ ha
  obtain ⟨s, A, rfl⟩ := exists_of_mem_priP ((mem_sep (by prove_def)).1 hp).1
  obtain ⟨t, B, rfl⟩ := exists_of_mem_priP ((mem_sep (by prove_def)).1 hq).1
  have hO : ∀ {s A : V}, opair s A ∈ priG U κ c → IsOrd (dom s) := fun {s A} h => by
    obtain ⟨n, hn, h1⟩ := mem_FinSeq.1 (mem_incS.1 (opair_mem_priP.1 (opair_mem_priG.1 h).1).1).1
    exact h1.dom_eq ▸ isOrd_of_mem_omega hn
  rcases (hO hp).mem_or_subset (hO hq) with h1 | h1
  · obtain ⟨h2, h3, h4⟩ := key hp hq ((hO hq).1 _ h1)
    exact ⟨_, h2, h3, h4⟩
  · obtain ⟨h2, h3, h4⟩ := key hq hp h1
    exact ⟨_, h2, h4, h3⟩

end Poset

namespace IsIteration

variable {V : Type u} [L.Structure V] [IsZFC V] {U κ δ x y : V} {M : V → V → Prop} {i : V → V → V → V}
  (h : IsIteration (fun _ => True) U κ M i)

include h

/-- The critical sequence `⟨κ_n : n < ω⟩` meets every dense set `D ∈ M_ω` of the Prikry forcing of `j(U)`.
Let `D = j(d)(⟨κ_0, …, κ_{n-1}⟩)`. By the theorem of Rowbottom there is `A ∈ U` such that, for each `k`, either
every increasing sequence `t` of length `k` of elements of `A` has a condition `(t, B) ∈ d(t ↾ n)`, or none
has. For an increasing sequence `s` of length `n` of elements of `A`, the condition `(s, A \ max s)` has an
extension `(t, B) ∈ d(s)`, so the first case holds for the length `k` of `t`. Then `⟨κ_0, …, κ_{k-1}⟩` has a
condition with `B ∈ U_k` in the image of `d` in `M_k`, and all `κ_m`, for `m ≥ k`, belong to the image of `B`
in `M_ω`. -/
theorem exists_mem_priG {D : V} (hD : M omega D) (hDP : D ⊆ priP (i ∅ omega U) (i ∅ omega κ))
    (hdense : ∀ p, p ∈ priP (i ∅ omega U) (i ∅ omega κ) → ∃ q, q ∈ D ∧
      Le (priP (i ∅ omega U) (i ∅ omega κ)) (priR (i ∅ omega U) (i ∅ omega κ)) q p) :
    ∃ p, p ∈ priG (i ∅ omega U) (i ∅ omega κ) (critS i κ) ∧ p ∈ D := by
  have hT := isInnerModel_true (V := V)
  have hω := omega_mem_succ (V := V)
  have hE := h.emb_zero hω
  have hM := h.isInnerModel hT hω
  have h0 := h.ult_zero hT
  obtain ⟨n, d, hn, -, -, hd, rfl⟩ := h.exists_rep hT hω hD
  have hn' := mem_succ_of_mem_omega hn
  have hfix : ∀ {k m}, k ∈ succ (omega : V) → m ∈ (omega : V) → i ∅ k m = m := fun hk hm => by
    refine h.map_eq hT hk (empty_mem_succ hk) empty_mem_omega ?_
    rw [h.map_zero (h.κ_mem hT)]
    exact h.isOrd.trans hm (h.omega_mem hT)
  -- the sequences `s` for which `d(s)` is dense
  have hS : S1T fun A (c : Fin 4 → A) => sep (FinSeq (c 0)) fun s => ∀ p, p ∈ priP (c 1) (c 0) →
      ∃ q, q ∈ app (c 2) s ∧ q ∈ priP (c 1) (c 0) ∧ p ∈ priP (c 1) (c 0) ∧
        opair q p ∈ priR (c 1) (c 0) := by prove_s1
  have h1 := h.mem_iff hT hω hn hn' (T := sep (FinSeq κ) fun s => ∀ p, p ∈ priP U κ →
      ∃ q, q ∈ app d s ∧ q ∈ priP U κ ∧ p ∈ priP U κ ∧ opair q p ∈ priR U κ) trivial
  rw [hE.map_s1T₄ hT hM (F := fun _ k u d _ => sep (FinSeq k) fun s => ∀ p, p ∈ priP u k →
    ∃ q, q ∈ app d s ∧ q ∈ priP u k ∧ p ∈ priP u k ∧ opair q p ∈ priR u k) hS (a := κ) (b := U) (c := d)
      (d := d) trivial trivial trivial trivial, mem_sep (by prove_def)] at h1
  obtain ⟨A₀, hA₀, h2⟩ := h1.1 ⟨h.rst_mem_FinSeq hT hω hn hn', hdense⟩
  -- the homogeneous set
  obtain ⟨A₁, hA₁, h3⟩ := h0.exists_homogeneous hT (T := sep (FinSeq κ) fun t =>
    ∃ B, B ∈ U ∧ opair t B ∈ app d (rst t n)) trivial
  have hA := h0.inter hT hA₀ hA₁
  set A := A₀ ∩ A₁ with hAd
  have hAκ := h0.subset A hA
  obtain ⟨s, hs⟩ : ∃ s, s ∈ incS A n := by
    by_contra h4
    have h5 := (hE.d1_iff hT hM (P := fun A (c : Fin 2 → A) => ∀ s, s ∈ incS (c 0) (c 1) →
      s ∉ incS (c 0) (c 1)) (by prove_s1) ![A, n] fun _ => trivial).2 fun s hs _ => h4 ⟨s, hs⟩
    have h6 : ∀ s, s ∈ incS (i ∅ omega A) (i ∅ omega n) → s ∉ incS (i ∅ omega A) (i ∅ omega n) := h5
    rw [hfix hω hn] at h6
    have h7 := h.rst_mem_incS hT hω hn hn' hA
    exact h6 _ h7 h7
  have hsκ : s ∈ incS κ n := incS_mono hAκ n _ hs
  have hsd : dom s = n := (mem_incS.1 hs).2.1
  have hsF := (mem_incS.1 hsκ).1
  have hsf : IsFunc s n κ := by
    obtain ⟨m, -, hm⟩ := mem_FinSeq.1 hsF
    exact (hm.dom_eq.symm.trans hsd) ▸ hm
  -- the elements of `A` above `s`
  have hC : S1T fun A (c : Fin 4 → A) => sep (c 0) fun ξ => ∀ k, k ∈ dom (c 1) → app (c 1) k ∈ ξ := by
    prove_s1
  have hAs : sep A (fun ξ => ∀ k, k ∈ dom s → app s k ∈ ξ) ∈ U := by
    refine (h0.mem_iff _ trivial fun z hz => hAκ _ ((mem_sep (by prove_def)).1 hz).1).2 ?_
    rw [h0.emb.map_s1T₄ hT (h0.isInnerModel hT) (F := fun _ a s _ _ => sep a fun ξ =>
      ∀ k, k ∈ dom s → app s k ∈ ξ) hC (a := A) (b := s) (c := s) (d := s) trivial trivial trivial trivial,
      h0.map_FinSeq hT hsF, mem_sep (by prove_def)]
    exact ⟨(h0.mem_iff A trivial hAκ).1 hA, fun k hk => hsf.app_mem (hsd ▸ hk)⟩
  set As := sep A (fun ξ => ∀ k, k ∈ dom s → app s k ∈ ξ) with hAsd
  have hsP : opair s As ∈ priP U κ := opair_mem_priP.2 ⟨hsd.symm ▸ hsκ, hAs, fun ξ hξ =>
    ((mem_sep (by prove_def)).1 hξ).2⟩
  obtain ⟨q, hqd, hq1, hq2, hq3⟩ := ((mem_sep (by prove_def)).1 (h2 s (incS_mono
    (fun z hz => (mem_inter.1 hz).1) n _ hs))).2 _ hsP
  obtain ⟨t, B, rfl⟩ := exists_of_mem_priP hq1
  obtain ⟨-, -, hst, -, htA⟩ := le_priR.1 ⟨hq1, hq2, hq3⟩
  obtain ⟨htκ, hBU, -⟩ := opair_mem_priP.1 hq1
  have htf := isFn_of_mem_incS htκ
  obtain ⟨k, hk, hkf⟩ := mem_FinSeq.1 (mem_incS.1 htκ).1
  obtain rfl : dom t = k := hkf.dom_eq
  have hnk : n ⊆ dom t := hsd ▸ dom_mono hst
  have hts : rst t n = s := rst_eq_of_fn_subset hsf.isFn htf hst
  have htA' : t ∈ incS A₁ (dom t) := by
    refine mem_incS.2 ⟨mem_FinSeq.2 ⟨_, hk, htf.isFunc fun l hl => ?_⟩, rfl, (mem_incS.1 htκ).2.2⟩
    by_cases hl' : l ∈ dom s
    · rw [app_eq_of_subset hsf.isFn htf hst (hsd ▸ hl')]
      obtain ⟨m, -, hm⟩ := mem_FinSeq.1 (mem_incS.1 hs).1
      exact (mem_inter.1 (hm.app_mem (hm.dom_eq ▸ hl'))).2
    · exact (mem_inter.1 ((mem_sep (by prove_def)).1 (htA l hl hl')).1).2
  have h4 := (h3 _ hk).resolve_right fun h5 => h5 t htA' ((mem_sep (by prove_def)).2
    ⟨(mem_incS.1 htκ).1, B, hBU, by rwa [hts]⟩)
  -- the transfer to the stage `k`
  set k := dom t with hkd
  have hk' := mem_succ_of_mem_omega hk
  have hkk : k ∈ succ k := mem_succ.2 (.inr rfl)
  have hMk := h.isInnerModel hT hk'
  have hTs : S1T fun A (c : Fin 4 → A) => sep (FinSeq (c 0)) fun t =>
      ∃ B, B ∈ c 1 ∧ opair t B ∈ app (c 2) (rst t (c 3)) := by prove_s1
  have h5 := (h.mem_iff hT hk' hk hkk trivial).2 ⟨A₁, hA₁, h4⟩
  rw [(h.emb_zero hk').map_s1T₄ hT hMk (F := fun _ a u d n => sep (FinSeq a) fun t =>
    ∃ B, B ∈ u ∧ opair t B ∈ app d (rst t n)) hTs (a := κ) (b := U) (c := d) (d := n) trivial trivial
      trivial trivial, hfix hk' hn, mem_sep (by prove_def), rst_rst hnk] at h5
  obtain ⟨h6, B', hB', h7⟩ := h5
  have hEk := h.emb _ hω k hk'
  have hnk' : n ∈ succ k := ((isOrd_of_mem_omega hn).mem_succ_iff (isOrd_of_mem_omega hk)).2 hnk
  have h8 := h.rst_mem_FinSeq hT hk' hn hnk'
  have hUM : M k (i ∅ k U) := (h.emb_zero hk').mem _ trivial
  have hdM : M k (i ∅ k d) := (h.emb_zero hk').mem _ trivial
  have hBM : M k B' := hMk.trans _ _ hUM hB'
  have hFM : M k (FinSeq (i ∅ k κ)) := hMk.s1T_mem₄ (F := fun _ a _ _ _ => FinSeq a) (by prove_s1)
    (hMk.ord _ (h.isOrd_crit hT hk')) (hMk.ord _ (h.isOrd_crit hT hk')) (hMk.ord _ (h.isOrd_crit hT hk'))
      (hMk.ord _ (h.isOrd_crit hT hk'))
  have h9 := (hEk.mem_iff hMk hM (hMk.opair (hMk.trans _ _ hFM h6) hBM)
    (hMk.app hdM (hMk.trans _ _ hFM h8))).2 h7
  rw [hEk.map_app hMk hM hdM (hMk.trans _ _ hFM h8), h.map_FinSeq hT hω hk' hk h8,
    h.comp _ hω k hk' ∅ (empty_mem_succ hk') d ((h.zero d).2 trivial),
    hEk.map_s1T₄ hMk hM (F := fun _ a b _ _ => opair a b) (by prove_s1) (hMk.trans _ _ hFM h6) hBM hBM hBM,
    h.map_FinSeq hT hω hk' hk h6] at h9
  refine ⟨_, opair_mem_priG.2 ⟨hDP _ h9, rst_subset, fun m hm hm' => ?_⟩, h9⟩
  rw [(h.rst_mem hT hk).2.2.1] at hm'
  rw [h.app_critS hm]
  have hmO := isOrd_of_mem_omega hm
  have hkO := isOrd_of_mem_omega hk
  exact h.crit_mem_map' hT hω hm ((hkO.mem_succ_iff hmO).2 ((hmO.mem_or_subset hkO).resolve_left hm')) hB'

/-- **Remark 6.56, (1)** (`rem:6.56(1)`). The critical sequence `⟨κ_n : n < ω⟩` is an `M_ω`-generic Prikry
sequence for `j(U)`. The notes state this without proof. The proof is by the theorem of Rowbottom
(`IsIteration.exists_mem_priG`). -/
theorem isPrikrySeq : IsPrikrySeq (M omega) (i ∅ omega U) (i ∅ omega κ) (critS i κ) := by
  have hT := isInnerModel_true (V := V)
  have hω := omega_mem_succ (V := V)
  have hE := h.emb_zero hω
  have hM := h.isInnerModel hT hω
  have h0 := h.ult_zero hT
  have hc : IsFn (critS i κ) omega := isFn_lam _ (h.dt (.const _) (.var 0) (.const _))
  have hU : ∀ A, A ∈ i ∅ omega U → ∀ B, B ∈ i ∅ omega U → A ∩ B ∈ i ∅ omega U :=
    (hE.d1_iff hT hM (P := fun A (c : Fin 1 → A) => ∀ x, x ∈ c 0 → ∀ y, y ∈ c 0 → x ∩ y ∈ c 0)
      (by prove_s1) ![U] fun _ => trivial).2 fun A hA B hB => h0.inter hT hA hB
  exact ⟨hc.isFunc fun n hn => h.app_critS hn ▸ h.crit_lt hT hω hn, fun p hp => ((mem_sep (by prove_def)).1 hp).1,
    fun p q hp hq => priG_up hc hp hq, fun p q hp hq => priG_dir hU hc hp hq,
    fun D hD hDP hdense => h.exists_mem_priG hD hDP hdense⟩

/-- The model `M_ω[⟨κ_n : n < ω⟩]` is a generic extension of `M_ω` by the Prikry forcing of `j(U)`. -/
theorem genData : GenData (M omega) (priP (i ∅ omega U) (i ∅ omega κ)) (priR (i ∅ omega U) (i ∅ omega κ))
    (priG (i ∅ omega U) (i ∅ omega κ) (critS i κ)) := by
  have hT := isInnerModel_true (V := V)
  have hω := omega_mem_succ (V := V)
  have hE := h.emb_zero hω
  have hM := h.isInnerModel hT hω
  have hU := hE.mem U trivial
  have hκ := hE.mem κ trivial
  exact ⟨hM, hM.s1T_mem₄ (F := fun _ u k _ _ => priP u k) (by prove_s1) hU hκ hκ hκ,
    hM.s1T_mem₄ (F := fun _ u k _ _ => priR u k) (by prove_s1) hU hκ hκ hκ,
    isPoset_pri ((hE.mem_iff hT hM trivial trivial).2 ((h.ult_zero hT).self_mem hT)), h.isPrikrySeq.2⟩

end IsIteration

end Woodin2019
