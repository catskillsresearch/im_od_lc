module

public import Woodin2019.Section1.Extenders
public import Woodin2019.Section1.LargeCardinalsUltrapower
public import Woodin2019.Section1.InnerModelsCounterexample
public import Woodin2019.Section1.LargeCardinalsSupercompact
public import Woodin2019.Section6.GenericityArithmetic
public import Woodin2019.Section6.Universality

/-!
# The claims on elementary embeddings and extenders (Section 1.4)

Let `j : N → M` be an elementary embedding between inner models, let `η` be an ordinal, and let `η̄` be
the least ordinal with `η ≤ j(η̄)`, which is `lenBase j η`. The `N`-extender `E = ⟨E_s : s ∈ [η]^{<ω}⟩` of
length `η` defined by `j` is `derExt N j η`.

## Main definitions

* `finsK X k`: the set `[X]^k` of the subsets of `X` with `k` elements, for `k < ω`.
* `posMap t s a`: the map `π_ts : [η̄]^{|t|} → [η̄]^{|s|}`, for `s ⊆ t`.
* `IsSameType a b t s`: the structures `(a, b, <)` and `(t, s, <)` are isomorphic.
* `IsUFIn N U X`: `U` is an ultrafilter on `P(X) ∩ N`.

## Main results

* `text1_4_moved`, `text1_4_crit`, `text1_4_crit_measurable`: the critical point of an elementary
  embedding exists, is regular in `N`, and is measurable if `N = V`.
* `text1_4_pi`: `b = π_ts(a)` if and only if `(a, b, <) ≅ (t, s, <)`.
* `text1_4_ultrafilter`, `text1_4_complete`, `text1_4_size`: `E_s` is an ultrafilter on
  `P([η̄]^{<ω}) ∩ N` that contains `[η̄]^{|s|}`, and it is countably complete if `N = V`.
* `text1_4_coherence`: `E_s` is the image of `E_t` under `π_ts`.
* `lemma1_34`: the extender is determined by the function `F(X) = j(X) ∩ η^{<ω}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-! ### Definitions -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set `[X]^k` of the subsets of `X` with `k` elements, for `k < ω`: the ranges of the one-to-one
sequences of length `k` in `X`. -/
noncomputable def finsK (X k : V) : V := sep (fins X) fun A => ∃ t, t ∈ FinSeq X ∧ dom t = k ∧
  ran t = A ∧ ∀ i, i ∈ dom t → ∀ i', i' ∈ dom t → app t i = app t i' → i = i'

@[defn] protected theorem DT.finsK {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => finsK (f c) (g c) := by unfold Woodin2019.finsK; prove_def

theorem S1T.finsK {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) :
    S1T fun A c => finsK (f A c) (g A c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init.comp_init
  unfold Woodin2019.finsK; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.finsK ?_ ?_)

/-- The map `π_ts : [η̄]^{|t|} → [η̄]^{|s|}` for finite sets `s ⊆ t` of ordinals: `π_ts(a)` is the set of
the elements of `a` whose position in `a` is the position in `t` of an element of `s`. -/
noncomputable def posMap (t s a : V) : V := sep a fun x => ∃ y, y ∈ s ∧ col a x = col t y

@[defn] protected theorem DT.posMap {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => posMap (f c) (g c) (h c) := by unfold Woodin2019.posMap; prove_def

/-- The set `U` is an **ultrafilter on `P(X) ∩ N`**. -/
structure IsUFIn (N : V → Prop) (U X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ X ∧ N A
  empty_notMem : ∅ ∉ U
  univ_mem : X ∈ U
  inter : ∀ A B, A ∈ U → B ∈ U → A ∩ B ∈ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ X → N B → B ∈ U
  ultra : ∀ A, A ⊆ X → N A → A ∈ U ∨ X \ A ∈ U

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {N M : V → Prop} {j : V → V} {η κ : V}

/-! ### Finite sets of ordinals -/

/-- The structures `(a, b, <)` and `(t, s, <)` are isomorphic, for sets of ordinals `b ⊆ a` and
`s ⊆ t`. -/
def IsSameType (a b t s : V) : Prop := b ⊆ a ∧ s ⊆ t ∧ ∃ g, IsBij g a t ∧
  (∀ x x', x ∈ a → x' ∈ a → (app g x ∈ app g x' ↔ x ∈ x')) ∧ ∀ x, x ∈ a → (app g x ∈ s ↔ x ∈ b)

/-- A natural number does not inject into a smaller one. -/
theorem lc_not_leC {k m : V} (hk : k ∈ (omega : V)) (hm : m ∈ k) : ¬ k ≼ᶜ m := fun h => by
  have hm' := isOrd_omega.trans hm hk
  have h1 : succ m ⊆ k := fun z hz => by
    rcases mem_succ.1 hz with h2 | rfl
    exacts [(isOrd_of_mem_omega hk).trans h2 hm, hm]
  exact (fnt_of_mem_fins (self_mem_fins hm')).not_insert_leC m (mem_irrefl m)
    ((leC_of_subset h1).trans h)

/-- An ordinal of the size of the natural number `k` is `k`. -/
theorem lc_eq_of_leC {k α : V} (hk : k ∈ (omega : V)) (hα : IsOrd α) (h1 : α ≼ᶜ k) (h2 : k ≼ᶜ α) :
    α = k := by
  have hω : α ∈ (omega : V) := (hα.mem_or_subset isOrd_omega).resolve_right fun h =>
    not_omega_leC_of_mem_fins (self_mem_fins hk) ((leC_of_subset h).trans h1)
  rcases hα.trichotomy (isOrd_of_mem_omega hk) with h | h | h
  · exact (lc_not_leC hk h h2).elim
  · exact h
  · exact (lc_not_leC hω h h1).elim

/-- The elements of `[X]^k` are the subsets of `X` that have the size of the natural number `k`. -/
theorem mem_finsK {X k A : V} : A ∈ finsK X k ↔ A ⊆ X ∧ k ∈ (omega : V) ∧ A ≼ᶜ k ∧ k ≼ᶜ A := by
  have key : ∀ {g ζ : V}, IsOrd ζ → IsBij g ζ A → A ≼ᶜ ζ ∧ ζ ≼ᶜ A := by
    rintro g ζ hζ ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, leC_of (F := app g) (fun i hi => h1.app_mem hi) h2⟩
    have h4 : ∀ y, y ∈ A → (lst fun i => i ∈ ζ ∧ app g i = y) ∈ ζ ∧
        app g (lst fun i => i ∈ ζ ∧ app g i = y) = y := fun y hy => by
      obtain ⟨i, hi, h5⟩ := h3 y hy
      exact (lst_spec (P := fun i => i ∈ ζ ∧ app g i = y) (hζ.mem hi) ⟨hi, h5⟩).2.1
    exact leC_of (F := fun y => lst fun i => i ∈ ζ ∧ app g i = y) (fun y hy => (h4 y hy).1)
      fun a b ha hb h => (h4 a ha).2.symm.trans (h ▸ (h4 b hb).2)
  rw [finsK, mem_sep]
  constructor
  · rintro ⟨hA, t, ht, rfl, rfl, hinj⟩
    obtain ⟨hn, htf⟩ := mem_FinSeq_dom ht
    refine ⟨fins_subset hA, hn, key (g := t) (isOrd_of_mem_omega hn) ⟨⟨?_, fun a b ha hb => hinj a ha b hb⟩, fun y hy => ?_⟩⟩
    · exact htf.isFn.isFunc fun i hi => mem_ran.2 ⟨i, htf.opair_app_mem hi⟩
    · obtain ⟨i, hi⟩ := mem_ran.1 hy
      have h3 := (opair_mem_prod.1 (htf.1 _ hi)).1
      exact ⟨i, h3, ((htf.opair_mem_iff h3).1 hi).symm⟩
  · rintro ⟨hAX, hk, h1, h2⟩
    have hA : SizeLt A omega := ⟨k, hk, h1⟩
    refine ⟨mem_fins_of_subset (mem_fins_of_sizeLt hA) hAX, ?_⟩
    obtain ⟨ζ, hζ, g, hg⟩ := exists_isBij isCard_omega hA
    have hζO := isOrd_of_mem_omega hζ
    obtain ⟨h3, h4⟩ := key hζO hg
    obtain rfl : ζ = k := lc_eq_of_leC hk hζO (h4.trans h1) (h2.trans h3)
    obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hg
    refine ⟨g, mem_FinSeq.2 ⟨ζ, hk, hg1.isFn.isFunc fun i hi => hAX _ (hg1.app_mem hi)⟩, hg1.dom_eq,
      SetModel.ext fun y => ?_, by
      rw [hg1.dom_eq]; exact fun a ha b hb => hg2 a b ha hb⟩
    rw [mem_ran]
    constructor
    · rintro ⟨i, hi⟩
      exact (opair_mem_prod.1 (hg1.1 _ hi)).2
    · intro hy
      obtain ⟨i, hi, rfl⟩ := hg3 y hy
      exact ⟨i, hg1.opair_app_mem hi⟩

theorem finsK_subset (X k : V) : finsK X k ⊆ fins X := fun _ h => ((mem_sep).1 h).1

theorem exists_mem_finsK {X s : V} (hs : s ∈ fins X) : ∃ k, k ∈ (omega : V) ∧ s ∈ finsK X k := by
  have h1 := fnt_of_mem_fins hs
  exact ⟨crd s, h1.crd_mem, mem_finsK.2 ⟨fins_subset hs, h1.crd_mem, leC_crd s, crd_leC s⟩⟩

/-- A set of `k` ordinals has the order type `k`. -/
theorem lc_otp_eq {X k a : V} (hX : IsOrd X) (ha : a ∈ finsK X k) : col a a = k := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_finsK.1 ha
  have hO : ∀ x, x ∈ a → IsOrd x := fun x hx => hX.mem (h1 x hx)
  have h5 : col a a ≼ᶜ a := by
    rw [col_eq, show a ∩ a = a from SetModel.ext fun z => by rw [mem_inter, and_self] ]
    exact repl_leC a
  have h6 : a ≼ᶜ col a a := leC_of (F := col a) (fun x hx => col_mem_col hx hx)
    fun x y hx hy h => (isExt_of_isOrd hO).col_inj hx hy h
  exact lc_eq_of_leC h2 (isOrd_otp hO) (h5.trans h3) (h4.trans h6)

theorem S1T.posMap {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g)
    (hh : S1T h) : S1T fun A c => posMap (f A c) (g A c) (h A c) := by
  have hf1 := hf.comp_init.comp_init
  have hg1 := hg.comp_init
  have hh1 := hh.comp_init.comp_init
  unfold Woodin2019.posMap
  exact .sep hh (.bex hg1 (.eq (.lc_col hh1 (by prove_s1)) (.lc_col hf1 (by prove_s1))))

theorem mem_posMap {t s a x : V} : x ∈ posMap t s a ↔ x ∈ a ∧ ∃ y, y ∈ s ∧ col a x = col t y := mem_sep

/-- The map `π_ts` depends only on the set of the positions in `t` of the elements of `s`. -/
theorem posMap_eq (t s a : V) : posMap t s a = sep a fun x => col a x ∈ repl s (col t) :=
  SetModel.ext fun x => by rw [mem_posMap, mem_sep, mem_repl]

/-- The set of the positions of the elements of `s` in a finite set `t` is hereditarily finite. -/
theorem lc_pos_mem_Vs {X t s : V} (ht : t ∈ fins X) (hs : s ⊆ t) : repl s (col t) ∈ Vs (omega : V) :=
  mem_Vs_omega_of_fins (repl_mem_fins (fins_of_subset ht hs) fun x _ => lc_col_mem_Vs ht x)

theorem posMap_subset (t s a : V) : posMap t s a ⊆ a := fun _ h => (mem_posMap.1 h).1

theorem posMap_self {t s : V} (ht : ∀ x, x ∈ t → IsOrd x) (hs : s ⊆ t) : posMap t s t = s :=
  SetModel.ext fun x => by
    rw [mem_posMap]
    constructor
    · rintro ⟨hx, y, hy, h⟩
      exact (isExt_of_isOrd ht).col_inj hx (hs y hy) h ▸ hy
    · exact fun hx => ⟨hs x hx, x, hx, rfl⟩

/-- Running text of Section 1.4 (`txt:1.4-pi`): the definition of the map
`π_ts : [η̄]^{|t|} → [η̄]^{|s|}`, for `s ⊆ t`, by the condition `(a, b, <) ≅ (t, s, <)`. For every
`a ∈ [Y]^{|t|}` there is exactly one such `b`, and it is `posMap t s a`. -/
theorem text1_4_pi {X Y k t s a b : V} (hX : IsOrd X) (hY : IsOrd Y) (ht : t ∈ finsK X k) (hs : s ⊆ t)
    (ha : a ∈ finsK Y k) : IsSameType a b t s ↔ b = posMap t s a := by
  have hOa : ∀ x, x ∈ a → IsOrd x := fun x hx => hY.mem ((mem_finsK.1 ha).1 x hx)
  have hOt : ∀ x, x ∈ t → IsOrd x := fun x hx => hX.mem ((mem_finsK.1 ht).1 x hx)
  have hea := isExt_of_isOrd hOa
  have het := isExt_of_isOrd hOt
  constructor
  · rintro ⟨hb, -, g, ⟨⟨hg1, hg2⟩, hg3⟩, hg4, hg5⟩
    have h1 : ∀ x, x ∈ a → col a x = col t (app g x) := fun x hx => by
      refine mem_induction (P := fun x => x ∈ a → col a x = col t (app g x)) (by prove_def)
        (fun x ih hx => SetModel.ext fun z => ?_) x hx
      rw [mem_col, mem_col]
      constructor
      · rintro ⟨y, hy, hya, rfl⟩
        exact ⟨app g y, (hg4 y x hya hx).2 hy, hg1.app_mem hya, ih y hy hya⟩
      · rintro ⟨y, hy, hyt, rfl⟩
        obtain ⟨y, hya, rfl⟩ := hg3 y hyt
        have h2 := (hg4 y x hya hx).1 hy
        exact ⟨y, h2, hya, (ih y h2 hya).symm⟩
    refine SetModel.ext fun x => ?_
    rw [mem_posMap]
    constructor
    · exact fun hx => ⟨hb x hx, _, (hg5 x (hb x hx)).2 hx, h1 x (hb x hx)⟩
    · rintro ⟨hx, y, hy, h2⟩
      rw [h1 x hx] at h2
      exact (hg5 x hx).1 (het.col_inj (hg1.app_mem hx) (hs y hy) h2 ▸ hy)
  · rintro rfl
    have h1 : ∀ x, x ∈ a → ∃ y, y ∈ t ∧ col t y = col a x := fun x hx => by
      have h2 := col_mem_col (m := a) hx hx
      rw [lc_otp_eq hY ha, ← lc_otp_eq hX ht] at h2
      obtain ⟨y, hy, -, h3⟩ := mem_col.1 h2
      exact ⟨y, hy, h3.symm⟩
    have h1' : ∀ y, y ∈ t → ∃ x, x ∈ a ∧ col a x = col t y := fun x hx => by
      have h2 := col_mem_col (m := t) hx hx
      rw [lc_otp_eq hX ht, ← lc_otp_eq hY ha] at h2
      obtain ⟨y, hy, -, h3⟩ := mem_col.1 h2
      exact ⟨y, hy, h3.symm⟩
    let F : V → V := fun x => sUnion (sep t fun y => col t y = col a x)
    have hF : ∀ x, x ∈ a → F x ∈ t ∧ col t (F x) = col a x := fun x hx => by
      obtain ⟨y, hy, h2⟩ := h1 x hx
      have h3 : sep t (fun y => col t y = col a x) = upair y y := SetModel.ext fun z => by
        rw [mem_sep, mem_upair, or_self]
        exact ⟨fun h4 => het.col_inj h4.1 hy (h4.2.trans h2.symm), fun h4 => h4 ▸ ⟨hy, h2⟩⟩
      have h4 : F x = y := by change sUnion _ = y; rw [h3, lc_sUnion_singleton]
      rw [h4]; exact ⟨hy, h2⟩
    have hFd : DT fun c : Fin 1 → V => F (c 0) := by prove_def
    have hg : ∀ x, x ∈ a → app (SetModel.lam a F) x = F x := fun x hx => app_lam hx hFd
    have hbij : IsBij (SetModel.lam a F) a t := by
      refine ⟨⟨(isFn_lam a hFd).isFunc fun x hx => hg x hx ▸ (hF x hx).1, fun x x' hx hx' h2 => ?_⟩,
        fun y hy => ?_⟩
      · rw [hg x hx, hg x' hx'] at h2
        exact hea.col_inj hx hx' ((hF x hx).2.symm.trans (h2 ▸ (hF x' hx').2))
      · obtain ⟨x, hx, h2⟩ := h1' y hy
        refine ⟨x, hx, het.col_inj (hg x hx ▸ (hF x hx).1) hy ?_⟩
        rw [hg x hx, (hF x hx).2, h2]
    refine ⟨posMap_subset t s a, hs, SetModel.lam a F, hbij, fun x x' hx hx' => ?_, fun x hx => ?_⟩
    · rw [hg x hx, hg x' hx', ← het.col_mem_iff (hF x hx).1, (hF x hx).2, (hF x' hx').2,
        hea.col_mem_iff hx]
    · rw [hg x hx, mem_posMap]
      constructor
      · exact fun h2 => ⟨hx, _, h2, (hF x hx).2.symm⟩
      · rintro ⟨-, y, hy, h2⟩
        exact het.col_inj (hs y hy) (hF x hx).1 (h2.symm.trans (hF x hx).2.symm) ▸ hy

/-- The values of `π_ts` are in `[Y]^{|s|}`. -/
theorem posMap_mem {X Y k m t s a : V} (hX : IsOrd X) (hY : IsOrd Y) (ht : t ∈ finsK X k) (hs : s ⊆ t)
    (hsm : s ∈ finsK X m) (ha : a ∈ finsK Y k) : posMap t s a ∈ finsK Y m := by
  obtain ⟨-, -, g, ⟨⟨hg1, hg2⟩, hg3⟩, -, hg5⟩ := (text1_4_pi hX hY ht hs ha).2 rfl
  obtain ⟨-, h1, h2, h3⟩ := mem_finsK.1 hsm
  have hb := posMap_subset t s a
  refine mem_finsK.2 ⟨fun x hx => (mem_finsK.1 ha).1 x (hb x hx), h1, .trans ?_ h2, h3.trans ?_⟩
  · exact leC_of (F := app g) (fun x hx => (hg5 x (hb x hx)).2 hx) fun x y hx hy h =>
      hg2 x y (hb x hx) (hb y hy) h
  · have h4 : s = repl (posMap t s a) (app g) := SetModel.ext fun y => by
      rw [mem_repl]
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := hg3 y (hs y hy)
        exact ⟨x, (hg5 x hx).1 hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hg5 x (hb x hx)).2 hx
    have h5 : repl (posMap t s a) (app g) ≼ᶜ posMap t s a := repl_leC _
    rwa [← h4] at h5

omit [IsZFC V] in
/-- An elementary embedding of the universe in a transitive class, as an embedding of the class of all
sets. -/
theorem IsClassEmb.isEmbedding (h : IsClassEmb j (fun _ => True) M)
    (hM : IsInnerModel M) : IsEmbedding j M :=
  ⟨h.def_j, hM.definable, hM.trans, fun x => h.mem x trivial, fun φ c =>
    (h.elem φ c fun _ => trivial).trans (ld_rC_true φ c)⟩

theorem _root_.SetModel.IsEmbedding.lc_isInnerModel (h : IsEmbedding j M) : IsInnerModel M :=
  ⟨h.def_M, h.trans, fun _ hα => h.ord_mem hα, h.isZFC⟩

omit [IsZFC V] in
theorem _root_.SetModel.IsEmbedding.lc_isClassEmb (h : IsEmbedding j M) :
    IsClassEmb j (fun _ => True) M :=
  ⟨h.def_j, fun x _ => h.mem x, fun φ c _ => (h.elem φ c).trans (ld_rC_true φ c).symm⟩

section Embeddings

variable (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)

include h hN hM

/-! ### The critical point -/

/-- Running text of Section 1.4 (`txt:1.4-crit`): if the elementary embedding `j : N → M` is not the
identity, then it moves an ordinal, and so it has a critical point. If `j` fixes all ordinals then it
fixes all sets `x ∈ N`, by induction on `x`, since `N` contains an enumeration `g` of `x` by an ordinal
`ζ`, and the elements of `j(x)` are the sets `j(g)(ξ) = j(g(ξ))` for `ξ < j(ζ) = ζ`. -/
theorem text1_4_moved (hj : ∃ x, N x ∧ j x ≠ x) : ∃ κ, IsCritP j κ := by
  by_cases hO : ∃ α, IsOrd α ∧ j α ≠ α
  · obtain ⟨α, hα, h1⟩ := hO
    obtain ⟨h2, h3, h4⟩ := lst_spec (P := fun α => j α ≠ α) hα h1
      (DP.eq (h.lc_dt (.var 0)) (.var 0)).not
    exact ⟨_, h2, fun β hβ => by_contra fun h5 => h4 β hβ h5, h3⟩
  · push Not at hO
    obtain ⟨x, hx, h1⟩ := hj
    refine (h1 ?_).elim
    have hjd := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => h.lc_dt hf
    have hN' := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => hN.dp hf
    refine mem_induction (P := fun x => N x → j x = x) (by prove_def) (fun x ih hx => ?_) x hx
    obtain ⟨ζ, g, hζ, hg, ⟨⟨hg1, -⟩, hg2⟩, -⟩ := hN.exists_enum hx
    have hζN := hN.ord _ hζ
    have h2 : ∀ y, y ∈ j x → ∃ ξ, ξ ∈ j ζ ∧ app (j g) ξ = y :=
      (h.d1_iff hN hM (P := fun A (c : Fin 3 → A) => ∀ y, y ∈ c 0 → ∃ ξ, ξ ∈ c 1 ∧ app (c 2) ξ = y)
        (by prove_s1) ![x, ζ, g] fun i => by fin_cases i <;> assumption).2 hg2
    refine SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := h2 y hy
      rw [hO ζ hζ] at hξ
      have h3 := hg1.app_mem hξ
      have h4 := h.map_app hN hM hg (hN.trans _ _ hζN hξ)
      rw [ih _ h3 (hN.trans _ _ hx h3), hO ξ (hζ.mem hξ)] at h4
      exact h4 ▸ h3
    · exact ih y hy (hN.trans _ _ hx hy) ▸ (h.mem_iff hN hM (hN.trans _ _ hx hy) hx).2 hy

theorem lc_crit_mem (hκ : IsCritP j κ) : κ ∈ j κ := by
  have h1 := (h.isOrd_iff hN hM (hN.ord _ hκ.1)).2 hκ.1
  rcases (hκ.1.subset_iff h1).1 (h.subset_map hN hM hκ.1) with h2 | h2
  · exact h2
  · exact (hκ.2.2 h2.symm).elim

/-- Running text of Section 1.4 (`txt:1.4-crit-regular`): the critical point of an elementary embedding
`j : N → M` is an uncountable regular cardinal of `N`. If `f ∈ N` is a function from `α < κ` to `κ` that
is not bounded in `κ`, then `j(f)` is not bounded in `j(κ)` by `κ`, but `j(f)(ξ) = f(ξ) < κ` for all
`ξ < α`. -/
theorem text1_4_crit (hκ : IsCritP j κ) : IsRegIn N κ ∧ omega ∈ κ := by
  have hκκ := lc_crit_mem h hN hM hκ
  obtain ⟨hO, hfix, hne⟩ := hκ
  have hκN := hN.ord _ hO
  have hω : omega ∈ κ := by
    rcases isOrd_omega.trichotomy hO with h1 | h1 | h1
    · exact h1
    · refine (hne (h1 ▸ ?_)).elim
      exact h.map_s1T hN hM (f := fun _ (_ : Fin 0 → _) => omega) (by prove_s1) ![] fun i => i.elim0
    · exact (hne (ld_emb_Vs_omega hN hM h (ord_mem_Vs isLim_omega h1)).2).elim
  refine ⟨⟨⟨hO, ⟨_, hω⟩, fun ξ hξ => ?_⟩, fun α hα f hfN hf => ?_⟩, hω⟩
  · rcases (hO.mem hξ).succ.trichotomy hO with h1 | h1 | h1
    · exact h1
    · refine (hne ?_).elim
      have h2 := h.map_s1T hN hM (f := fun A (c : Fin 1 → A) => succ (c 0)) (by prove_s1) ![ξ]
        fun i => by fin_cases i; exact hN.ord _ (hO.mem hξ)
      change j (succ ξ) = succ (j ξ) at h2
      rw [← h1, h2, hfix ξ hξ]
    · rcases mem_succ.1 h1 with h1 | h1
      · exact (mem_irrefl _ (hO.trans h1 hξ)).elim
      · exact (mem_irrefl κ (by rwa [← h1] at hξ)).elim
  · by_contra hcon
    push Not at hcon
    have h1 : ∀ β, β ∈ j κ → ∃ ξ, ξ ∈ j α ∧ app (j f) ξ ∉ β :=
      (h.d1_iff hN hM (P := fun A (c : Fin 3 → A) => ∀ β, β ∈ c 0 → ∃ ξ, ξ ∈ c 1 ∧ app (c 2) ξ ∉ β)
        (by prove_s1) ![κ, α, f] fun i => by
          fin_cases i
          exacts [hκN, hN.trans _ _ hκN hα, hfN]).2 hcon
    obtain ⟨ξ, hξ, h2⟩ := h1 κ hκκ
    rw [hfix α hα] at hξ
    have h3 := hO.trans hξ hα
    refine h2 ?_
    rw [← hfix ξ h3, ← h.map_app hN hM hfN (hN.trans _ _ hκN h3), hfix _ (hf.app_mem hξ)]
    exact hf.app_mem hξ

omit h hN hM in
/-- Running text of Section 1.4 (`txt:1.4-crit-measurable`): the critical point `κ` of an elementary
embedding `j : V → M` is a measurable cardinal. The ultrafilter is `{A ⊆ κ | κ ∈ j(A)}`. -/
theorem text1_4_crit_measurable (h : IsEmbedding j M) (hκ : IsCritP j κ) : IsMeasurable κ := by
  have hκκ := h.lc_crit_mem hκ
  obtain ⟨⟨h2, h3⟩, hω⟩ := text1_4_crit h.lc_isClassEmb isInnerModel_true h.lc_isInnerModel hκ
  refine ⟨⟨h2, fun α hα f hf => h3 α hα f trivial hf⟩, hω, _, h.isUF_derUF hκκ, fun a ha h4 => ?_,
    h.isCompl_derUF hκκ hκ.1 hκ.2.1⟩
  have h5 := (h.lc_d0_iff (P := fun _ c => ∀ x, x ∈ c 0 → x = c 1) (by prove_d0)
    ![upair a a, a]).2 (fun x hx => (mem_upair.1 hx).elim id id) κ (h.mem_derUF.1 h4).2
  have h6 : κ = a := h5.trans (hκ.2.1 a ha)
  exact mem_irrefl κ (by rwa [← h6] at ha)

/-! ### The ultrafilters `E_s` -/

/-- Running text of Section 1.4 (`txt:1.4-ultrafilter`): for `s ∈ [η]^{<ω}` the set `E_s` is an
ultrafilter on `P([η̄]^{<ω}) ∩ N`. -/
theorem text1_4_ultrafilter (hη : IsOrd η) {s : V} (hs : s ∈ fins η) :
    IsUFIn N (app (derExt N j η) s) (fins (lenBase j η)) := by
  obtain ⟨hd, hdj, hsub⟩ := lc_fins_base h hN hM hη
  have hE := fun Z => lc_app_derExt h hN hs (Z := Z)
  have hsj : s ∈ j (fins (lenBase j η)) := hdj ▸ hsub s hs
  refine ⟨fun A hA => ?_, fun h1 => ?_, (hE _).2 ⟨Subset.refl _, hd, hsj⟩, fun A B hA hB => ?_,
    fun A B hA hAB hB hBN => ?_, fun A hA hAN => ?_⟩
  · obtain ⟨h1, h2, -⟩ := (hE A).1 hA
    exact ⟨h1, h2⟩
  · have h2 := ((hE _).1 h1).2.2
    rw [ld_emb_empty hN hM h] at h2
    exact notMem_empty _ h2
  · obtain ⟨h1, h2, h3⟩ := (hE A).1 hA
    obtain ⟨-, h4, h5⟩ := (hE B).1 hB
    refine (hE _).2 ⟨fun z hz => h1 z (mem_inter.1 hz).1, hN.inter h2 h4, ?_⟩
    have h6 := h.map_s1T hN hM (f := fun A (c : Fin 2 → A) => c 0 ∩ c 1) (by prove_s1) ![A, B]
      fun i => by fin_cases i <;> assumption
    change j (A ∩ B) = j A ∩ j B at h6
    exact h6 ▸ mem_inter.2 ⟨h3, h5⟩
  · obtain ⟨-, h2, h3⟩ := (hE A).1 hA
    exact (hE _).2 ⟨hB, hBN, (h.subset_iff hN hM h2 hBN).2 hAB s h3⟩
  · by_cases h1 : s ∈ j A
    · exact .inl ((hE _).2 ⟨hA, hAN, h1⟩)
    · refine .inr ((hE _).2 ⟨fun z hz => (mem_sdiff.1 hz).1, hN.sdiff hd hAN, ?_⟩)
      have h6 := h.map_s1T hN hM (f := fun A (c : Fin 2 → A) => c 0 \ c 1) (by prove_s1)
        ![fins (lenBase j η), A] fun i => by fin_cases i <;> assumption
      change j (fins (lenBase j η) \ A) = j (fins (lenBase j η)) \ j A at h6
      exact h6 ▸ mem_sdiff.2 ⟨hsj, h1⟩

theorem lc_map_finsK {X k : V} (hX : N X) (hk : k ∈ (omega : V)) :
    N (finsK X k) ∧ j (finsK X k) = finsK (j X) k := by
  obtain ⟨h1, h2⟩ := ld_emb_Vs_omega hN hM h (ord_mem_Vs isLim_omega hk)
  have hc : ∀ i, N (![X, k] i) := fun i => by fin_cases i <;> assumption
  have hf : S1T.{u} fun A (c : Fin 2 → A) => finsK (c 0) (c 1) := by prove_s1
  refine ⟨hN.s1T_mem hf ![X, k] hc, ?_⟩
  have h3 := h.map_s1T hN hM hf ![X, k] hc
  change j (finsK X k) = finsK (j X) (j k) at h3
  rwa [h2] at h3

/-- Running text of Section 1.4 (`txt:1.4-size`): `[η̄]^k ∈ E_s`, where `k = |s|`. -/
theorem text1_4_size (hη : IsOrd η) {s k : V} (hs : s ∈ finsK η k) :
    finsK (lenBase j η) k ∈ app (derExt N j η) s := by
  obtain ⟨h1, h2, -⟩ := lc_lenBase h hN hM hη
  obtain ⟨h3, h4, h5⟩ := mem_finsK.1 hs
  obtain ⟨h6, h7⟩ := lc_map_finsK h hN hM (hN.ord _ h1) h4
  refine (lc_app_derExt h hN (finsK_subset _ _ s hs)).2 ⟨finsK_subset _ _, h6, ?_⟩
  rw [h7]
  exact mem_finsK.2 ⟨fun x hx => h2 x (h3 x hx), h4, h5⟩

/-- Running text of Section 1.4 (`txt:1.4-coherence`, condition (2)): if `s ⊆ t` are finite subsets of
`η`, then `E_s` is the image of `E_t` under the map `π_ts : [η̄]^{|t|} → [η̄]^{|s|}`. The notes print
`[η]^{|s|}` for `[η̄]^{|s|}`. -/
theorem text1_4_coherence (hη : IsOrd η) {s t k Z : V} (ht : t ∈ finsK η k) (hst : s ⊆ t)
    (hZ : Z ⊆ fins (lenBase j η)) (hZN : N Z) : Z ∈ app (derExt N j η) s ↔
      sep (finsK (lenBase j η) k) (fun a => posMap t s a ∈ Z) ∈ app (derExt N j η) t := by
  obtain ⟨h1, h2, -⟩ := lc_lenBase h hN hM hη
  have htf := finsK_subset _ _ t ht
  have hsf := fins_of_subset htf hst
  have hOt : ∀ x, x ∈ t → IsOrd x := fun x hx => hη.mem ((mem_finsK.1 ht).1 x hx)
  have hself := posMap_self hOt hst
  obtain ⟨hpN, hpj⟩ := ld_emb_Vs_omega hN hM h (lc_pos_mem_Vs htf hst)
  obtain ⟨h3, h4, h5⟩ := mem_finsK.1 ht
  obtain ⟨h6, h7⟩ := lc_map_finsK h hN hM (hN.ord _ h1) h4
  rw [posMap_eq] at hself
  simp only [posMap_eq]
  set p := repl s (col t)
  have hf : S1T.{u} fun A (c : Fin 3 → A) => sep (c 0) fun a => sep a (fun x => col a x ∈ c 1) ∈ c 2 :=
    .sep (.var _) (.mem (.sep (.var _) (.mem (.lc_col (by prove_s1) (by prove_s1)) (by prove_s1)))
      (by prove_s1))
  have hc : ∀ i, N (![finsK (lenBase j η) k, p, Z] i) := fun i => by fin_cases i <;> assumption
  have h8 := h.map_s1T hN hM hf _ hc
  have h9 := hN.s1T_mem hf _ hc
  change j (sep (finsK (lenBase j η) k) fun a => sep a (fun x => col a x ∈ p) ∈ Z) =
    sep (j (finsK (lenBase j η) k)) fun a => sep a (fun x => col a x ∈ j p) ∈ j Z at h8
  change N (sep (finsK (lenBase j η) k) fun a => sep a (fun x => col a x ∈ p) ∈ Z) at h9
  rw [lc_app_derExt h hN hsf, lc_app_derExt h hN htf, h8, h7, hpj, mem_sep, hself]
  refine ⟨fun h11 => ⟨fun a ha => finsK_subset _ _ a ((mem_sep).1 ha).1, h9, ?_, h11.2.2⟩,
    fun h11 => ⟨hZ, hZN, h11.2.2.2⟩⟩
  exact mem_finsK.2 ⟨fun x hx => h2 x (h3 x hx), h4, h5⟩

/-! ### The extender and the function `F(X) = j(X) ∩ η^{<ω}` -/

theorem lc_lenBase_iff_imF {α : V} (hα : α ⊆ η) (hαO : IsOrd α) :
    η ⊆ j α ↔ FinSeq η ⊆ app (imF N j η) (FinSeq α) := by
  have h1 := FinSeq_mem hN (hN.ord _ hαO)
  have h2 : j (FinSeq α) = FinSeq (j α) := h.map_s1T hN hM (f := fun A (c : Fin 1 → A) => FinSeq (c 0))
    (by prove_s1) ![α] fun i => by fin_cases i; exact hN.ord _ hαO
  rw [app_imF h ((mem_dom_imF hN).2 ⟨FinSeq_mono hα, h1⟩), h2]
  constructor
  · exact fun h3 t ht => mem_inter.2 ⟨FinSeq_mono h3 t ht, ht⟩
  · intro h3 ξ hξ
    obtain ⟨t, ht, h4⟩ := exists_ran_eq (singleton_mem_fins hξ)
    have h5 := fins_subset (ran_mem_fins_of_mem_FinSeq (mem_inter.1 (h3 t ht)).1)
    exact h5 ξ (h4 ▸ mem_upair.2 (.inl rfl))

/-- For a finite sequence `t` in `η` with range `s`, the set `Z` belongs to `E_s` if and only if `t`
belongs to `F({t' | ran(t') ∈ Z})`, where `F(X) = j(X) ∩ η^{<ω}`. -/
theorem lc_mem_iff_imF (hη : IsOrd η) {t Z : V} (ht : t ∈ FinSeq η) (hZ : Z ⊆ fins (lenBase j η))
    (hZN : N Z) : Z ∈ app (derExt N j η) (ran t) ↔
      t ∈ app (imF N j η) (sep (FinSeq (lenBase j η)) fun t' => ran t' ∈ Z) := by
  obtain ⟨hl, hl1, hl2⟩ := lenBase_spec h hN hM hη
  have hc : ∀ i, N (![lenBase j η, Z] i) := fun i => by
    fin_cases i
    exacts [hN.ord _ hl, hZN]
  have hf : S1T.{u} fun A (c : Fin 2 → A) => sep (FinSeq (c 0)) fun t => ran t ∈ c 1 := by prove_s1
  have h2 := hN.s1T_mem hf _ hc
  have h3 := h.map_s1T hN hM hf _ hc
  change N (sep (FinSeq (lenBase j η)) fun t => ran t ∈ Z) at h2
  change j (sep (FinSeq (lenBase j η)) fun t => ran t ∈ Z) =
    sep (FinSeq (j (lenBase j η))) fun t => ran t ∈ j Z at h3
  rw [lc_app_derExt h hN (ran_mem_fins_of_mem_FinSeq ht), app_imF h ((mem_dom_imF hN).2
    ⟨fun t ht => FinSeq_mono hl2 t ((mem_sep).1 ht).1, h2⟩), h3, mem_inter, mem_sep]
  exact ⟨fun h4 => ⟨⟨FinSeq_mono hl1 t ht, h4.2.2⟩, ht⟩, fun h4 => ⟨hZ, hZN, h4.1.2⟩⟩

omit h hN hM in
/-- **Lemma 1.34** (`lem:1.34`). Let `j : N → M` be an elementary embedding between inner models, and let
`η` be an ordinal. The `N`-extender `E` of length `η` given by `j` is uniquely determined by the function
`F(X) = j(X) ∩ η^{<ω}` on `P(η^{<ω}) ∩ N`, which is `imF N j η`: every elementary embedding
`j' : N → M'` with the same function gives the same extender. The ordinal `η̄` is the least `α ≤ η` with
`η^{<ω} ⊆ F(α^{<ω})`, and `E_s = {Z | t ∈ F({t' | ran(t') ∈ Z})}` for each finite sequence `t` with range
`s`. The hypothesis `CRT(j) < η` of the notes is not needed. -/
theorem lemma1_34 {M' : V → Prop} {j' : V → V} (hN : IsInnerModel N) (hM : IsInnerModel M)
    (hM' : IsInnerModel M') (h : IsClassEmb j N M) (h' : IsClassEmb j' N M') (hη : IsOrd η)
    (hF : imF N j η = imF N j' η) : derExt N j η = derExt N j' η := by
  have hl : lenBase j η = lenBase j' η := lc_lst_congr fun α hα => by
    rcases hα.mem_or_subset hη with h1 | h1
    · have h2 := hη.1 α h1
      rw [lc_lenBase_iff_imF h hN hM h2 hα, lc_lenBase_iff_imF h' hN hM' h2 hα, hF]
    · exact iff_of_true (Subset.trans h1 (h.subset_map hN hM hα))
        (Subset.trans h1 (h'.subset_map hN hM' hα))
  refine IsFn.ext (x := fins η) (isFn_lam _ (lc_dt_derExt_body h hN _))
    (isFn_lam _ (lc_dt_derExt_body h' hN _)) fun s hs => SetModel.ext fun Z => ?_
  obtain ⟨t, ht, rfl⟩ := exists_ran_eq hs
  by_cases hZ : Z ⊆ fins (lenBase j η) ∧ N Z
  · rw [lc_mem_iff_imF h hN hM hη ht hZ.1 hZ.2, lc_mem_iff_imF h' hN hM' hη ht (hl ▸ hZ.1) hZ.2, hF, hl]
  · rw [lc_app_derExt h hN hs, lc_app_derExt h' hN hs, ← hl]
    exact iff_of_false (fun h1 => hZ ⟨h1.1, h1.2.1⟩) fun h1 => hZ ⟨h1.1, h1.2.1⟩

end Embeddings

/-- Running text of Section 1.4 (`txt:1.4-complete`, condition (1)): for `N = V` the ultrafilters `E_s`
are `κ`-complete, where `κ > ω` is the critical point of `j`, and so they are countably complete. -/
theorem text1_4_complete (h : IsEmbedding j M) (hκ : IsCritP j κ) (hη : IsOrd η) {s : V}
    (hs : s ∈ fins η) : omega ∈ κ ∧
      IsUF (app (derExt (fun _ => True) j η) s) (fins (lenBase j η)) ∧
      IsCompl (app (derExt (fun _ => True) j η) s) (fins (lenBase j η)) κ := by
  have hj := h.lc_isClassEmb
  have hM := h.lc_isInnerModel
  obtain ⟨-, hdj, hsub⟩ := lc_fins_base hj isInnerModel_true hM hη
  have hsj : s ∈ j (fins (lenBase j η)) := hdj ▸ hsub s hs
  have h1 : app (derExt (fun _ => True) j η) s = derUF j (fins (lenBase j η)) s :=
    SetModel.ext fun Z => by
      rw [lc_app_derExt hj isInnerModel_true hs, h.mem_derUF]
      exact and_congr_right fun _ => and_iff_right trivial
  rw [h1]
  exact ⟨(text1_4_crit hj isInnerModel_true hM hκ).2, h.isUF_derUF hsj,
    h.isCompl_derUF hsj hκ.1 hκ.2.1⟩

end Woodin2019
