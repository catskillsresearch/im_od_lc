module

public import Woodin2019.Section6.ExtenderModelsGeneric
public import Woodin2019.Section1.LargeCardinalsMeasurable
public import SetModel.Forcing.Prikry

/-!
# Ultrapowers of inner models by normal measures

* `IsMeasUlt N U κ j M`: `j : N → M` is the ultrapower embedding of the inner model `N` by the normal
  measure `U ∈ N` on `κ`, and `M` is the transitive collapse of `Ult₀(N, U)`.
* `isMeasUlt_ult`: for a normal ultrafilter `U` on `κ` this is the ultrapower of `V` by `U`.
* `incS A n`: the set of the increasing sequences of length `n` of elements of `A`.
* `IsInnerModel.exists_choice`: choice functions in an inner model for a relation that is `Δ₁` in a parameter.
* `IsMeasUlt.exists_homogeneous`: a set of finite sequences has a homogeneous set of measure one (Rowbottom).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

/-! ### Increasing sequences -/

section Inc

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set of the increasing sequences of length `n` of elements of `A`. -/
noncomputable def incS (A n : V) : V :=
  sep (FinSeq A) fun s => dom s = n ∧ ∀ i, i ∈ n → ∀ k, k ∈ i → app s k ∈ app s i

@[defn] protected theorem DT.incS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => incS (f c) (g c) := by unfold incS; prove_def

theorem S1T.incS {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) :
    S1T fun A c => incS (f A c) (g A c) := by
  have h1 := hg.comp_init
  unfold Woodin2019.incS; prove_s1

variable {A B k s t ξ X : V}

theorem mem_incS : s ∈ incS A k ↔ s ∈ FinSeq A ∧ dom s = k ∧
    ∀ i, i ∈ k → ∀ l, l ∈ i → app s l ∈ app s i := mem_sep

theorem incS_mono (h : A ⊆ B) (k : V) : incS A k ⊆ incS B k := fun _ hs =>
  mem_incS.2 ⟨FinSeq_mono h _ (mem_incS.1 hs).1, (mem_incS.1 hs).2⟩

/-- An increasing sequence of length `k + 1` is an increasing sequence `t` of length `k`, followed by an
element `ξ` that is greater than the elements of `t`. -/
theorem mem_incS_succ (hk : k ∈ (omega : V)) : s ∈ incS A (succ k) ↔
    ∃ t ξ, t ∈ incS A k ∧ ξ ∈ A ∧ t ∈ FinSeq ξ ∧ s = snoc t ξ := by
  have hkO := isOrd_of_mem_omega hk
  constructor
  · intro hs
    obtain ⟨h1, h2, h3⟩ := mem_incS.1 hs
    have h4 := (mem_FinSeq_dom h1).2
    have hks : k ∈ dom s := h2 ▸ mem_succ.2 (.inr rfl)
    have hksub : k ⊆ dom s := h2 ▸ fun z hz => mem_succ.2 (.inl hz)
    obtain ⟨h5, h6⟩ := rst_mem_FinSeq_of_subset h1 hk hksub
    have h7 : ∀ i, i ∈ k → app (rst s k) i = app s i := fun i hi => h4.app_rst hksub hi
    refine ⟨rst s k, app s k, mem_incS.2 ⟨h5, h6, fun i hi l hl => ?_⟩, h4.app_mem hks,
      mem_FinSeq.2 ⟨k, hk, (h4.rst hksub).isFn.isFunc fun i hi => ?_⟩, ?_⟩
    · rw [h7 i hi, h7 l (hkO.trans hl hi)]
      exact h3 i (mem_succ.2 (.inl hi)) l hl
    · rw [h7 i hi]
      exact h3 k (mem_succ.2 (.inr rfl)) i hi
    · rw [snoc_rst_of_mem h1 hks, ← h2, h4.rst_self]
  · rintro ⟨t, ξ, ht, hξ, htξ, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_incS.1 ht
    have h4 := (mem_FinSeq_dom h1).2
    rw [h2] at h4
    have h5 := (mem_FinSeq_dom htξ).2
    rw [h2] at h5
    refine mem_incS.2 ⟨snoc_mem_FinSeq h1 hξ, (isFunc_snoc h4 hξ).dom_eq, fun i hi l hl => ?_⟩
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc_of_mem h4 hξ hi, app_snoc_of_mem h4 hξ (hkO.trans hl hi)]
      exact h3 i hi l hl
    · rw [app_snoc_last h4 hξ, app_snoc_of_mem h4 hξ hl]
      exact h5.app_mem hl

theorem mem_incS_zero : s ∈ incS A ∅ ↔ s = ∅ := by
  rw [mem_incS]
  constructor
  · rintro ⟨h1, h2, -⟩
    have h3 := (mem_FinSeq_dom h1).2
    rw [h2] at h3
    exact eq_empty_iff.2 fun w hw => by
      obtain ⟨a, -, ha, -⟩ := mem_prod.1 (h3.1 w hw)
      exact notMem_empty _ ha
  · rintro rfl
    refine ⟨empty_mem_FinSeq A, ?_, fun i hi => (notMem_empty _ hi).elim⟩
    exact eq_empty_iff.2 fun w hw => by
      obtain ⟨b, hb⟩ := mem_dom.1 hw
      exact notMem_empty _ hb

end Inc

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.incS ?_ ?_)

/-! ### Ultrapowers of inner models -/

/-- `U ∈ N` is a normal measure on `κ` in the inner model `N`, the class `M` is the transitive collapse of
`Ult₀(N, U)`, and `j : N → M` is the ultrapower embedding: `j` is elementary with critical point `κ`, the
elements of `U` are the sets `X ∈ N` with `X ⊆ κ` and `κ ∈ j(X)`, and every element of `M` is `j(f)(κ)` for a
function `f ∈ N` on `κ`. -/
structure IsMeasUlt {V : Type u} [L.Structure V] [IsZF V] (N : V → Prop) (U κ : V) (j : V → V)
    (M : V → Prop) : Prop where
  emb : IsClassEmb j N M
  def_M : DP fun c : Fin 1 → V => M (c 0)
  trans : ∀ x y, M x → y ∈ x → M y
  crit : IsCritP j κ
  mem : N U
  subset : ∀ X, X ∈ U → X ⊆ κ
  mem_iff : ∀ X, N X → X ⊆ κ → (X ∈ U ↔ κ ∈ j X)
  exists_rep : ∀ y, M y → ∃ f, N f ∧ IsFn f κ ∧ y = app (j f) κ

variable {V : Type u} [L.Structure V] [IsZFC V] {N M M' : V → Prop} {j j' : V → V} {U κ A B : V}

/-- The ultrapower of `V` by a normal ultrafilter on `κ`. -/
theorem isMeasUlt_ult (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsNormalUF U κ) :
    IsMeasUlt (fun _ => True) U κ (jUlt U κ) (Ult U κ) := by
  have hc := lemma1_17 hκ hω hU
  have hUF := hU.1
  have hCU := hUF.isCompleteUltrafilter hc hω
  have hE := isEmbedding_jUlt hCU
  have hcr : IsCritP (jUlt U κ) κ := by
    have h1 : ∀ α, α ∈ κ → jUlt U κ α = α := fun α hα => lc_jUlt_fix hUF hc hω hκ.1.1 hα
    have h2 := lc_mem_jUlt hκ.1.1 hω hUF hU.2.1 hc
    exact ⟨hκ.1.1, h1, fun h => mem_irrefl κ (by rwa [h] at h2)⟩
  have hd := (text1_3_normal hκ hω hUF hU.2.1 hc).2.2 hU
  have hmem : ∀ X, X ⊆ κ → (X ∈ U ↔ κ ∈ jUlt U κ X) := fun X hX => by
    have h1 : X ∈ derW U κ ↔ κ ∈ jUlt U κ X := hE.mem_derUF.trans (and_iff_right hX)
    rwa [hd] at h1
  -- the identity represents `κ`
  have hid : cl U κ (lam κ fun s => s) = κ := by
    have h1 := lc_subset_id hκ.1.1 hω hUF hU.2.1 hc
    have h2 : IsOrd (cl U κ (lam κ fun s => s)) := by
      have h3 : cl U κ (lam κ fun s => s) ∈ jUlt U κ κ := (lc_mem_iff_id_mem hCU (Subset.refl κ)).1 (by
        have h4 := hUF.ultra κ (Subset.refl κ)
        exact h4.elim id fun h5 => (hUF.empty_notMem (by
          have h6 : κ \ κ = ∅ := eq_empty_iff.2 fun z hz => (mem_sdiff.1 hz).2 (mem_sdiff.1 hz).1
          rwa [h6] at h5)).elim)
      exact (hE.isOrd_iff.2 hκ.1.1).mem h3
    rcases h2.mem_or_subset hκ.1.1 with h3 | h3
    · exact (mem_irrefl _ (h1 _ h3)).elim
    · by_contra hne
      have h4 : κ ∈ cl U κ (lam κ fun s => s) := hκ.1.1.mem_of_subset h2 h3 (Ne.symm hne)
      obtain ⟨f, hf, h5⟩ := hE.trans _ _ lc_ult_id h4
      have h6 : ∀ y, y = κ → y ∈ cl U κ (lam κ fun s => s) := fun y hy => hy ▸ h4
      replace h6 := h6 _ h5.symm
      have h7 : AE U κ fun s => app f s ∈ s := by
        have h8 := (((text1_3_ultrapower hω hUF hc).2.2 f _ hf (isFn_lam κ (F := fun s => s))).2).1 h6
        exact hUF.mono _ _ h8 (fun s hs => by
          obtain ⟨h9, h10⟩ := (mem_sep (by prove_def)).1 hs
          rw [app_lam h9] at h10
          exact (mem_sep (by prove_def)).2 ⟨h9, h10⟩) fun s hs => ((mem_sep (by prove_def)).1 hs).1
      obtain ⟨g, hg, h8⟩ := lc_exists_isFunc hCU hf (X := κ) (hUF.mono _ _ h7 (fun s hs => by
        obtain ⟨h9, h10⟩ := (mem_sep (by prove_def)).1 hs
        exact (mem_sep (by prove_def)).2 ⟨h9, hκ.1.1.trans h10 h9⟩) fun s hs =>
          ((mem_sep (by prove_def)).1 hs).1)
      obtain ⟨α, hα, h9⟩ := hU.2.2 g hg (by
        have h10 := (((text1_3_ultrapower hω hUF hc).2.2 g _ hg.isFn (isFn_lam κ (F := fun s => s))).2).1
          (h8 ▸ h6)
        exact hUF.mono _ _ h10 (fun s hs => by
          obtain ⟨h9, h10⟩ := (mem_sep (by prove_def)).1 hs
          rw [app_lam h9] at h10
          exact (mem_sep (by prove_def)).2 ⟨h9, h10⟩) fun s hs => ((mem_sep (by prove_def)).1 hs).1)
      have h11 : κ = α := by
        rw [h5, h8, (cl_eq_jUlt_iff hCU hg.isFn).2 h9, hcr.2.1 α hα]
      exact mem_irrefl κ (h11 ▸ hα)
  refine ⟨hE.isClassEmb_true, hE.def_M, hE.trans, hcr, trivial, hUF.subset, fun X _ hX => hmem X hX,
    fun y ⟨f, hf, hy⟩ => ⟨f, trivial, hf, ?_⟩⟩
  rw [hy, ← lc_app_jUlt_id hCU hf, hid]

/-- Choice in an inner model: a relation that is `Δ₁` in a parameter of `N` has a choice function in `N`. -/
theorem _root_.Woodin2019.IsInnerModel.exists_choice (hN : IsInnerModel N) {I Y c : V} (hI : N I)
    (hY : N Y) (hc : N c) {R : ∀ A : ZModel.{u}, A → A → A → Prop}
    (hR : D1 fun A (d : Fin 3 → A) => R A (d 0) (d 1) (d 2))
    (h : ∀ i, i ∈ I → ∃ y, y ∈ Y ∧ R ⟨V⟩ i y c) :
    ∃ f, N f ∧ IsFunc f I Y ∧ ∀ i, i ∈ I → R ⟨V⟩ i (app f i) c := by
  obtain ⟨ζ, g, hζ, hg, ⟨⟨hg1, -⟩, hg3⟩, -⟩ := hN.exists_enum hY
  have hR' : ∀ {m : ℕ} {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin m → A) → A}, S1T f₁ → S1T f₂ → S1T f₃ →
      D1 fun A d => R A (f₁ A d) (f₂ A d) (f₃ A d) := fun {m f₁ f₂ f₃} h1 h2 h3 =>
    hR.comp (θ := ![f₁, f₂, f₃]) fun i => by fin_cases i <;> assumption
  have hD : ∀ {m : ℕ} {f₁ f₂ f₃ : (Fin m → V) → V}, DT f₁ → DT f₂ → DT f₃ →
      DP fun d => R ⟨V⟩ (f₁ d) (f₂ d) (f₃ d) := fun h1 h2 h3 => DP.comp₃ (hR.pos.up.dp ⟨V⟩) h1 h2 h3
  have hF : S1T fun A (d : Fin 4 → A) => lam (d 0) fun i => app (d 1) (sep (d 2) fun β =>
      ∀ γ, γ ∈ succ β → ¬ R A i (app (d 1) γ) (d 3)) :=
    .lam (by prove_s1) (.app (by prove_s1) (.sep (by prove_s1) (.ball (by prove_s1)
      (.not (hR' (by prove_s1) (by prove_s1) (by prove_s1))))))
  refine ⟨_, hN.s1T_mem₄ (F := fun A I g ζ c => lam I fun i => app g (sep ζ fun β =>
    ∀ γ, γ ∈ succ β → ¬ R A i (app g γ) c)) hF hI hg (hN.ord _ hζ) hc, ?_⟩
  have key : ∀ i, i ∈ I → ∃ β, β ∈ ζ ∧ R ⟨V⟩ i (app g β) c ∧
      sep ζ (fun β => ∀ γ, γ ∈ succ β → ¬ R ⟨V⟩ i (app g γ) c) = β := fun i hi => by
    obtain ⟨y, hy, h1⟩ := h i hi
    obtain ⟨β₀, hβ₀, rfl⟩ := hg3 y hy
    obtain ⟨β, hβ, ⟨h2, h3⟩, h4⟩ := (hζ.mem hβ₀).exists_least (P := fun β => β ∈ ζ ∧ R ⟨V⟩ i (app g β) c)
      ⟨hβ₀, h1⟩
    refine ⟨β, h2, h3, SetModel.ext fun γ => ?_⟩
    rw [mem_sep (by prove_def)]
    constructor
    · rintro ⟨h5, h6⟩
      exact ((hζ.mem h5).mem_or_subset hβ).resolve_right fun h7 =>
        h6 β ((hβ.mem_succ_iff (hζ.mem h5)).2 h7) h3
    · intro h5
      exact ⟨hζ.trans h5 h2, fun γ' h6 h7 => h4 γ' (by
        rcases mem_succ.1 h6 with h8 | rfl
        · exact hβ.trans h8 h5
        · exact h5) ⟨hζ.trans (by
          rcases mem_succ.1 h6 with h8 | rfl
          · exact hβ.trans h8 h5
          · exact h5) h2, h7⟩⟩
  have hd : DT fun d : Fin 1 → V => app g (sep ζ fun β => ∀ γ, γ ∈ succ β → ¬ R ⟨V⟩ (d 0) (app g γ) c) :=
    by prove_def
  refine ⟨(isFn_lam _ hd).isFunc fun i hi => ?_, fun i hi => ?_⟩ <;> obtain ⟨β, h1, h2, h3⟩ := key i hi
  · rw [app_lam hi hd, h3]; exact hg1.app_mem h1
  · simp only
    rw [app_lam hi hd, h3]; exact h2

/-- An embedding that fixes the elements of the ordinal `κ > ω` fixes the finite sequences of elements of
`κ`. -/
theorem IsClassEmb.map_FinSeq (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    (hκ : IsOrd κ) (hω : omega ∈ κ) (hfix : ∀ ξ, ξ ∈ κ → j ξ = ξ) {t : V} (ht : t ∈ FinSeq κ) : j t = t := by
  have hκN := hN.ord _ hκ
  refine h.map_fins hN hM (hN.prod hN.omega hκN) (fun w hw => ?_) ((mem_sep).1 ht).1
  obtain ⟨k, ξ, hk, hξ, rfl⟩ := mem_prod.1 hw
  have hk' := hκ.trans hk hω
  rw [h.map_s1T₄ hN hM (F := fun _ a b _ _ => opair a b) (by prove_s1)
    (hN.trans _ _ hκN hk') (hN.trans _ _ hκN hξ) hκN hκN, hfix k hk', hfix ξ hξ]

namespace IsMeasUlt

variable (h : IsMeasUlt N U κ j M) (hN : IsInnerModel N)

include h hN

theorem isInnerModel : IsInnerModel M := h.emb.isInnerModel hN h.def_M h.trans

theorem omega_mem : omega ∈ κ := (text1_4_crit h.emb hN (h.isInnerModel hN) h.crit).2

theorem mem_of_mem (hA : A ∈ U) : N A := hN.trans _ _ h.mem hA

theorem crit_mem : κ ∈ j κ := lc_crit_mem h.emb hN (h.isInnerModel hN) h.crit

/-- A set of `N` that contains almost all elements of `κ` belongs to `U`. The property `F(ξ)` is given by a
set `X = {ξ < κ | F(ξ)}` of `N`. -/
theorem mono (hA : A ∈ U) (hB : N B) (hAB : A ⊆ B) (hBκ : B ⊆ κ) : B ∈ U :=
  (h.mem_iff B hB hBκ).2 ((h.emb.subset_iff hN (h.isInnerModel hN) (h.mem_of_mem hN hA) hB).2 hAB _
    ((h.mem_iff A (h.mem_of_mem hN hA) (h.subset A hA)).1 hA))

theorem inter (hA : A ∈ U) (hB : B ∈ U) : A ∩ B ∈ U := by
  have hAN := h.mem_of_mem hN hA
  have hBN := h.mem_of_mem hN hB
  refine (h.mem_iff _ (hN.inter hAN hBN) fun z hz => h.subset A hA z (mem_inter.1 hz).1).2 ?_
  rw [h.emb.map_s1T₄ hN (h.isInnerModel hN) (F := fun _ a b _ _ => a ∩ b) (.inter (by prove_s1) (by prove_s1))
    hAN hBN hAN hAN]
  exact mem_inter.2 ⟨(h.mem_iff A hAN (h.subset A hA)).1 hA, (h.mem_iff B hBN (h.subset B hB)).1 hB⟩

theorem self_mem : κ ∈ U := (h.mem_iff κ (hN.ord _ h.crit.1) (Subset.refl κ)).2 (h.crit_mem hN)

theorem ultra (hA : N A) (hAκ : A ⊆ κ) : A ∈ U ∨ κ \ A ∈ U := by
  have hκN := hN.ord _ h.crit.1
  by_cases h1 : A ∈ U
  · exact .inl h1
  · refine .inr ((h.mem_iff _ (hN.sdiff hκN hA) fun z hz => (mem_sdiff.1 hz).1).2 ?_)
    rw [h.emb.map_s1T₄ hN (h.isInnerModel hN) (F := fun _ a b _ _ => a \ b)
      (.sdiff (by prove_s1) (by prove_s1)) hκN hA hκN hκN]
    exact mem_sdiff.2 ⟨h.crit_mem hN, fun h2 => h1 ((h.mem_iff A hA hAκ).2 h2)⟩

/-- A set of measure one is unbounded in `κ`. -/
theorem exists_gt (hA : A ∈ U) {α : V} (hα : α ∈ κ) : ∃ ξ, ξ ∈ A ∧ α ∈ ξ := by
  have hAN := h.mem_of_mem hN hA
  have h1 : ∃ ξ, ξ ∈ j A ∧ j α ∈ ξ := ⟨κ, (h.mem_iff A hAN (h.subset A hA)).1 hA, by
    rwa [h.crit.2.1 α hα]⟩
  exact (h.emb.d1_iff hN (h.isInnerModel hN) (P := fun A (c : Fin 2 → A) => ∃ ξ, ξ ∈ c 0 ∧ c 1 ∈ ξ)
    (by prove_s1) ![A, α] fun i => by
      fin_cases i <;> [exact hAN; exact hN.ord _ (h.crit.1.mem hα)]).1 h1

/-- The embedding fixes the finite sequences of elements of `κ`. -/
theorem map_FinSeq {t : V} (ht : t ∈ FinSeq κ) : j t = t :=
  h.emb.map_FinSeq hN (h.isInnerModel hN) h.crit.1 (h.omega_mem hN) h.crit.2.1 ht

/-- **Rowbottom's theorem.** Let `T ∈ N` be a set. There is a set `A ∈ U` such that, for every natural number
`n`, either all increasing sequences of length `n` of elements of `A` belong to `T`, or none does. -/
theorem exists_homogeneous {T : V} (hT : N T) : ∃ A, A ∈ U ∧ ∀ n, n ∈ (omega : V) →
    (∀ s, s ∈ incS A n → s ∈ T) ∨ ∀ s, s ∈ incS A n → s ∉ T := by
  have hM := h.isInnerModel hN
  have hκN := hN.ord _ h.crit.1
  have hUN := h.mem
  have hω := h.crit.1.1 _ (h.omega_mem hN)
  -- one length `n`
  have h1 : ∀ n, n ∈ (omega : V) → ∀ T, N T → ∃ A, A ∈ U ∧
      ((∀ s, s ∈ incS A n → s ∈ T) ∨ ∀ s, s ∈ incS A n → s ∉ T) := fun n hn => by
    refine omega_induction (P := fun n => ∀ T, N T → ∃ A, A ∈ U ∧
      ((∀ s, s ∈ incS A n → s ∈ T) ∨ ∀ s, s ∈ incS A n → s ∉ T)) ?_ (fun T _ => ?_) (fun k hk ih T hT => ?_) hn
    · have := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => hN.dp hf
      prove_def
    · refine ⟨κ, h.self_mem hN, ?_⟩
      by_cases h1 : ∅ ∈ T
      · exact .inl fun s hs => mem_incS_zero.1 hs ▸ h1
      · exact .inr fun s hs => mem_incS_zero.1 hs ▸ h1
    · set C : V → V := fun t => sep κ fun ξ => snoc t ξ ∈ T with hC
      set T' : V := sep (FinSeq κ) fun t => C t ∈ U with hT'
      have hT'N : N T' := hN.s1T_mem₄ (F := fun _ κ T U _ => sep (FinSeq κ) fun t =>
        sep κ (fun ξ => snoc t ξ ∈ T) ∈ U) (by prove_s1) hκN hT hUN hκN
      obtain ⟨A₀, hA₀, h2⟩ := ih T' hT'N
      have hT'm : ∀ t, t ∈ T' ↔ t ∈ FinSeq κ ∧ C t ∈ U := fun t => mem_sep (by prove_def)
      -- the elements of `κ` that decide the membership in `T` for the sequences below them
      set A₁ : V := sep κ fun ξ => ∀ t, t ∈ FinSeq ξ → (snoc t ξ ∈ T ↔ t ∈ T') with hA₁
      have hF : S1T fun A (d : Fin 4 → A) => sep (d 0) fun ξ => ∀ t, t ∈ FinSeq ξ →
        (snoc t ξ ∈ d 1 ↔ t ∈ d 2) := by prove_s1
      have hA₁N : N A₁ := hN.s1T_mem₄ (F := fun _ κ T T' _ => sep κ fun ξ => ∀ t, t ∈ FinSeq ξ →
        (snoc t ξ ∈ T ↔ t ∈ T')) hF hκN hT hT'N hκN
      have hA₁m : ∀ ξ, ξ ∈ A₁ ↔ ξ ∈ κ ∧ ∀ t, t ∈ FinSeq ξ → (snoc t ξ ∈ T ↔ t ∈ T') :=
        fun ξ => mem_sep (by prove_def)
      have hA₁U : A₁ ∈ U := by
        refine (h.mem_iff A₁ hA₁N fun ξ hξ => ((hA₁m ξ).1 hξ).1).2 ?_
        rw [hA₁, h.emb.map_s1T₄ hN hM (F := fun _ κ T T' _ => sep κ fun ξ => ∀ t, t ∈ FinSeq ξ →
          (snoc t ξ ∈ T ↔ t ∈ T')) hF hκN hT hT'N hκN]
        refine (mem_sep (by prove_def)).2 ⟨h.crit_mem hN, fun t ht => ?_⟩
        have htN : N t := hN.trans _ _ (hN.s1T_mem₄ (F := fun _ κ _ _ _ => FinSeq κ) (by prove_s1)
          hκN hκN hκN hκN) ht
        have hCN : N (C t) := hN.s1T_mem₄ (F := fun _ κ T t _ => sep κ fun ξ => snoc t ξ ∈ T) (by prove_s1)
          hκN hT htN hκN
        have h3 : κ ∈ j (C t) ↔ snoc t κ ∈ j T := by
          rw [hC, h.emb.map_s1T₄ hN hM (F := fun _ κ T t _ => sep κ fun ξ => snoc t ξ ∈ T) (by prove_s1)
            hκN hT htN hκN, h.map_FinSeq hN ht, mem_sep (by prove_def)]
          exact and_iff_right (h.crit_mem hN)
        have h4 : t ∈ j T' ↔ t ∈ T' := by
          conv_lhs => rw [← h.map_FinSeq hN ht]
          exact h.emb.mem_iff hN hM htN hT'N
        rw [← h3, h4, hT'm, and_iff_right ht]
        exact (h.mem_iff _ hCN fun z hz => ((mem_sep (by prove_def)).1 hz).1).symm
      refine ⟨A₀ ∩ A₁, h.inter hN hA₀ hA₁U, ?_⟩
      have h3 : ∀ s, s ∈ incS (A₀ ∩ A₁) (succ k) → ∃ t, t ∈ incS A₀ k ∧ (s ∈ T ↔ t ∈ T') := fun s hs => by
        obtain ⟨t, ξ, ht, hξ, htξ, rfl⟩ := (mem_incS_succ hk).1 hs
        exact ⟨t, incS_mono (fun z hz => (mem_inter.1 hz).1) k t ht,
          ((hA₁m ξ).1 (mem_inter.1 hξ).2).2 t htξ⟩
      rcases h2 with h2 | h2
      · exact .inl fun s hs => let ⟨t, ht, h4⟩ := h3 s hs; h4.2 (h2 t ht)
      · exact .inr fun s hs => let ⟨t, ht, h4⟩ := h3 s hs; fun h5 => h2 t ht (h4.1 h5)
  -- all lengths at once
  obtain ⟨f, hfN, hf, h2⟩ := hN.exists_choice hN.omega hUN hT (R := fun _ n A T =>
    (∀ s, s ∈ incS A n → s ∈ T) ∨ ∀ s, s ∈ incS A n → s ∉ T) (by prove_s1) fun n hn => h1 n hn T hT
  have hF : S1T fun A (d : Fin 4 → A) => sep (d 0) fun ξ => ∀ n, n ∈ d 1 → ξ ∈ app (d 2) n := by prove_s1
  have hAm : ∀ ξ, ξ ∈ sep κ (fun ξ => ∀ n, n ∈ (omega : V) → ξ ∈ app f n) ↔
      ξ ∈ κ ∧ ∀ n, n ∈ (omega : V) → ξ ∈ app f n := fun ξ => mem_sep (by prove_def)
  refine ⟨sep κ fun ξ => ∀ n, n ∈ (omega : V) → ξ ∈ app f n, ?_, fun n hn => ?_⟩
  · refine (h.mem_iff _ (hN.s1T_mem₄ (F := fun _ κ o f _ => sep κ fun ξ => ∀ n, n ∈ o → ξ ∈ app f n) hF
      hκN hN.omega hfN hκN) fun ξ hξ => ((hAm ξ).1 hξ).1).2 ?_
    rw [h.emb.map_s1T₄ hN hM (F := fun _ κ o f _ => sep κ fun ξ => ∀ n, n ∈ o → ξ ∈ app f n) hF
      hκN hN.omega hfN hκN, h.crit.2.1 _ (h.omega_mem hN)]
    refine (mem_sep (by prove_def)).2 ⟨h.crit_mem hN, fun n hn => ?_⟩
    have h3 : app (j f) n = j (app f n) := by
      rw [h.emb.map_app hN hM hfN (hN.trans _ _ hN.omega hn), h.crit.2.1 n (hω n hn)]
    rw [h3]
    exact (h.mem_iff _ (h.mem_of_mem hN (hf.app_mem hn)) (h.subset _ (hf.app_mem hn))).1 (hf.app_mem hn)
  · have h3 := incS_mono (fun ξ hξ => ((hAm ξ).1 hξ).2 n hn) n
    exact (h2 n hn).imp (fun h4 s hs => h4 s (h3 s hs)) fun h4 s hs => h4 s (h3 s hs)

end IsMeasUlt

end Woodin2019
