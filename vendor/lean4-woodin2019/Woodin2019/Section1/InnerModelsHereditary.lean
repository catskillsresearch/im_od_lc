module

public import Woodin2019.Basic.Hereditary
public import Woodin2019.Basic.InnerModels
public import Woodin2019.Section1.InnerModelsTheories
public import SetModel.SetTheory.Delta0Embeddings
public import SetModel.SetTheory.ConstructibleModel

/-!
# The sets of hereditary size at most `γ` in a transitive class

Let `M` be a transitive class that contains the ordinals.

* `models_Hc`: for an uncountable regular cardinal `μ`, the set `H(μ)` satisfies ZFC\Powerset and the
  Wellordering Principle.
* `ld_models_inter`: if `M` is an inner model of ZFC, then `M ∩ H(γ⁺)` is the set `H(γ⁺)` in the sense
  of `M`, so that it satisfies ZFC\Powerset.
* `ld_isInnerModel`: if `M ∩ H(γ⁺)` satisfies ZFC\Powerset for all infinite cardinals `γ`, and
  `M ∩ V_α ∈ M` for all ordinals `α`, then `M` is an inner model of ZFC.
* `ld_rank_mem`: if `M ∩ H(γ⁺)` satisfies ZFC\Powerset for all infinite cardinals `γ`, and
  `M` contains the set `P(x) ∩ M` for each of its elements `x`, then `M ∩ V_α ∈ M` for all ordinals `α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- A bijection that preserves membership in both directions is an isomorphism of structures. -/
def ldEquiv {W : Type*} {U : Type*} [L.Structure W] [L.Structure U] (e : W ≃ U)
    (h : ∀ x y, e x ∈ e y ↔ x ∈ y) : W ≃[L] U where
  toEquiv := e
  map_fun' f := f.elim
  map_rel' := by
    rintro _ ⟨⟩ (x : Fin 2 → W)
    have h1 : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
    have h2 : e.toFun ∘ x = ![e (x 0), e (x 1)] := funext fun i => by fin_cases i <;> rfl
    exact (iff_of_eq (congrArg (Structure.RelMap (L := L) (M := U) Rel.mem) h2)).trans
      ((h _ _).trans (iff_of_eq (congrArg (Structure.RelMap (L := L) (M := W) Rel.mem) h1.symm)))

/-- Membership between two sets is the same in all classes that contain them. -/
theorem ld_mem_congr {K M : V → Prop} {x y : V} {hx : K x} {hy : K y} {hx' : M x} {hy' : M y} :
    (⟨x, hx⟩ : classSub K) ∈ (⟨y, hy⟩ : classSub K) ↔
      (⟨x, hx'⟩ : classSub M) ∈ (⟨y, hy'⟩ : classSub M) := by
  have key : ∀ {N : V → Prop} (a b : classSub N), (a : V) ∈ (b : V) ↔ a ∈ b :=
    fun _ _ => coe_mem_coe
  exact (key ⟨x, hx⟩ ⟨y, hy⟩).symm.trans (key ⟨x, hx'⟩ ⟨y, hy'⟩)

/-- Truth in a set `A` is the same in a class that contains `A` and its elements. -/
theorem rIn_classSub {N : V → Prop} (ht : ∀ x y, N x → y ∈ x → N y) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (A : classSub N) (c : Fin n → classSub N) :
    RIn A φ c ↔ RIn (A : V) φ fun i => (c i : V) := by
  have htv : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → classSub N),
      ((tv t c : classSub N) : V) = tv t fun i => (c i : V) := fun t c => by
    rcases t with (x | i) | ⟨f, -⟩
    · exact x.elim
    · rfl
    · exact f.elim
  induction φ with
  | falsum => rfl
  | equal s t => simp only [RIn, Subtype.ext_iff, htv]
  | rel r ts =>
    cases r
    simp only [RIn, ARel, ← coe_mem_coe, htv]
  | imp φ ψ h1 h2 => simp only [RIn, h1, h2]
  | all φ ih =>
    simp only [RIn]
    have hsn : ∀ x : classSub N, (fun i => ((Fin.snoc c x : Fin _ → classSub N) i : V)) =
        Fin.snoc (fun i => (c i : V)) (x : V) := fun x => funext fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro h x hx
      have h1 := (ih _).1 (h ⟨x, ht _ _ A.property hx⟩ (coe_mem_coe.1 hx))
      rwa [hsn] at h1
    · intro h x hx
      refine (ih _).2 ?_
      rw [hsn]; exact h x (coe_mem_coe.2 hx)

section ZFC

variable [IsZFC V]

/-- For an uncountable regular cardinal `μ`, the structure `(H(μ), ∈)` satisfies ZFC\Powerset and the
Wellordering Principle. -/
theorem models_Hc {μ : V} (hμ : IsReg μ) (hω : omega ∈ μ) :
    setSub (Hc μ) ⊨ ZFCmP ∧ setSub (Hc μ) ⊨ axWO := by
  have ht := isTrans_Hc hμ.isCard
  have hs := hμ.smallCard hω
  refine models_of_closed (N := fun x => x ∈ Hc μ) (by prove_def) (fun x y hx hy => ht x hx y hy)
    (ord_mem_Hc hμ.isCard (hμ.isCard.1.1 _ hω) hω) (fun x y hx hy => ?_) (fun x hx => ?_)
    fun x y hx hy h => mem_Hc_of_subset hμ hω hy (.mono h (sizeLt_of_mem_Hc hμ.isCard hx))
  · refine mem_Hc_of_subset hμ hω (fun z hz => ?_) ?_
    · rcases mem_upair.1 hz with rfl | rfl <;> assumption
    · have : upair x y = upair x x ∪ upair y y := ext fun z => by simp
      exact this ▸ hs.union (hs.singleton x) (hs.singleton y)
  · refine mem_Hc_of_subset hμ hω (fun z hz => ?_) (hs.sUnion (sizeLt_of_mem_Hc hμ.isCard hx)
      fun y hy => sizeLt_of_mem_Hc hμ.isCard (ht x hx y hy))
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact ht y (ht x hx y hy) z hz

/-- The successor cardinal of an infinite cardinal is regular. -/
theorem isReg_cardSucc {γ : V} (hω : omega ⊆ γ) : IsReg (cardSucc γ) ∧ omega ∈ cardSucc γ :=
  let h := (cardSucc_spec (leC_of_subset hω)).1
  ⟨h.1, h.2.1⟩

/-- For a cardinal `μ`, the set `x` belongs to `H(μ)` exactly if its transitive closure
has size less than `μ`. -/
theorem mem_Hc_iff_tc {μ x : V} (hμ : IsCard μ) :
    x ∈ Hc μ ↔ SizeLt (tc (upair x x)) μ := by
  rw [mem_Hc hμ]
  constructor
  · rintro ⟨T, hT, h1, h2⟩
    exact .mono (leC_of_subset (tc_subset hT fun z hz => by
      rcases mem_upair.1 hz with rfl | rfl <;> exact h2)) h1
  · exact fun h => ⟨_, isTrans_tc _, h, subset_tc _ _ (mem_upair.2 (.inl rfl))⟩

/-- Every set belongs to `H(γ⁺)` for some infinite cardinal `γ`. -/
theorem exists_mem_Hc (x : V) : ∃ γ : V, IsCard γ ∧ omega ⊆ γ ∧ x ∈ Hc (cardSucc γ) := by
  obtain ⟨γ, hγ, h1, -⟩ := exists_card (tc (upair x x) ∪ omega)
  have hω : omega ⊆ γ := (hγ.1.mem_or_subset isOrd_omega).resolve_left fun h2 =>
    isCard_omega.2 γ h2 ((leC_of_subset fun z hz => mem_union.2 (.inr hz)).trans h1)
  have h2 := isReg_cardSucc hω
  exact ⟨γ, hγ, hω, (mem_Hc_iff_tc h2.1.isCard).2
    ⟨γ, mem_cardSucc_self hγ.1 hω, (leC_of_subset fun z hz => mem_union.2 (.inl hz)).trans h1⟩⟩

variable {M : V → Prop}

/-- For an inner model `M`, the class `M ∩ H(γ⁺)` satisfies ZFC\Powerset and the Wellordering
Principle: it is the set `H(δ)` in the sense of `M`, for the regular cardinal `δ = γ⁺` of `M`. -/
theorem ld_models_inter (hM : IsInnerModel M) {γ : V} (hω : omega ⊆ γ) :
    classSub (fun x => M x ∧ x ∈ Hc (cardSucc γ)) ⊨ ZFCmP ∧
      classSub (fun x => M x ∧ x ∈ Hc (cardSucc γ)) ⊨ axWO := by
  have := hM.zfc
  obtain ⟨h1, h2⟩ := isReg_cardSucc hω
  generalize cardSucc γ = μ at h1 h2
  obtain ⟨δ, he⟩ : ∃ δ : classSub M, hM.emb δ = μ := ⟨⟨μ, hM.ord _ h1.isCard.1⟩, rfl⟩
  have hδ : IsReg δ := by
    refine ⟨hM.emb.isLim_iff.1 (he.symm ▸ h1.1), fun α hα f hf => ?_⟩
    obtain ⟨β, hβ, h3⟩ := h1.2 (hM.emb α) (he ▸ hM.emb.mem_iff.2 hα) (hM.emb f)
      (he ▸ hM.emb.isFunc_iff.2 hf)
    have hβ' : β ∈ hM.emb δ := by rw [he]; exact hβ
    obtain ⟨b, hb, rfl⟩ := hM.emb.mem_map.1 hβ'
    refine ⟨b, hb, fun ξ hξ => hM.emb.mem_iff.1 ?_⟩
    rw [hM.emb.map_app]; exact h3 _ (hM.emb.mem_iff.2 hξ)
  have hδω : omega ∈ δ := hM.emb.mem_iff.1 (by rw [hM.emb.map_omega, he]; exact h2)
  have htc : ∀ x : classSub M, tc (upair (x : V) x) = ((tc (upair x x) : classSub M) : V) :=
    fun x => ((hM.emb.map_tc _).trans (congrArg _ (hM.emb.map_upair x x))).symm
  have key : ∀ x : classSub M, (x : V) ∈ Hc μ ↔ x ∈ Hc δ := fun x => by
    rw [mem_Hc_iff_tc h1.isCard, mem_Hc_iff_tc hδ.isCard, htc,
      ← hM.sizeLtIn_iff_sizeLt (tc (upair x x) : classSub M).property h1.isCard, ← he]
    exact sizeLtIn_iff hM.trans _ δ
  let g : setSub (Hc δ) ≃ classSub (fun x => M x ∧ x ∈ Hc μ) :=
    { toFun := fun x => ⟨(x : classSub M), x.1.2, (key x).2 x.2⟩
      invFun := fun x => ⟨⟨x, x.2.1⟩, (key ⟨x, x.2.1⟩).1 x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨h3, h4⟩ := models_Hc hδ hδω
  have hg : ∀ x y, g x ∈ g y ↔ x ∈ y := fun x y => by
    have a : (g x : V) ∈ (g y : V) ↔ g x ∈ g y := coe_mem_coe
    have b : ((x : classSub M) : V) ∈ ((y : classSub M) : V) ↔ (x : classSub M) ∈ (y : classSub M) :=
      coe_mem_coe
    have c : (x : classSub M) ∈ (y : classSub M) ↔ x ∈ y := coe_mem_coe
    exact a.symm.trans (b.trans c)
  let g' := ldEquiv g hg
  exact ⟨StrongHomClass.theory_model g', (StrongHomClass.realize_sentence g' _).1 h4⟩

/-- In a transitive class `M` such that `M ∩ H(γ⁺)` satisfies ZFC\Powerset for all infinite cardinals
`γ`, the laws of ZF\Powerset hold in a class `K = M ∩ H(γ⁺)` that contains a given set of `M`. -/
theorem ld_exists_inter
    (h : ∀ γ : V, IsCard γ → omega ⊆ γ → classSub (fun x => M x ∧ x ∈ Hc (cardSucc γ)) ⊨ ZFCmP)
    (ht : ∀ x y, M x → y ∈ x → M y) (z : V) :
    ∃ K : V → Prop, (∀ x, K x → M x) ∧ (∀ x y, K x → y ∈ x → K y) ∧ (M z → K z) ∧
      (∀ x, M x → x ∈ tc z → K x) ∧ IsZFm (classSub K) ∧ LdChoice (classSub K) := by
  obtain ⟨γ, h1, h2, h3⟩ := exists_mem_Hc z
  obtain ⟨h4, h5⟩ := isReg_cardSucc h2
  have h6 := isTrans_Hc h4.isCard
  obtain ⟨h7, h8⟩ := models_ZFCmP_iff.1 (h γ h1 h2)
  refine ⟨_, fun x hx => hx.1, fun x y hx hy => ⟨ht x y hx.1 hy, h6 x hx.2 y hy⟩, fun hz => ⟨hz, h3⟩,
    fun x hx h9 => ⟨hx, tc_subset h6 (h6 z h3) x h9⟩, h7, h8⟩

/-- If `M ∩ H(γ⁺)` satisfies ZFC\Powerset for all infinite cardinals `γ`, and `M ∩ V_α ∈ M` for all
ordinals `α`, then the definable transitive class `M` that contains the ordinals is an inner model of
ZFC. Separation for a formula `φ` holds in `M`, because `M ∩ V_Θ` reflects `φ` for some `Θ` and is an
element of some `M ∩ H(γ⁺)`. -/
theorem ld_isInnerModel (hd : DP fun c : Fin 1 → V => M (c 0))
    (ht : ∀ x y, M x → y ∈ x → M y) (ho : ∀ α, IsOrd α → M α)
    (h : ∀ γ : V, IsCard γ → omega ⊆ γ → classSub (fun x => M x ∧ x ∈ Hc (cardSucc γ)) ⊨ ZFCmP)
    (hr : ∀ α, IsOrd α → M (sep (Vs α) M)) : IsInnerModel M := by
  have hZF : IsZF (classSub M) := by
    refine isZF_classSub hd ht (ho _ isOrd_omega) (fun P hP a => ?_) fun a =>
      ⟨_, hr _ (isOrd_rk a), fun x hx hxM => (mem_sep hd).2 ⟨(mem_Vs (isOrd_rk a)).2 (rk_mem hx), hxM⟩⟩
    obtain ⟨k, φ, d, hφ⟩ := hP.exists_formula
    obtain ⟨G, hG, hGo, h1⟩ := exists_reflecting_op_class hd φ
    obtain ⟨α₀, hα₀, h2⟩ := exists_Vs_bound (Fin.snoc (fun i => (d i : V)) (a : V) : Fin (k + 1) → V)
    obtain ⟨Θ, hΘ, h3, h4, -⟩ := exists_closed_stage isReg_omega hα₀ hG hGo
    have h5 : ∀ i, (d i : V) ∈ Vs Θ := fun i => Vs_mono hα₀ hΘ.1 (hΘ.1.1 _ h3) _
      (by simpa using h2 i.castSucc)
    have h6 : (a : V) ∈ Vs Θ := Vs_mono hα₀ hΘ.1 (hΘ.1.1 _ h3) _ (by simpa using h2 (Fin.last k))
    have h7 : ∀ {x}, x ∈ sep (Vs Θ) M ↔ x ∈ Vs Θ ∧ M x := mem_sep hd
    obtain ⟨K, hK1, hK2, hK3, hK4, hK5, -⟩ := ld_exists_inter h ht (sep (Vs Θ) M)
    have hX := hK3 (hr _ hΘ.1)
    let X : classSub K := ⟨_, hX⟩
    let d' : Fin k → classSub K := fun i => ⟨d i, hK2 _ _ hX (h7.2 ⟨h5 i, (d i).property⟩)⟩
    have ha : K a := hK2 _ _ hX (h7.2 ⟨h6, a.property⟩)
    have hdef : DP fun c : Fin 1 → classSub K => RIn X φ (Fin.append d' fun _ : Fin 1 => c 0) := by
      refine (DP.rIn φ (f := fun _ => X)
        (v := Fin.append (fun i (_ : Fin 1 → classSub K) => d' i) fun (_ : Fin 1) c => c 0)
        (DT.const X) (Fin.addCases (fun i => ?_) fun i => ?_)).congr fun c =>
          iff_of_eq (congrArg _ (funext (Fin.addCases (fun i => ?_) fun i => ?_)))
      · simpa using DT.const _
      · simpa using DT.var _
      · simp
      · simp
    obtain ⟨b, hb⟩ := hK5.sep (fun x => RIn X φ (Fin.append d' fun _ : Fin 1 => x)) hdef ⟨a, ha⟩
    refine ⟨⟨b, hK1 _ b.property⟩, fun x => ?_⟩
    have key : ∀ hx : K x, x ∈ a → (RIn X φ (Fin.append d' fun _ => ⟨x, hx⟩) ↔ P x) := fun hx hxa => by
      rw [rIn_classSub hK2, hφ fun _ => x, ← rC_iff]
      have h8 : (fun i => ((Fin.append d' (fun _ : Fin 1 => (⟨x, hx⟩ : classSub K)) i : classSub K) : V))
          = fun i => ((Fin.append d (fun _ : Fin 1 => x) i : classSub M) : V) :=
        funext (Fin.addCases (fun i => by simp [d']) fun i => by simp)
      rw [h8]
      refine h1 Θ hΘ h4 _ (Fin.addCases (fun i => ?_) fun i => ?_)
      · simpa using h7.2 ⟨h5 i, (d i).property⟩
      · simpa using h7.2 ⟨isTrans_Vs hΘ.1 _ h6 _ (coe_mem_coe.2 hxa), x.property⟩
    constructor
    · intro hx
      have hxK : K x := hK2 _ _ b.property (coe_mem_coe.2 hx)
      obtain ⟨h8, h9⟩ := (hb ⟨x, hxK⟩).1 (ld_mem_congr.1 hx)
      have h8 : x ∈ a := ld_mem_congr.1 h8
      exact ⟨h8, (key hxK h8).1 h9⟩
    · rintro ⟨h8, h9⟩
      have hxK : K x := hK2 _ _ ha (coe_mem_coe.2 h8)
      exact ld_mem_congr.1 ((hb ⟨x, hxK⟩).2 ⟨ld_mem_congr.1 h8, (key hxK h8).2 h9⟩)
  refine ⟨hd, ht, ho, { choice := fun a hne hdis => ?_ }⟩
  obtain ⟨K, hK1, hK2, hK3, hK4, -, hK5⟩ := ld_exists_inter h ht (a : V)
  have ha := hK3 a.property
  have h1 : ∀ x : classSub K, x ∈ (⟨a, ha⟩ : classSub K) → ∃ y, y ∈ x := fun x hx => by
    obtain ⟨y, hy⟩ := hne ⟨x, hK1 _ x.property⟩ (ld_mem_congr.1 hx)
    exact ⟨⟨y, hK2 _ _ x.property (coe_mem_coe.2 hy)⟩, ld_mem_congr.1 hy⟩
  have h2 : ∀ x y : classSub K, x ∈ (⟨a, ha⟩ : classSub K) → y ∈ (⟨a, ha⟩ : classSub K) →
      (∃ z, z ∈ x ∧ z ∈ y) → x = y := fun x y hx hy ⟨z, hz, hz'⟩ => by
    have h1 := hdis ⟨x, hK1 _ x.property⟩ ⟨y, hK1 _ y.property⟩ (ld_mem_congr.1 hx)
      (ld_mem_congr.1 hy) ⟨⟨z, hK1 _ z.property⟩, ld_mem_congr.1 hz, ld_mem_congr.1 hz'⟩
    exact Subtype.ext (congrArg Subtype.val h1 :)
  obtain ⟨c, hc⟩ := hK5 ⟨a, ha⟩ h1 h2
  refine ⟨⟨c, hK1 _ c.property⟩, fun x hx => ?_⟩
  have hxK := hK2 _ _ ha (coe_mem_coe.2 hx)
  obtain ⟨y, hy⟩ := hc ⟨x, hxK⟩ (ld_mem_congr.1 hx)
  refine ⟨⟨y, hK1 _ y.property⟩, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have h1 := (hy ⟨z, hK2 _ _ hxK (coe_mem_coe.2 hz.2)⟩).1
      ⟨ld_mem_congr.1 hz.1, ld_mem_congr.1 hz.2⟩
    exact Subtype.ext (congrArg Subtype.val h1 :)
  · obtain ⟨h1, h2⟩ := (hy y).2 rfl
    rw [hz]
    exact ⟨ld_mem_congr.1 h1, ld_mem_congr.1 h2⟩

/-- Separation in `M` for bounded formulas. -/
private theorem sep_mem_d0
    (h : ∀ γ : V, IsCard γ → omega ⊆ γ → classSub (fun x => M x ∧ x ∈ Hc (cardSucc γ)) ⊨ ZFCmP)
    (ht : ∀ x y, M x → y ∈ x → M y) {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop}
    (hP : D0 P) {a : V} (ha : M a) (c : Fin k → V) (hc : ∀ i, M (c i)) :
    ∃ b, M b ∧ ∀ x, x ∈ b ↔ x ∈ a ∧ P ⟨V⟩ (Fin.snoc c x) := by
  obtain ⟨φ, hφ, h1⟩ := hP
  obtain ⟨α, hα, h2⟩ := exists_Vs_bound (Fin.snoc c a : Fin (k + 1) → V)
  obtain ⟨K, hK1, hK2, -, hK4, hK5, -⟩ := ld_exists_inter h ht (Vs α)
  have h3 : ∀ i, K (c i) := fun i => hK4 _ (hc i) (subset_tc _ _ (by simpa using h2 i.castSucc))
  have h4 : K a := hK4 _ ha (subset_tc _ _ (by simpa using h2 (Fin.last k)))
  let d : Fin k → classSub K := fun i => ⟨c i, h3 i⟩
  have hdef : DP fun e : Fin 1 → classSub K => φ.Realize Empty.elim (Fin.snoc d (e 0)) := by
    refine ((DP.of_formula φ).subst (t := Fin.snoc (fun i _ => d i) fun e : Fin 1 → classSub K => e 0)
      (Fin.lastCases ?_ fun i => ?_)).congr fun e => iff_of_eq (congrArg _ (funext
        (Fin.lastCases ?_ fun i => ?_)))
    · simpa using DT.var _
    · simpa using DT.const _
    · simp
    · simp
  obtain ⟨b, hb⟩ := hK5.sep (fun x => φ.Realize Empty.elim (Fin.snoc d x)) hdef ⟨a, h4⟩
  have key : ∀ x : classSub K, φ.Realize Empty.elim (Fin.snoc d x) ↔ P ⟨V⟩ (Fin.snoc c x) :=
    fun x => by
    rw [h1, ← (classEmb hK2).realize_delta0 hφ]
    refine iff_of_eq (congrArg _ (funext (Fin.lastCases ?_ fun i => ?_)))
    · simp
    · simp [d]
  refine ⟨b, hK1 _ b.property, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hxK := hK2 _ _ b.property hx
    obtain ⟨h5, h6⟩ := (hb ⟨x, hxK⟩).1 (coe_mem_coe.1 hx)
    exact ⟨coe_mem_coe.2 h5, (key _).1 h6⟩
  · have hxK := hK2 _ _ h4 hx.1
    exact coe_mem_coe.2 ((hb ⟨x, hxK⟩).2 ⟨coe_mem_coe.1 hx.1, (key ⟨x, hxK⟩).2 hx.2⟩)

/-- The bounded part of the definition of the sequence of the sets `M ∩ V_ξ`: the set `p` is the pair
`(η, v)`, the set `s` is a function on `η`, and the element `x` belongs to `s(ξ)` for `ξ < η`, and to
`v`, exactly if it is a subset of an earlier term. -/
private theorem d0_rankSeq : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) =>
    c 1 = opair (c 0) (c 3) ∧ IsFn (c 2) (c 0) ∧
      (∀ ξ, ξ ∈ c 0 → (c 4 ∈ app (c 2) ξ ↔ ∃ ζ, ζ ∈ ξ ∧ ∀ y, y ∈ c 4 → y ∈ app (c 2) ζ)) ∧
      (c 4 ∈ c 3 ↔ ∃ ζ, ζ ∈ c 0 ∧ ∀ y, y ∈ c 4 → y ∈ app (c 2) ζ) := by
  prove_d0

/-- If `M ∩ H(γ⁺)` satisfies ZFC\Powerset for all infinite cardinals `γ`, and the definable transitive
class `M` contains the ordinals and the set `P(x) ∩ M` for each of its elements `x`, then
`M ∩ V_α ∈ M` for all ordinals `α`. The sequence `⟨M ∩ V_ξ : ξ < β⟩` belongs to `M` by induction on
`β`, with replacement in some `M ∩ H(γ⁺)`. -/
theorem ld_rank_mem (hd : DP fun c : Fin 1 → V => M (c 0))
    (ht : ∀ x y, M x → y ∈ x → M y) (ho : ∀ α, IsOrd α → M α)
    (h : ∀ γ : V, IsCard γ → omega ⊆ γ → classSub (fun x => M x ∧ x ∈ Hc (cardSucc γ)) ⊨ ZFCmP)
    (hp : ∀ x, M x → M (sep (power x) M)) {α : V} (hα : IsOrd α) : M (sep (Vs α) M) := by
  have hd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => M (f c) := fun hf => DP.comp₁ hd hf
  let U : V → V := fun β => sep (Vs β) M
  have hU : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => U (f c) := fun hf => by
    change DT fun c => sep (Vs _) M
    exact DT.sep hf.Vs (hd' (DT.var _))
  have hUm : ∀ {β x : V}, x ∈ U β ↔ M x ∧ ∃ ζ, ζ ∈ β ∧ ∀ y, y ∈ x → y ∈ U ζ := fun {β x} => by
    rw [mem_sep hd, mem_Vs', and_comm]
    refine and_congr_right fun hx => exists_congr fun ζ => and_congr_right fun _ => ?_
    exact forall_congr' fun y => imp_congr_right fun hy =>
      ⟨fun h => (mem_sep hd).2 ⟨h, ht _ _ hx hy⟩, fun h => ((mem_sep hd).1 h).1⟩
  have hun : ∀ x, M x → ∃ y, M y ∧ ∀ z, z ∈ y ↔ ∃ w, w ∈ x ∧ z ∈ w := fun x hx => by
    obtain ⟨K, hK1, hK2, hK3, -, hK5, -⟩ := ld_exists_inter h ht x
    obtain ⟨y, hy⟩ := hK5.union ⟨x, hK3 hx⟩
    refine ⟨y, hK1 _ y.property, fun z => ⟨fun hz => ?_, fun ⟨w, hw, hz⟩ => ?_⟩⟩
    · obtain ⟨w, hw, hz'⟩ := (hy ⟨z, hK2 _ _ y.property hz⟩).1 (coe_mem_coe.1 hz)
      exact ⟨w, coe_mem_coe.2 hw, coe_mem_coe.2 hz'⟩
    · have h1 := hK2 _ _ (hK3 hx) hw
      exact coe_mem_coe.2 ((hy ⟨z, hK2 _ _ h1 hz⟩).2 ⟨⟨w, h1⟩, coe_mem_coe.1 hw, coe_mem_coe.1 hz⟩)
  have key : ∀ β, IsOrd β → M (lam β U) := by
    refine mem_induction (P := fun β => IsOrd β → M (lam β U)) (by prove_def) fun β ih hβ => ?_
    -- the terms of the sequence belong to `M`
    have h1 : ∀ η, η ∈ β → M (U η) := fun η hη => by
      have h2 := ih η hη (hβ.mem hη)
      obtain ⟨a, ha, ha'⟩ := hun _ h2
      obtain ⟨b, hb, hb'⟩ := hun _ ha
      obtain ⟨w, hw, hw'⟩ := hun _ hb
      obtain ⟨d, hd1, hd2⟩ := sep_mem_d0 h ht (k := 2) (P := fun A c =>
        ∃ ζ, ζ ∈ c 0 ∧ ∀ y, y ∈ c 2 → y ∈ app (c 1) ζ) (by prove_d0) (hp w hw) ![η, lam η U]
        (fun i => by fin_cases i; exacts [ho η (hβ.mem hη), h2])
      have h3 : ∀ x, x ∈ d ↔ x ∈ sep (power w) M ∧ ∃ ζ, ζ ∈ η ∧ ∀ y, y ∈ x → y ∈ app (lam (η : V) U) ζ := hd2
      have h4 : d = U η := ext fun x => by
        rw [h3, hUm, mem_sep hd, mem_power]
        have h5 : (∃ ζ, ζ ∈ η ∧ ∀ y, y ∈ x → y ∈ app (lam (η : V) U) ζ) ↔
            ∃ ζ, ζ ∈ η ∧ ∀ y, y ∈ x → y ∈ U ζ := exists_congr fun ζ => and_congr_right fun hζ => by
          rw [app_lam hζ (hU (DT.var 0))]
        rw [h5]
        refine ⟨fun h6 => ⟨h6.1.2, h6.2⟩, fun h6 => ⟨⟨fun y hy => ?_, h6.1⟩, h6.2⟩⟩
        obtain ⟨ζ, hζ, h7⟩ := h6.2
        refine (hw' y).2 ⟨U ζ, (hb' _).2 ⟨upair ζ (U ζ), (ha' _).2 ⟨opair ζ (U ζ), ?_, ?_⟩, ?_⟩, h7 y hy⟩
        · exact (mem_lam (hU (DT.var 0))).2 ⟨ζ, hζ, rfl⟩
        · exact mem_upair.2 (.inr rfl)
        · exact mem_upair.2 (.inr rfl)
      exact h4 ▸ hd1
    -- a class `K = M ∩ H(γ⁺)` that contains the terms and the sequences
    obtain ⟨Θ, hΘ, hr, -, -⟩ := exists_closed_stage isReg_omega
      (hβ.union (isOrd_rk (lam β U))) (G := fun x => x) (by prove_def) fun _ h => h
    have hβΘ : β ∈ Θ := hβ.mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inl hz)) hr
    have hLΘ : lam β U ∈ Vs Θ := (mem_Vs hΘ.1).2 ((isOrd_rk _).mem_of_subset_of_mem hΘ.1
      (fun z hz => mem_union.2 (.inr hz)) hr)
    have hsub : ∀ {x y}, x ∈ Vs Θ → y ⊆ x → y ∈ Vs Θ := fun hx hy => by
      obtain ⟨ζ, hζ, h2⟩ := mem_Vs'.1 hx
      exact mem_Vs'.2 ⟨ζ, hζ, fun z hz => h2 z (hy z hz)⟩
    have hUΘ : ∀ η, η ∈ β → U η ∈ Vs Θ := fun η hη => by
      have h2 := app_mem_Vs (x := η) hΘ hLΘ
      rwa [app_lam hη (hU (DT.var 0))] at h2
    have hsΘ : ∀ η, η ∈ β → lam η U ∈ Vs Θ := fun η hη => hsub hLΘ fun p hp => by
      obtain ⟨ζ, hζ, rfl⟩ := (mem_lam (hU (DT.var 0))).1 hp
      exact (mem_lam (hU (DT.var 0))).2 ⟨ζ, hβ.trans hζ hη, rfl⟩
    obtain ⟨K, hK1, hK2, -, hK4, hK5, -⟩ := ld_exists_inter h ht (Vs Θ)
    have hK : ∀ x, M x → x ∈ Vs Θ → K x := fun x hx h2 => hK4 x hx (subset_tc _ _ h2)
    obtain ⟨φ, hφ, hQ⟩ := d0_rankSeq.{u}
    have hQ' : ∀ η p s v x : classSub K, φ.Realize Empty.elim ![η, p, s, v, x] ↔
        (p : V) = opair (η : V) v ∧ IsFn (s : V) η ∧
        (∀ ξ, ξ ∈ (η : V) → ((x : V) ∈ app (s : V) ξ ↔
          ∃ ζ, ζ ∈ ξ ∧ ∀ y, y ∈ (x : V) → y ∈ app (s : V) ζ)) ∧
        ((x : V) ∈ (v : V) ↔ ∃ ζ, ζ ∈ (η : V) ∧ ∀ y, y ∈ (x : V) → y ∈ app (s : V) ζ) :=
      fun η p s v x => by
      rw [← (classEmb hK2).realize_delta0 hφ]
      exact (hQ ⟨V⟩ _).symm
    let F : classSub K → classSub K → Prop := fun η p => ∃ s v : classSub K, ∀ x : classSub K,
      φ.Realize Empty.elim ![η, p, s, v, x]
    have hF : DP fun c : Fin 2 → classSub K => F (c 0) (c 1) := by
      refine DP.ex (DP.ex (DP.all ?_))
      refine ((DP.of_formula φ).subst (t := ![fun c => c 0, fun c => c 1, fun c => c 2, fun c => c 3,
        fun c => c 4]) fun i => ?_).congr fun c => ?_
      · fin_cases i <;> exact DT.var _
      · refine iff_of_eq (congrArg _ (funext fun i => ?_))
        fin_cases i <;> rfl
    have hF' : ∀ η p : classSub K, (η : V) ∈ β → (F η p ↔ (p : V) = opair (η : V) (U η)) := by
      intro η p hη
      constructor
      · rintro ⟨s, v, h2⟩
        have h2 := fun x => (hQ' η p s v x).1 (h2 x)
        obtain ⟨h3, h4, -, -⟩ := h2 p
        have h5 : ∀ ξ, ξ ∈ (η : V) → app (s : V) ξ = U ξ := by
          refine mem_induction (P := fun ξ => ξ ∈ (η : V) → app (s : V) ξ = U ξ) (by prove_def)
            fun ξ ih' hξ => ?_
          have h6 : ∀ x, x ∈ app (s : V) ξ → K x := fun x hx =>
            hK2 _ _ (hK2 _ _ (hK2 _ _ (hK2 _ _ s.property (h4.opair_app_mem hξ))
              (mem_upair.2 (.inr rfl))) (mem_upair.2 (.inr rfl))) hx
          have h7 : (∀ x : classSub K, (∃ ζ, ζ ∈ ξ ∧ ∀ y, y ∈ (x : V) → y ∈ app (s : V) ζ) ↔
              ∃ ζ, ζ ∈ ξ ∧ ∀ y, y ∈ (x : V) → y ∈ U ζ) := fun x =>
            exists_congr fun ζ => and_congr_right fun hζ => by
              rw [ih' ζ hζ ((hβ.mem hη).trans hζ hξ)]
          refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
          · exact hUm.2 ⟨hK1 _ (h6 x hx), (h7 ⟨x, h6 x hx⟩).1 (((h2 ⟨x, h6 x hx⟩).2.2.1 ξ hξ).1 hx)⟩
          · have hxK : K x := hK x (hUm.1 hx).1
              (isTrans_Vs hΘ.1 _ (hUΘ ξ (hβ.trans hξ hη)) _ hx)
            exact ((h2 ⟨x, hxK⟩).2.2.1 ξ hξ).2 ((h7 ⟨x, hxK⟩).2 (hUm.1 hx).2)
        have h7 : (∀ x : classSub K, (∃ ζ, ζ ∈ (η : V) ∧ ∀ y, y ∈ (x : V) → y ∈ app (s : V) ζ) ↔
            ∃ ζ, ζ ∈ (η : V) ∧ ∀ y, y ∈ (x : V) → y ∈ U ζ) := fun x =>
          exists_congr fun ζ => and_congr_right fun hζ => by rw [h5 ζ hζ]
        rw [h3]
        refine congrArg _ (ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
        · have hxK := hK2 _ _ v.property hx
          exact hUm.2 ⟨hK1 _ hxK, (h7 ⟨x, hxK⟩).1 ((h2 ⟨x, hxK⟩).2.2.2.1 hx)⟩
        · have hxK : K x := hK x (hUm.1 hx).1 (isTrans_Vs hΘ.1 _ (hUΘ η hη) _ hx)
          exact (h2 ⟨x, hxK⟩).2.2.2.2 ((h7 ⟨x, hxK⟩).2 (hUm.1 hx).2)
      · intro h2
        refine ⟨⟨lam (η : V) U, hK _ (ih η hη (hβ.mem hη)) (hsΘ η hη)⟩,
          ⟨U η, hK _ (h1 η hη) (hUΘ η hη)⟩, fun x => (hQ' _ _ _ _ _).2 ⟨h2, isFn_lam _ (hU (DT.var 0)),
          fun ξ hξ => ?_, ?_⟩⟩
        · change (x : V) ∈ app (lam (η : V) U) ξ ↔ ∃ ζ, ζ ∈ ξ ∧ ∀ y, y ∈ (x : V) → y ∈ app (lam (η : V) U) ζ
          rw [app_lam hξ (hU (DT.var 0)), hUm, and_iff_right (hK1 _ x.property)]
          exact exists_congr fun ζ => and_congr_right fun hζ => by
            rw [app_lam ((hβ.mem hη).trans hζ hξ) (hU (DT.var 0))]
        · change (x : V) ∈ U η ↔ ∃ ζ, ζ ∈ (η : V) ∧ ∀ y, y ∈ (x : V) → y ∈ app (lam (η : V) U) ζ
          rw [hUm, and_iff_right (hK1 _ x.property)]
          exact exists_congr fun ζ => and_congr_right fun hζ => by
            rw [app_lam hζ (hU (DT.var 0))]
    have hβK : K β := hK β (ho β hβ) (ord_mem_Vs hΘ hβΘ)
    obtain ⟨b, hb⟩ := hK5.replacement F hF ⟨β, hβK⟩ fun η hη p q hp hq =>
      Subtype.ext (((hF' η p (coe_mem_coe.2 hη)).1 hp).trans ((hF' η q (coe_mem_coe.2 hη)).1 hq).symm)
    have h2 : (b : V) = lam β U := ext fun p => by
      rw [mem_lam (hU (DT.var 0))]
      constructor
      · intro hp
        obtain ⟨η, hη, h3⟩ := (hb ⟨p, hK2 _ _ b.property hp⟩).1 (coe_mem_coe.1 hp)
        exact ⟨η, coe_mem_coe.2 hη, (hF' η _ (coe_mem_coe.2 hη)).1 h3⟩
      · rintro ⟨η, hη, rfl⟩
        have hηK := hK2 _ _ hβK hη
        have hpK : K (opair η (U η)) := by
          have hpair : ∀ x y, K x → K y → K (upair x y) := fun x y hx hy => by
            obtain ⟨z, hz⟩ := hK5.pair ⟨x, hx⟩ ⟨y, hy⟩
            have h3 : (z : V) = upair x y := ext fun w => by
              rw [mem_upair]
              constructor
              · intro hw
                exact ((hz ⟨w, hK2 _ _ z.property hw⟩).1 (coe_mem_coe.1 hw)).imp
                  (congrArg Subtype.val) (congrArg Subtype.val)
              · rintro (rfl | rfl)
                · exact coe_mem_coe.2 ((hz ⟨w, hx⟩).2 (.inl rfl))
                · exact coe_mem_coe.2 ((hz ⟨w, hy⟩).2 (.inr rfl))
            exact h3 ▸ z.property
          exact hpair _ _ (hpair _ _ hηK hηK) (hpair _ _ hηK (hK _ (h1 η hη) (hUΘ η hη)))
        exact coe_mem_coe.2 ((hb ⟨_, hpK⟩).2 ⟨⟨η, hηK⟩, coe_mem_coe.1 hη, (hF' _ _ hη).2 rfl⟩)
    exact h2 ▸ hK1 _ b.property
  have h1 := key (succ α) hα.succ
  have h2 := ht _ (opair α (U α)) h1 ((mem_lam (hU (DT.var 0))).2 ⟨α, mem_succ.2 (.inr rfl), rfl⟩)
  have h3 := ht _ (upair α (U α)) h2 (mem_upair.2 (.inr rfl))
  exact ht _ (U α) h3 (mem_upair.2 (.inr rfl))

end ZFC

end Woodin2019
