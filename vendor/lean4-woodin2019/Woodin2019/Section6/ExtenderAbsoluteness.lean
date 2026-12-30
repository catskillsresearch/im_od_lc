module

public import Woodin2019.Section6.HamkinsEmbeddings
public import Woodin2019.Section6.Definability
public import Woodin2019.Section6.ImageModel
public import Woodin2019.Section6.WeakExtenderCover
public import Woodin2019.Section1.LargeCardinalsSupercompact
public import Woodin2019.Section1.ExtendersBasic

/-!
# Extenders of the universe and inner models with cover and approximation

Theorem 6.19 of the notes, and Theorem 6.31 for weak extender models.

* `IsEmbedding.isReg_crit`, `IsEmbedding.isInacc_crit`: an uncountable critical point is inaccessible.
* `coe_Hc`, `isStrongLimit_classSub`: a transitive class `M ⊇ H(γ)` computes `H(γ)` correctly, for a
  strong limit cardinal `γ`.
* `imCls_iff_of_mem_Hc`: `j(N) ∩ H(γ) = N ∩ H(γ)`, by the Definability Theorem.
* `IsClassEmb.agree_Hc`: if `k : A → B` is an elementary embedding of inner models that fixes the
  ordinals below `γ`, then `A ∩ H(γ) = B ∩ H(γ)`.
* `extInter N E`, `extInter_derExt`: the sequence `E ∩ N = ⟨E_s ∩ N⟩`.
* `theorem6_19`, `theorem6_31`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {δ γ κ : V}

/-- The critical point of an elementary embedding is regular, if it is uncountable. -/
theorem _root_.SetModel.IsEmbedding.isReg_crit (hj : IsEmbedding j M) (hκ : IsCritP j κ)
    (hω : omega ∈ κ) : IsReg κ := by
  obtain ⟨hO, hfix, hne⟩ := hκ
  have hκκ := hj.lc_crit_mem ⟨hO, hfix, hne⟩
  refine ⟨⟨hO, ⟨_, hω⟩, fun ξ hξ => ?_⟩, fun α hα f hf => ?_⟩
  · rcases (hO.mem hξ).succ.trichotomy hO with h | h | h
    · exact h
    · exact (hne (by rw [← h, hj.map_succ, hfix ξ hξ])).elim
    · rcases mem_succ.1 h with h | h
      · exact (mem_irrefl _ (hO.trans h hξ)).elim
      · exact (mem_irrefl κ (by rwa [← h] at hξ)).elim
  · by_contra hcon
    push Not at hcon
    have := hj.isZFC
    have h1 := (hj.up_iff (P := fun A (c : Fin 3 → A) => ∀ β, β ∈ c 0 → ∃ ξ, ξ ∈ c 1 ∧ app (c 2) ξ ∉ β)
      (by prove_up) ![κ, α, f]).2 hcon ⟨κ, hj.ord_mem hO⟩ (coe_mem_coe.1 hκκ)
    obtain ⟨ξ, hξ, h2⟩ := h1
    have hξ' : (ξ : V) ∈ α := hfix α hα ▸ (coe_mem_coe.2 hξ : (ξ : V) ∈ j α)
    refine h2 (coe_mem_coe.1 ?_)
    have h3 : ((app (hj.toFun f) ξ : classSub M) : V) = app f ξ := by
      refine ((classEmb hj.trans).map_app _ _).trans ?_
      change app (j f) (ξ : V) = _
      have h4 := hfix _ (hO.trans hξ' hα)
      rw [← hfix _ (hf.app_mem hξ'), hj.map_app, h4]
    exact h3.symm ▸ hf.app_mem hξ'

theorem _root_.SetModel.IsEmbedding.isInacc_crit (hj : IsEmbedding j M) (hκ : IsCritP j κ)
    (hω : omega ∈ κ) : IsInacc κ :=
  hj.lc_isInacc (hj.isReg_crit hκ hω) hω hκ

/-! ### The sets `H(γ)` in a transitive class -/

theorem IsStrongLimit.exists_reg₂ {a b : V} (hγ : IsStrongLimit γ) (hω : omega ∈ γ) (ha : a ∈ Hc γ)
    (hb : b ∈ Hc γ) : ∃ μ, μ ∈ γ ∧ IsReg μ ∧ omega ∈ μ ∧ a ∈ Hc μ ∧ b ∈ Hc μ ∧ Hc μ ∈ Hc γ := by
  obtain ⟨μ, hμ, h1, h2, h3⟩ := hγ.exists_reg isOrd_omega (Subset.refl _) hω ha
  obtain ⟨ν, hν, h4, h5, h6⟩ := hγ.exists_reg h1.1.1 (h1.1.1.1 _ h2) hμ hb
  have hων := h4.1.1.trans h2 h5
  exact ⟨ν, hν, h4, hων, Hc_mono h1.isCard h4.isCard (h4.1.1.1 _ h5) _ h3, h6,
    hγ.Hc_mem h4.isCard (h4.1.1.1 _ hων) hν⟩

theorem IsStrongLimit.subset_prod_mem {a b f : V} (hγ : IsStrongLimit γ) (hω : omega ∈ γ)
    (ha : a ∈ Hc γ) (hb : b ∈ Hc γ) (hf : f ⊆ prod a b) : f ∈ Hc γ := by
  obtain ⟨μ, -, h1, -, h2, h3, h4⟩ := hγ.exists_reg₂ hω ha hb
  have hT := isTrans_Hc h1.isCard
  refine hγ.rel_mem hω h4 fun z hz => ?_
  obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hf z hz)
  exact opair_mem_prod.2 ⟨hT a h2 x hx, hT b h3 y hy⟩

/-- A transitive class that contains `H(γ)` computes the size of the elements of `H(γ)` correctly,
relative to `γ`. -/
theorem sizeLtIn_of_mem_Hc {a : V} (hγ : IsStrongLimit γ) (hω : omega ∈ γ) (hH : ∀ x, x ∈ Hc γ → M x)
    (ha : a ∈ Hc γ) : SizeLtIn M a γ := by
  obtain ⟨α, hα, f, hf⟩ := sizeLt_of_mem_Hc hγ.1 ha
  exact ⟨α, hα, f, hH f (hγ.subset_prod_mem hω ha (ord_mem_Hc hγ.1 (hγ.1.1.1 _ hω) hα) hf.1.1), hf⟩

section Inner

variable (hM : IsInnerModel M) (hγ : IsStrongLimit γ) (hω : omega ∈ γ) (hH : ∀ x, x ∈ Hc γ → M x)

include hM hγ hω hH

theorem coe_Hc : haveI := hM.zfc
    ((Hc (⟨γ, hM.ord _ hγ.1.1⟩ : classSub M) : classSub M) : V) = Hc γ := by
  have := hM.zfc
  have hγ' : IsCard (⟨γ, hM.ord _ hγ.1.1⟩ : classSub M) :=
    (isCardIn_iff hM.trans _).1 (hγ.1.isCardIn (N := M))
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have hxM := hM.trans _ _ (Subtype.property _) hx
    obtain ⟨T, h1, h2, h3⟩ := (mem_Hc hγ').1 ((coe_mem_coe (x := ⟨x, hxM⟩)).1 hx)
    exact (mem_Hc hγ.1).2 ⟨T, hM.emb.isTrans_iff.2 h1, ((sizeLtIn_iff hM.trans _ _).2 h2).sizeLt,
      coe_mem_coe.2 h3⟩
  · obtain ⟨μ, -, h1, -, h2, -, h3⟩ := hγ.exists_reg₂ hω hx hx
    refine (coe_mem_coe (x := ⟨x, hH x hx⟩)).2 ((mem_Hc hγ').2 ⟨⟨Hc μ, hH _ h3⟩, ?_, ?_, ?_⟩)
    · exact hM.emb.isTrans_iff.1 (isTrans_Hc h1.isCard)
    · exact (sizeLtIn_iff hM.trans _ _).1 (sizeLtIn_of_mem_Hc hγ hω hH h3)
    · exact coe_mem_coe.1 h2

theorem isStrongLimit_classSub : haveI := hM.zfc
    IsStrongLimit (⟨γ, hM.ord _ hγ.1.1⟩ : classSub M) := by
  have := hM.zfc
  refine ⟨(isCardIn_iff hM.trans _).1 (hγ.1.isCardIn (N := M)), ?_, fun α hα => ?_⟩
  · rw [← hM.emb.subset_iff, hM.emb.map_omega]
    exact hγ.2.1
  · have hα' : (α : V) ∈ γ := coe_mem_coe.2 hα
    obtain ⟨μ, -, h1, h1', h2, -, h3⟩ := hγ.exists_reg₂ hω (ord_mem_Hc hγ.1 hγ.2.1 hα')
      (ord_mem_Hc hγ.1 hγ.2.1 hα')
    refine (sizeLtIn_iff hM.trans _ _).1 (sizeLtIn_of_mem_Hc hγ hω hH (hγ.subset_mem hω h3
      fun x hx => ?_))
    have hxM := hM.trans _ _ (Subtype.property _) hx
    have h4 : x ⊆ α := hM.emb.subset_iff.2 (mem_power.1 ((coe_mem_coe (x := ⟨x, hxM⟩)).1 hx))
    exact mem_Hc_of_subset h1 h1' (fun z hz => isTrans_Hc h1.isCard _ h2 z (h4 z hz))
      (SmallCard.subset h4 (sizeLt_of_mem_Hc h1.isCard h2))

end Inner

omit [IsZFC V] in
/-- An inner model `P ⊆ M` that is definable in the structure `(M, ∈)` is an inner model of this
structure. -/
theorem isInnerModel_classSub {P : V → Prop} (hM : IsInnerModel M) (hP : IsInnerModel P)
    (hPM : ∀ x, P x → M x) (hd : haveI := hM.zfc; DP fun c : Fin 1 → classSub M => P (c 0 : classSub M)) :
    haveI := hM.zfc; IsInnerModel (V := classSub M) fun x => P x := by
  have := hM.zfc
  refine ⟨hd, fun x y hx hy => hP.trans _ _ hx (coe_mem_coe.2 hy),
    fun α hα => hP.ord _ (hM.emb.isOrd_iff.2 hα), ?_⟩
  have h1 : (fun v => ∃ h : M v, P ((⟨v, h⟩ : classSub M) : V)) = P :=
    funext fun v => propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨hPM v h, h⟩⟩
  have hr : ∀ {W : Type u} [L.Structure W] (ψ : L.Sentence), W ⊨ ψ ↔
      BoundedFormula.Realize ψ (Empty.elim : Empty → W) fun i : Fin 0 => i.elim0 := fun {W} _ ψ => by
    unfold Sentence.Realize Formula.Realize
    rw [Subsingleton.elim (default : Empty → W) Empty.elim,
      Subsingleton.elim (default : Fin 0 → W) fun i : Fin 0 => i.elim0]
  have key : ∀ ψ : L.Sentence, classSub P ⊨ ψ → classSub (fun x : classSub M => P x) ⊨ ψ :=
    fun ψ h => by
      have h2 := (rC_iff (N := P) ψ fun i : Fin 0 => i.elim0).2 ((hr ψ).1 h)
      refine (hr ψ).2 ((rC_iff (N := fun x : classSub M => P x) ψ fun i : Fin 0 => i.elim0).1
        ((rC_classSub (N := fun x : classSub M => P x) ψ _).2 ?_))
      rw [h1]
      refine (iff_of_eq (congrArg (RC P ψ) (funext fun i => i.elim0))).1 h2
  have h5 := hP.zfc
  have h6 : classSub P ⊨ ZFC := models_ZFC
  have h7 : classSub (fun x : classSub M => P x) ⊨ ZFC :=
    ⟨fun ψ hψ => key ψ (h6.realize_of_mem ψ hψ)⟩
  infer_instance

/-! ### The comparison of `j(N)` with `N` -/

/-- Let `j : V → M` be an elementary embedding with critical point `κ > δ`, and let `γ > δ` be a strong
limit cardinal with `H(γ) ⊆ M`. If `N` has the `δ`-cover and the `δ`-approximation property, then
`j(N) ∩ H(γ) = N ∩ H(γ)`, by the Definability Theorem in `V` and in `M`. -/
theorem imCls_iff_of_mem_Hc (hj : IsEmbedding j M) (hN : IsInnerModel N) (hδ : IsReg δ)
    (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ) (hκ : IsCritP j κ) (hδκ : δ ∈ κ)
    (hγ : IsStrongLimit γ) (hδγ : δ ∈ γ) (hH : ∀ x, x ∈ Hc γ → M x) {x : V} (hx : x ∈ Hc γ) :
    imCls j N x ↔ N x := by
  have hM := hj.isInnerModel
  have hzM := hj.isZFC
  have hP := isInnerModel_imCls hj hN
  have hPM : ∀ x, imCls j N x → M x := fun x hx => imCls_subset hj hx
  have hωγ := hγ.1.1.trans hω hδγ
  have hjδ : hj.toFun δ = ⟨δ, hj.ord_mem hδ.1.1⟩ := Subtype.ext (hκ.2.1 δ hδκ)
  obtain ⟨θ, p, hθ⟩ := exists_inCls hN.definable
  have hPθ : ∀ w : classSub M, imCls j N w ↔ inCls θ ⟨classSub M⟩ (hj.toFun p) w := fun w =>
    (imCls_iff hj hθ).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨w.2, h⟩⟩
  have hP' : IsInnerModel (V := classSub M) fun w => imCls j N w :=
    isInnerModel_classSub hM hP hPM ((dp_inCls θ (hj.toFun p)).congr fun c => hPθ _)
  -- cover and approximation in the structure `(M, ∈)`
  have hc' : HasCover (V := classSub M) (fun w => imCls j N w) (hj.toFun δ) := fun σ hσ hs => by
    obtain ⟨τ, h1, h2, h3⟩ := hasCoverIn_imCls hj hN hc σ σ.2
      (fun x hx => hσ ⟨x, hM.trans _ _ σ.2 hx⟩ (coe_mem_coe.1 hx)) ((sizeLtIn_iff hj.trans σ _).2 hs)
    exact ⟨⟨τ, hPM τ h1⟩, h1, fun x hx => coe_mem_coe.1 (h2 _ (coe_mem_coe.2 hx)),
      (sizeLtIn_iff hj.trans ⟨τ, hPM τ h1⟩ _).1 h3⟩
  have ha' : HasApprox (V := classSub M) (fun w => imCls j N w) (hj.toFun δ) := fun X hX h => by
    refine hasApproxIn_imCls hj hN ha X X.2 (fun x hx => hX ⟨x, hM.trans _ _ X.2 hx⟩
      (coe_mem_coe.1 hx)) fun τ hτ hs => ?_
    have h1 := h ⟨τ, hPM τ hτ⟩ hτ ((sizeLtIn_iff hj.trans ⟨τ, hPM τ hτ⟩ _).1 hs)
    change imCls j N ((X ∩ ⟨τ, hPM τ hτ⟩ : classSub M) : V) at h1
    rwa [show ((X ∩ ⟨τ, hPM τ hτ⟩ : classSub M) : V) = (X : V) ∩ τ from
      (classEmb hj.trans).map_inter X ⟨τ, hPM τ hτ⟩] at h1
  -- the parameter `A = N ∩ H(δ⁺)` is fixed by `j`
  have hδω : omega ⊆ δ := hδ.1.1.1 _ hω
  have hsucc := cardSucc_spec (leC_of_subset hδω)
  have hAm : ∀ y, y ∈ sep (Hc (cardSucc δ)) N ↔ y ∈ Hc (cardSucc δ) ∧ N y := fun y =>
    mem_sep hN.definable
  have hκi := hj.isInacc_crit hκ (hκ.1.trans hω hδκ)
  have hsκ : cardSucc δ ∈ κ := (IsStrongLimit.cardSucc_mem (γ := κ) ⟨hκi.1.isCard,
    hκ.1.1 _ (hκ.1.trans hω hδκ), hκi.2.2⟩ hδκ hδω)
  have hjA : j (sep (Hc (cardSucc δ)) N) = sep (Hc (cardSucc δ)) N := by
    refine hj.map_eq_of_sizeLt hκ (SizeLt.mono (leC_of_subset fun y hy => ?_) (hκi.sizeLt_Vs hsκ))
      fun y hy => hj.map_eq_of_mem_Hc hδω hκ hδκ ((hAm y).1 hy).1
    exact ((mem_sep (by prove_def)).1 ((hAm y).1 hy).1).1
  have hA' : ((sep (Hc (cardSucc (hj.toFun δ))) (fun w : classSub M => imCls j N w) : classSub M) : V) =
      sep (Hc (cardSucc δ)) N := by
    have h1 := congrArg Subtype.val (hj.ut_eq (f := fun A c => sep (Hc (cardSucc (c 0))) fun x =>
      inCls θ A (c 1) x) (by prove_up) ![δ, p])
    rw [show (fun w : classSub M => imCls j N w) = fun w => inCls θ ⟨classSub M⟩ (hj.toFun p) w from
      funext fun w => propext (hPθ w)]
    refine h1.trans ?_
    change j (sep (Hc (cardSucc δ)) fun x => inCls θ ⟨V⟩ p x) = _
    rw [show (fun x => inCls θ ⟨V⟩ p x) = N from (funext fun x => propext (hθ x)).symm, hjA]
  obtain ⟨φ, -, h⟩ := theorem6_15.{u}
  have h1 := (h V N δ hN hδ hω hc ha γ hγ hδγ).2 x hx
  have hδ' : IsReg (hj.toFun δ) := (hj.up_iff (P := fun A (c : Fin 1 → A) => IsReg (c 0))
    (by prove_up) ![δ]).2 hδ
  have hω' : (omega : classSub M) ∈ hj.toFun δ := by
    rw [← coe_mem_coe, hjδ, show ((omega : classSub M) : V) = omega from (classEmb hj.trans).map_omega]
    exact hω
  let γ' : classSub M := ⟨γ, hM.ord _ hγ.1.1⟩
  have hHγ : ((Hc γ' : classSub M) : V) = Hc γ := coe_Hc hM hγ hωγ hH
  let x' : classSub M := ⟨x, hH x hx⟩
  have hx' : x' ∈ Hc γ' := coe_mem_coe.1 (by rw [hHγ]; exact hx)
  have h2 := (h (classSub M) (fun w => imCls j N w) (hj.toFun δ) hP' hδ' hω' hc' ha' γ'
    (isStrongLimit_classSub hM hγ hωγ hH) (by rw [hjδ]; exact coe_mem_coe.1 hδγ)).2 x' hx'
  have h3 := (D1.rIn.{u} (n := 3) φ (f := fun _ c => c 2) (t := ![fun _ c => c 0, fun _ c => c 1])
    (.var _) (fun i => by fin_cases i <;> [exact .var 0; exact .var 1])).map_endEmb
      (classEmb hj.trans) ![x', sep (Hc (cardSucc (hj.toFun δ))) fun w => imCls j N w, Hc γ']
  refine Iff.trans h2.symm (Iff.trans ?_ h1)
  refine Iff.trans ?_ (h3.symm.trans ?_)
  · refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i <;> rfl
  · change RIn ((Hc γ' : classSub M) : V) φ _ ↔ _
    rw [hHγ]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i
    · rfl
    · exact hA'

/-- Let `k : A → B` be an elementary embedding of inner models that fixes the ordinals below the strong
limit cardinal `γ`. Then `A ∩ H(γ) = B ∩ H(γ)`: the elements of `H(γ)` are coded by relations on
ordinals less than `γ`, and `k` fixes these relations. -/
theorem IsClassEmb.agree_Hc {A B : V → Prop} {k : V → V} (hk : IsClassEmb k A B)
    (hA : IsInnerModel A) (hB : IsInnerModel B) (hγ : IsStrongLimit γ) (hω : omega ∈ γ)
    (hfix : ∀ ξ, ξ ∈ γ → k ξ = ξ) {x : V} (hx : x ∈ Hc γ) : A x ↔ B x := by
  have hO := hγ.1.1
  have hpair : ∀ θ, θ ∈ γ → k (prod θ θ) = prod θ θ := fun θ hθ => by
    have h1 := hA.ord _ (hO.mem hθ)
    have h2 := hk.map_s1T₄ hA hB (F := fun _ a _ _ _ => prod a a) (by prove_s1) h1 h1 h1 h1
    rwa [hfix θ hθ] at h2
  have hop : ∀ θ, θ ∈ γ → ∀ z, z ∈ prod θ θ → k z = z := fun θ hθ z hz => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
    have h1 := hA.ord _ (hO.mem (hO.trans ha hθ))
    have h2 := hA.ord _ (hO.mem (hO.trans hb hθ))
    have h3 := hk.map_s1T₄ hA hB (F := fun _ a b _ _ => opair a b) (by prove_s1) h1 h2 h1 h1
    rwa [hfix a (hO.trans ha hθ), hfix b (hO.trans hb hθ)] at h3
  have hfixE : ∀ θ, θ ∈ γ → ∀ E, A E → E ⊆ prod θ θ → k E = E := fun θ hθ E hE hEθ => by
    have h1 : k E ⊆ prod θ θ := hpair θ hθ ▸ (hk.subset_iff hA hB hE
      (hA.prod (hA.ord _ (hO.mem hθ)) (hA.ord _ (hO.mem hθ)))).2 hEθ
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have h2 := hop θ hθ z (h1 z hz)
      have h3 : A z := hA.trans _ _ (hA.prod (hA.ord _ (hO.mem hθ)) (hA.ord _ (hO.mem hθ))) (h1 z hz)
      rw [← h2] at hz
      exact (hk.mem_iff hA hB h3 hE).1 hz
    · rw [← hop θ hθ z (hEθ z hz)]
      exact (hk.mem_iff hA hB (hA.trans _ _ hE hz) hE).2 hz
  have key : ∀ θ, θ ∈ γ → ∀ E, E ⊆ prod θ θ → (A E ↔ B E) := fun θ hθ E hEθ => by
    refine ⟨fun h => hfixE θ hθ E h hEθ ▸ hk.mem E h, fun h => ?_⟩
    have hθN := hA.ord _ (hO.mem hθ)
    have hpN := hA.prod hθN hθN
    -- an enumeration in `A` of the relations on `θ`
    have hQ := hA.power_mem hpN
    obtain ⟨ζ, g, hζ, hg, hgb, hζ'⟩ := hA.exists_enum hQ
    have hζγ : ζ ∈ γ := by
      refine hζ' γ hγ.1 ?_
      have hθH := ord_mem_Hc hγ.1 hγ.2.1 hθ
      obtain ⟨μ, -, h1, h2, h3, -, h4⟩ := hγ.exists_reg₂ hω hθH hθH
      exact SizeLt.mono (leC_of_subset fun r hr => rel_mem_Hc h1 h2 h3 h3
        (mem_power.1 ((mem_sep hA.definable).1 hr).1)) (sizeLt_of_mem_Hc hγ.1 h4)
    have h1 : ran g = sep (power (prod θ θ)) A := SetModel.ext fun r => by
      rw [hgb.1.1.isFn.mem_ran_iff]
      exact ⟨fun ⟨ξ, hξ, h⟩ => h ▸ hgb.1.1.app_mem hξ, hgb.2 r⟩
    have h2 : ran (k g) = sep (power (prod θ θ)) B := by
      rw [← hk.map_s1T₄ hA hB (F := fun _ a _ _ _ => ran a) (by prove_s1) hg hg hg hg, h1,
        ld_emb_power hA hB hk hpN, hpair θ hθ]
    have h3 : IsFn (k g) ζ := by
      have h4 := (hk.d1_iff hA hB (P := fun A (c : Fin 2 → A) => IsFn (c 0) (c 1)) (by prove_s1) ![g, ζ]
        fun i => by fin_cases i <;> [exact hg; exact hA.ord _ hζ]).2 hgb.1.1.isFn
      change IsFn (k g) (k ζ) at h4
      rwa [hfix ζ hζγ] at h4
    obtain ⟨ξ, hξ, rfl⟩ := h3.mem_ran_iff.1 (h2 ▸ (mem_sep hB.definable).2 ⟨mem_power.2 hEθ, h⟩)
    have hξγ := hO.trans hξ hζγ
    have h5 := hgb.1.1.app_mem hξ
    obtain ⟨h6, h7⟩ := (mem_sep hA.definable).1 h5
    have h8 : k (app g ξ) = app (k g) (k ξ) := hk.map_app hA hB hg (hA.ord _ (hO.mem hξγ))
    rw [hfix ξ hξγ, hfixE θ hθ _ h7 (mem_power.1 h6)] at h8
    exact h8 ▸ h7
  have h1 := sizeLt_tc_of_mem_Hc hγ.1 hx
  constructor
  · intro h
    obtain ⟨θ, E, e, h2, h3, -, h4, h5, ⟨α, hα, rfl⟩, h6⟩ := hA.exists_code h
    exact hB.coll_mem (hB.ord _ h2) ((key θ (h6 γ hγ.1 h1) E h4).1 h3) h5 hα
  · intro h
    obtain ⟨θ, E, e, h2, h3, -, h4, h5, ⟨α, hα, rfl⟩, h6⟩ := hB.exists_code h
    exact hA.coll_mem (hA.ord _ h2) ((key θ (h6 γ hγ.1 h1) E h4).2 h3) h5 hα

/-! ### Theorem 6.19 -/

/-- **Theorem 6.19** (`thm:6.19`). Let `δ` be an uncountable regular cardinal, and let `N` be an inner
model with the `δ`-cover and the `δ`-approximation property. Let `γ > δ` be a strong limit cardinal with
`cof(γ) ≥ δ`, and let `j : V → M` be an elementary embedding with critical point greater than `δ` such
that `H(γ) ⊆ M`. Let `E` be the `N`-extender of length `γ` given by `j`, with the ultrapower embedding
`j_E : N → N_E`. Then

1. `N_E ∩ H(γ) = N ∩ H(γ)`;
2. `E ∈ N`.

The notes print "the `N`-extender of length `γ` given by `E`", for "given by `j`". -/
theorem theorem6_19 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) (hγ : IsStrongLimit γ) (hδγ : δ ∈ γ) (hcof : δ ⊆ cof γ)
    (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ) (hH : ∀ x, x ∈ Hc γ → M x) {jE : V → V}
    {NE : V → Prop} (hU : IsUltExt N (derExt N j γ) γ jE NE) :
    (∀ x, x ∈ Hc γ → (NE x ↔ N x)) ∧ N (derExt N j γ) := by
  have hO := hγ.1.1
  have hωγ := hO.trans hω hδγ
  have hjc := isClassEmb_imCls hj hN
  have hP := isInnerModel_imCls hj hN
  have hNE := hU.isInnerModel hN
  obtain ⟨k, hk, hk1, hk2, -⟩ := lc_factor_map hjc hN hP hU
  have h1 : ∀ x, x ∈ Hc γ → (NE x ↔ N x) := fun x hx =>
    (hk.agree_Hc hNE hP hγ hωγ hk2 hx).trans
      (imCls_iff_of_mem_Hc hj hN hδ hω hc ha hκ hδκ hγ hδγ hH hx)
  refine ⟨h1, ?_⟩
  have hγL : IsLim γ := hγ.1.isLim hγ.2.1
  have hfix : ∀ ξ, ξ ∈ δ → jE ξ = ξ := fun ξ hξ => by
    have hξN := hN.ord _ (hδ.1.1.mem hξ)
    have h2 : k (jE ξ) = k ξ := by
      rw [← hk1 ξ hξN, hκ.2.1 ξ (hκ.1.trans hξ hδκ), hk2 ξ (hO.trans hξ hδγ)]
    exact (hk.inj hNE hP (hU.emb.mem _ hξN) (hNE.ord _ (hδ.1.1.mem hξ))).1 h2
  have hFS := FinSeq_mem hN (hN.ord _ hO)
  rw [hU.eq]
  refine (derExt_mem_iff hU.emb hN hNE hδ ha hO hfix (Subset.refl _) hδγ).1 fun A hA _ => ?_
  refine ha _ (fun x hx => hN.trans _ _ hFS (mem_inter.1 hx).2) fun τ hτ hs => ?_
  -- the elements of `τ` are finite sequences in some `β < γ`
  obtain ⟨β, hβ, h2⟩ : ∃ β, β ∈ γ ∧ FinSeq γ ∩ τ ⊆ FinSeq β := by
    have hS := hδ.smallCard hω
    have h3 : SizeLt (bigU (FinSeq γ ∩ τ) ran) δ := by
      refine hS.bigU (SmallCard.subset (fun x hx => (mem_inter.1 hx).2) hs) (by prove_def) fun s hs => ?_
      obtain ⟨n, hn, h4⟩ := mem_FinSeq.1 (mem_inter.1 hs).1
      have h5 : ran s = repl n (app s) := SetModel.ext fun y => by
        rw [h4.isFn.mem_ran_iff, mem_repl]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
      rw [h5]
      exact SmallCard.repl (by prove_def) ⟨n, hδ.1.1.trans hn hω, .refl n⟩
    obtain ⟨β, hβ, h4⟩ := bounded_of_sizeLt_cof hγL (let ⟨ζ, hζ, h⟩ := h3; ⟨ζ, hcof _ hζ, h⟩) (F := fun x => x) (by prove_def)
      fun x hx => by
        obtain ⟨s, hs, hx⟩ := (mem_bigU (by prove_def)).1 hx
        obtain ⟨n, hn, h4⟩ := mem_FinSeq.1 (mem_inter.1 hs).1
        obtain ⟨i, hi, rfl⟩ := h4.isFn.mem_ran_iff.1 hx
        exact h4.app_mem hi
    refine ⟨β, hβ, fun s hs => ?_⟩
    obtain ⟨n, hn, h5⟩ := mem_FinSeq.1 (mem_inter.1 hs).1
    exact mem_FinSeq.2 ⟨n, hn, h5.isFn.isFunc fun i hi => h4 _ ((mem_bigU (by prove_def)).2 ⟨s, hs,
      h5.isFn.mem_ran_iff.2 ⟨i, hi, rfl⟩⟩)⟩
  have h3 : jE A ∩ FinSeq γ ∩ τ = (jE A ∩ FinSeq β) ∩ τ := SetModel.ext fun s => by
    simp only [mem_inter]
    exact ⟨fun ⟨⟨h4, h5⟩, h6⟩ => ⟨⟨h4, h2 s (mem_inter.2 ⟨h5, h6⟩)⟩, h6⟩,
      fun ⟨⟨h4, h5⟩, h6⟩ => ⟨⟨h4, FinSeq_mono (hO.1 β hβ) s h5⟩, h6⟩⟩
  rw [h3]
  refine hN.inter ((h1 _ ?_).1 (hNE.inter (hU.emb.mem A hA) (FinSeq_mem hNE (hNE.ord _ (hO.mem hβ))))) hτ
  -- `j_E(A) ∩ β^{<ω}` belongs to `H(γ)`
  have hβH := ord_mem_Hc hγ.1 hγ.2.1 hβ
  obtain ⟨μ, -, h4, h5, h6, -, h7⟩ := hγ.exists_reg₂ hωγ hβH hβH
  refine hγ.subset_mem hωγ h7 fun s hs => ?_
  obtain ⟨n, hn, h8⟩ := mem_FinSeq.1 (mem_inter.1 hs).2
  exact rel_mem_Hc h4 h5 (ord_mem_Hc h4.isCard (h4.1.1.1 _ h5) (h4.1.1.trans hn h5)) h6 h8.1

/-- The intersection `E ∩ N` of an extender `E = ⟨E_s : s ∈ [γ]^{<ω}⟩` with a class `N`: the sequence
`⟨E_s ∩ N : s ∈ [γ]^{<ω}⟩`. -/
noncomputable def extInter {V : Type u} [L.Structure V] [IsZF V] (N : V → Prop)
    (E : V) : V := lam (dom E) fun s => sep (app E s) N

/-- For the extender `E` of length `γ` given by an embedding `j : V → M`, the sequence `E ∩ N` is the
`N`-extender of length `γ` given by `j`. -/
theorem extInter_derExt (hj : IsEmbedding j M) (hN : IsInnerModel N) :
    extInter N (derExt (fun _ => True) j γ) = derExt N j γ := by
  have hT := isInnerModel_true (V := V)
  have hjc := isClassEmb_imCls hj hN
  have hE : IsFn (derExt (fun _ => True) j γ) (fins γ) := isFn_lam _ (lc_dt_derExt_body hj.lc_isClassEmb hT _)
  have hE' : IsFn (derExt N j γ) (fins γ) := isFn_lam _ (lc_dt_derExt_body hjc hN _)
  have hF : DT fun c : Fin 1 → V => sep (app (derExt (fun _ => True) j γ) (c 0)) N :=
    DT.sep (.app (.const _) (.var _)) (hN.dp (.var _))
  rw [extInter, hE.dom_eq]
  refine IsFn.ext (isFn_lam _ hF) hE' fun s hs => SetModel.ext fun Z => ?_
  rw [app_lam hs hF, mem_sep hN.definable, lc_app_derExt hj.lc_isClassEmb hT hs, lc_app_derExt hjc hN hs]
  exact ⟨fun ⟨⟨h1, _, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, trivial, h3⟩, h2⟩⟩

/-- **Theorem 6.31** (`thm:6.31`). Let `N` be a weak extender model for the supercompactness of `δ`. Let
`γ > δ` be a strong limit cardinal with `cof(γ) ≥ δ`, and let `j : V → M` be an elementary embedding
with critical point greater than `δ` such that `H(γ) ⊆ M`. Let `E` be the extender of length `γ` given by
`j`, and let `j_E : N → N_E` be the ultrapower embedding given by `E ∩ N`. Then

1. `N_E ∩ H(γ) = N ∩ H(γ)`;
2. `E ∩ N ∈ N`.

The notes print "the extender of length `γ` given by `E`", for "given by `j`", and write `Ult₀(N, E)` for
the ultrapower of `N` by `E ∩ N`. -/
theorem theorem6_31 (hN : IsWeakExtenderModel N δ) (hγ : IsStrongLimit γ) (hδγ : δ ∈ γ)
    (hcof : δ ⊆ cof γ) (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ)
    (hH : ∀ x, x ∈ Hc γ → M x) {E : V} (hE : E = derExt (fun _ => True) j γ) {jE : V → V}
    {NE : V → Prop} (hU : IsUltExt N (extInter N E) γ jE NE) :
    (∀ x, x ∈ Hc γ → (NE x ↔ N x)) ∧ N (extInter N E) := by
  subst hE
  rw [extInter_derExt hj hN.toIsInnerModel] at hU ⊢
  exact theorem6_19 hN.toIsInnerModel hN.supercompact.isInacc.1 hN.supercompact.2.1 (theorem6_26 hN).2
    (theorem6_26 hN).1 hγ hδγ hcof hj hκ hδκ hH hU

end Woodin2019
