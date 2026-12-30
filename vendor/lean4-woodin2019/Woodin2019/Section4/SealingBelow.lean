module

public import Woodin2019.Section4.SealingBounded
public import Woodin2019.Section4.SealingCodes
public import SetModel.UniversallyBaire.Semiscales
public import Woodin2019.Section4.ReflectedSentence

/-!
# Universally Baire sets of `V_γ[G]` for a limit `γ` of Woodin cardinals (Section 4)

Let `δ` be supercompact, let there be a proper class of Woodin cardinals, and let `V_{δ+1}` be countable in
the generic extension `V[G]` by a forcing notion in `V_γ`, where `γ` is a limit of Woodin cardinals. A set of
reals with the property of Baire in the spaces of `V_γ[G]` is universally Baire in `V[G]`
(`se_ubBelow_iff_isUB`). This is Theorem 4.3(2).

Let `δ < δ₀ < μ < γ`, where `δ₀` and `μ` are Woodin cardinals with the forcing notion in `V_{δ₀}`. In the model
`V_μ` the ordinal `δ₀` is a Woodin cardinal, and the set is universally Baire in the extension `V_μ[G]`. So the
theorem of Steel and Woodin, applied in `V_μ[G]`, gives countably many measures of `V` on one cardinal
`κ > δ` that define the set. By `Generic.se_isUB_of_code`, the set is universally Baire in `V[G]`.

* `se_isCM_push`, `se_cc_push`, `se_isCode_push`: complete ultrafilters, countable completeness and codes by
  measures pass from a full inner model to the universe.
* `se_exists_restrict`: every generic extension is given by a partial order that is a subset of `P × P`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

/-! ### Full inner models -/

section Full

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V] {e : EndEmb A V}

/-- A family of elements of a set of a full inner model, with an index set in the inner model, is in the
inner model. -/
theorem se_exists_family (he : e.Full) {I Y : A} {F : V} (hF : ∀ i, i ∈ e I → app F i ∈ e Y) :
    ∃ F₀ : A, ∀ i, i ∈ I → app F₀ i ∈ Y ∧ e (app F₀ i) = app F (e i) := by
  obtain ⟨F₀, h1⟩ := he (prod I Y) (lam (e I) (app F)) fun z hz => by
    obtain ⟨i, hi, rfl⟩ := (mem_lam (by prove_def)).1 hz
    rw [e.map_prod]
    exact opair_mem_prod.2 ⟨hi, hF i hi⟩
  have h2 : ∀ i, i ∈ I → e (app F₀ i) = app F (e i) := fun i hi => by
    rw [e.map_app, ← h1, app_lam (e.mem_iff.2 hi)]
  exact ⟨F₀, fun i hi => ⟨by rw [← e.mem_iff, h2 i hi]; exact hF _ (e.mem_iff.2 hi), h2 i hi⟩⟩

/-- Complete ultrafilters of a full inner model are complete ultrafilters in the universe. -/
theorem se_isCM_push (he : e.Full) {κ Z U : A} (hκ : IsOrd κ) (h : IsCM κ Z U) :
    IsCM (e κ) (e Z) (e U) where
  sub C hC := by
    obtain ⟨C, hC', rfl⟩ := e.mem_map.1 hC
    exact e.subset_iff.2 (h.sub _ hC')
  up C D hC hCD hD := by
    obtain ⟨C, hC', rfl⟩ := e.mem_map.1 hC
    obtain ⟨D, rfl⟩ := he _ _ hD
    exact e.mem_iff.2 (h.up _ _ hC' (e.subset_iff.1 hCD) (e.subset_iff.1 hD))
  inter I F hI hF := by
    rw [← he.map_Vs hκ] at hI
    obtain ⟨I, hI', rfl⟩ := e.mem_map.1 hI
    obtain ⟨F₀, h1⟩ := se_exists_family he hF
    have h2 := e.mem_iff.2 (h.inter I F₀ hI' fun i hi => (h1 i hi).1)
    rwa [e.map_sep (P' := fun y => ∀ i, i ∈ e I → y ∈ app F i) fun y _ => by
      rw [e.forall_mem]
      exact forall₂_congr fun i hi => by rw [← (h1 i hi).2, e.mem_iff] ] at h2
  union I F hI hF hU := by
    rw [← he.map_Vs hκ] at hI
    obtain ⟨I, hI', rfl⟩ := e.mem_map.1 hI
    obtain ⟨F₀, h1⟩ := se_exists_family he (Y := power Z) (F := F) fun i hi => by
      obtain ⟨x, hx⟩ := he _ _ (hF i hi)
      rw [hx, e.mem_iff, mem_power, ← e.subset_iff, ← hx]
      exact hF i hi
    obtain ⟨i, hi, h2⟩ := h.union I F₀ hI' (fun i hi => mem_power.1 (h1 i hi).1) (by
      rw [← e.mem_iff, e.map_sep (P' := fun y => ∃ i, i ∈ e I ∧ y ∈ app F i) fun y _ => by
        rw [e.exists_mem]
        exact exists_congr fun i => and_congr_right fun hi => by rw [← (h1 i hi).2, e.mem_iff] ]
      exact hU)
    exact ⟨e i, e.mem_iff.2 hi, by rw [← (h1 i hi).2]; exact e.mem_iff.2 h2⟩

/-- Countable completeness of a sequence passes from a full inner model to the universe. -/
theorem se_cc_push (he : e.Full) {h : A} (hc : CC h) : CC (e h) := fun B hB => by
  obtain ⟨B₀, h1⟩ := se_exists_family he (I := omega) (Y := bigU omega (app h)) (F := B) fun n hn => by
    obtain ⟨n, hn', rfl⟩ := e.mem_map.1 hn
    have h1 := hB _ (e.mem_omega_iff.2 hn')
    rw [← e.map_app] at h1
    obtain ⟨b, hb, h2⟩ := e.mem_map.1 h1
    rw [h2, e.mem_iff]
    exact (mem_bigU (by prove_def)).2 ⟨n, hn', hb⟩
  obtain ⟨t, ht, m, hm, h2⟩ := hc B₀ fun n hn => by
    rw [← e.mem_iff, (h1 n hn).2, e.map_app]
    exact hB _ (e.mem_omega_iff.2 hn)
  refine ⟨e t, by rw [← e.map_omega]; exact e.isFn_iff.2 ht, e m, e.mem_omega_iff.2 hm, fun n hn hmn => ?_⟩
  obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
  rw [← (h1 n hn').2, ← e.map_rst, e.mem_iff]
  exact h2 n hn' (e.subset_iff.1 hmn)

/-- A set of reals of a full inner model is universally Baire there, if its image has the property of Baire
through the continuous functions of the inner model. -/
theorem se_isUB_of_push (he : e.Full) {a : A} (ha : a ⊆ Rl A)
    (h : ∀ γ : A, IsLim γ → UBBelow (e γ) (e a)) : IsUB a := by
  obtain ⟨β, hβ, h1⟩ := exists_ubBelow ha
  refine h1 ?_
  obtain ⟨γ, hγ, h2, -⟩ := exists_add_omega (hβ.union (isOrd_omega (V := A)))
  have h3 : ∀ {x : A}, IsOrd x → x ⊆ β ∪ omega → x ∈ γ := fun hx h4 => hx.mem_of_subset_of_mem hγ.1 h4 h2
  have hω : omega ∈ γ := h3 isOrd_omega fun z hz => mem_union.2 (.inr hz)
  have hβγ : β ∈ γ := h3 hβ fun z hz => mem_union.2 (.inl hz)
  have h5 := (ubIn_iff (e.isLim_iff.2 hγ) (by rw [← e.map_omega]; exact e.mem_iff.2 hω)).2 (h γ hγ)
  rw [← he.map_Vs hγ.1, ← e.map_omega] at h5
  have h6 : UBForm.UBIn (Vs γ) omega a :=
    (UBForm.d0_ubIn.endEmb e ![Vs γ, omega, a]).1 h5
  have h7 := (ubIn_iff hγ hω).1 h6
  have h8 := Vs_mono hβ hγ.1 (hγ.1.1 _ hβγ)
  exact fun X τ f hX hτ hf => h7 X τ f (h8 _ hX) (h8 _ hτ) (h8 _ hf)

/-- Codes by measures pass from the extension of a full inner model to the extension of the universe. -/
theorem se_isCode_push {A V : Type u} [L.Structure A] [L.Structure V] [IsZFC A] [IsZFC V] {e : EndEmb A V}
    (he : e.Full) {ℙ : ForcingNotion A} (K : Generic (e.mapF ℙ)) {E : EndEmb (K.pull e).Ext K.Ext}
    (hE : ∀ x, E ((K.pull e).chkEmb x) = K.chkEmb (e x)) {κ : A} (hκ : IsOrd κ) {σ D X : (K.pull e).Ext}
    (h : Se_IsCode (K.pull e) κ σ D X) : Se_IsCode K (e κ) (E σ) (E D) (E X) := by
  have hF : E.Full := se_full_pull he K hE
  have hσ : IsFunc (E σ) omega (K.chkEmb (e (cms κ (Vs κ)))) := by
    rw [← hE, ← E.map_omega]
    exact E.isFunc_iff.2 h.func
  refine ⟨hσ.isFn.isFunc fun n hn => ?_, ?_, ?_, fun x hx => ?_⟩
  · refine K.chkEmb.subset_iff.2 (fun U hU => ?_) _ (hσ.app_mem hn)
    obtain ⟨U, hU', rfl⟩ := e.mem_map.1 hU
    rw [mem_cms, ← he.map_Vs hκ]
    exact se_isCM_push he hκ (mem_cms.1 hU')
  · have h1 := E.subset_iff.2 h.sub
    rwa [E.map_prod, E.map_fins, E.map_prod, E.map_omega] at h1
  · rw [← hF.map_Rl]
    exact E.subset_iff.2 h.subR
  · obtain ⟨x, hx', rfl⟩ := hF.exists_real hx
    rw [E.mem_iff, h.mem_iff x hx']
    constructor
    · rintro ⟨f, hf, h1, h2⟩
      refine ⟨E f, E.isReal_iff.2 hf, (se_cc_push hF h1).congr fun n hn => ?_, fun n hn => ?_⟩
      · obtain ⟨n, hn', rfl⟩ := E.exists_omega hn
        rw [← E.map_app, app_lam hn', app_lam hn, E.map_app, E.map_app]
      · obtain ⟨n, hn', rfl⟩ := E.exists_omega hn
        rw [← E.map_app, ← E.map_rst, ← E.map_opair, E.mem_iff]
        exact h2 n hn'
    · rintro ⟨f, hf, h1, h2⟩
      obtain ⟨f, hf', rfl⟩ := hF.exists_real hf
      refine ⟨f, hf', hF.cc (h1.congr fun n hn => ?_), fun n hn => ?_⟩
      · obtain ⟨n, hn', rfl⟩ := E.exists_omega hn
        rw [← E.map_app (f := lam _ _), app_lam hn', app_lam hn, E.map_app, E.map_app]
      · have h3 := h2 (E n) (E.mem_omega_iff.2 hn)
        rwa [← E.map_app, ← E.map_rst, ← E.map_opair, E.mem_iff] at h3

end Full

/-! ### Partial orders that are subsets of the square of their domain -/

section Restrict

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ : ForcingNotion V}

omit [Countable V] in
/-- Every generic extension is the extension by a partial order that is a subset of `P × P`. -/
theorem se_exists_restrict (G : Generic ℙ) : ∃ ℙ' : ForcingNotion V, ℙ'.P = ℙ.P ∧ ℙ'.R ⊆ prod ℙ.P ℙ.P ∧
    ∃ G' : Generic ℙ', ∃ f : G'.Ext ≃[L] G.Ext, ∀ x, f (G'.chkEmb x) = G.chkEmb x := by
  have hle : ∀ p q, Le ℙ.P (ℙ.R ∩ prod ℙ.P ℙ.P) p q ↔ Le ℙ.P ℙ.R p q := fun p q => by
    unfold Le
    rw [mem_inter, opair_mem_prod]
    tauto
  have hP : IsPoset ℙ.P (ℙ.R ∩ prod ℙ.P ℙ.P) :=
    ⟨ℙ.isPoset.1, fun p hp => (hle p p).2 (ℙ.isPoset.2.1 p hp), fun p q r h h' =>
      (hle p r).2 (ℙ.isPoset.2.2 p q r ((hle p q).1 h) ((hle q r).1 h'))⟩
  let ℙ' : ForcingNotion V := ⟨ℙ.P, ℙ.R ∩ prod ℙ.P ℙ.P, hP⟩
  let G' : Generic ℙ' := {
    carrier := G.carrier
    mem_P := G.mem_P
    up := fun h h' => G.up h ((hle _ _).1 h')
    dir := fun h h' => let ⟨r, hr, h1, h2⟩ := G.dir h h'; ⟨r, hr, (hle _ _).2 h1, (hle _ _).2 h2⟩
    meets := fun D hD => G.meets D fun p hp => let ⟨d, hd, h⟩ := hD p hp; ⟨d, hd, (hle _ _).1 h⟩ }
  obtain ⟨f, hf⟩ := IsGenExt.exists_equiv (G := G') (W := G.Ext) (i := G.chkEmb) G.isGenExt
  exact ⟨ℙ', rfl, fun x hx => (mem_inter.1 hx).2, G', f, hf⟩

end Restrict

/-! ### The theorem -/

section Below

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ γ : V} {ℙ : ForcingNotion V}

omit [Countable V] in
/-- If `V_{δ+1}` is countable in `V[G]` and `δ` is inaccessible, then the forcing notion is not in `V_δ`. -/
theorem se_mem_of_countable (G : Generic ℙ) (hδ : IsInacc δ) (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega)
    (hγ : IsOrd γ) (hℙ : ℙ.P ∈ Vs γ) : δ ∈ γ := by
  have hδO := hδ.1.1.1
  refine (hδO.mem_or_subset hγ).resolve_right fun h => ?_
  have h1 := G.isInacc_chk hδ (Vs_mono hγ hδO h _ hℙ)
  refine h1.1.isCard.2 omega h1.2.1 ((leC_of_subset (G.chkEmb.subset_iff.2 fun α hα => ?_)).trans hG)
  exact (SetModel.mem_Vs hδO.succ).2 (by rw [rk_ord (hδO.mem hα)]; exact mem_succ.2 (.inl hα))

/-- The theorem for a partial order in `V_γ`. -/
theorem se_isUB_of_ubBelow' (G : Generic ℙ) (hδ : IsSupercompact δ) (hW : ManyWoodin V) (hγ : IsLim γ)
    (hγW : ∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ α ∈ κ ∧ IsWoodin κ) (hδγ : δ ∈ γ) (hP : ℙ.P ∈ Vs γ) (hR : ℙ.R ∈ Vs γ)
    {A : G.Ext} (hA : A ⊆ Rl G.Ext) (hB : UBBelow (G.chkEmb γ) A) : IsUB A := by
  obtain ⟨α, hα, h1⟩ := exists_common_stage hγ ![δ, ℙ.P, ℙ.R]
    (Fin.forall_fin_succ.2 ⟨ord_mem_Vs hγ hδγ, Fin.forall_fin_succ.2 ⟨hP, Fin.forall_fin_succ.2
      ⟨hR, fun i => i.elim0⟩⟩⟩)
  obtain ⟨δ₀, hδ₀γ, hαδ₀, hδ₀⟩ := hγW α hα
  obtain ⟨μ, hμγ, hδ₀μ, hμ⟩ := hγW δ₀ hδ₀γ
  have hμl : IsLim μ := hμ.1.1.1
  have hδ₀O : IsOrd δ₀ := hμl.1.mem hδ₀μ
  have h2 : ∀ {x}, x ∈ Vs α → x ∈ Vs δ₀ := fun hx => Vs_mono (hδ₀O.mem hαδ₀) hδ₀O (hδ₀O.1 _ hαδ₀) _ hx
  have h3 : ∀ {x}, x ∈ Vs δ₀ → x ∈ Vs μ := fun hx => Vs_mono hδ₀O hμl.1 (hμl.1.1 _ hδ₀μ) _ hx
  have hδV : δ ∈ Vs δ₀ := h2 (h1 0)
  have hPV : ℙ.P ∈ Vs δ₀ := h2 (h1 1)
  have hRV : ℙ.R ∈ Vs δ₀ := h2 (h1 2)
  have hδδ₀ : δ ∈ δ₀ := by
    have h4 := (SetModel.mem_Vs hδ₀O).1 hδV
    rwa [rk_ord hδ.1] at h4
  clear h1
  -- the model `V_μ`
  have hZ : IsZFC (setSub (Vs μ)) := hμ.1.isZFC_Vs
  let e : EndEmb (setSub (Vs μ)) V := setEmb (isTrans_Vs hμl.1)
  have he : e.Full := full_setEmb_Vs hμl
  obtain ⟨ℙ₀, rfl⟩ : ∃ ℙ₀ : ForcingNotion (setSub (Vs μ)), e.mapF ℙ₀ = ℙ :=
    ⟨⟨⟨ℙ.P, h3 hPV⟩, ⟨ℙ.R, h3 hRV⟩, e.isPoset_iff.1 ℙ.isPoset⟩, rfl⟩
  obtain ⟨E, hE⟩ := G.exists_pullEmb e
  have hF : E.Full := se_full_pull he G hE
  -- the set is universally Baire in `V_μ[G]`
  obtain ⟨a, rfl⟩ := hF (Rl (G.pull e).Ext) A (by rw [hF.map_Rl]; exact hA)
  have ha : a ⊆ Rl (G.pull e).Ext := by rwa [← hF.map_Rl, E.subset_iff] at hA
  have haU : IsUB a := se_isUB_of_push hF ha fun β hβ => by
    obtain ⟨β, rfl⟩ := (G.pull e).exists_eq_chk_of_isOrd hβ.1
    have h4 : e β ∈ γ := by
      have h5 : IsOrd (e β) := e.isOrd_iff.2 ((G.pull e).chkEmb.isOrd_iff.1 hβ.1)
      have h6 := (SetModel.mem_Vs hμl.1).1 β.property
      exact hγ.1.trans (by rwa [← rk_ord h5]) hμγ
    have h5 := Vs_mono (G.chkEmb.isOrd_iff.2 (hγ.1.mem h4)) (G.chkEmb.isOrd_iff.2 hγ.1)
      (G.chkEmb.subset_iff.2 (hγ.1.1 _ h4))
    rw [hE]
    exact fun X τ f hX hτ hf => hB X τ f (h5 _ hX) (h5 _ hτ) (h5 _ hf)
  -- measures of `V_μ` for the set
  let δ₁ : setSub (Vs μ) := ⟨δ₀, ord_mem_Vs hμl hδ₀μ⟩
  let δ' : setSub (Vs μ) := ⟨δ, h3 hδV⟩
  have h4 : ∀ {x : setSub (Vs μ)}, e x ∈ Vs δ₀ → x ∈ Vs δ₁ := fun {x} hx => by
    rw [← e.mem_iff, he.map_Vs (e.isOrd_iff.1 (show IsOrd (e δ₁) from hδ₀O))]
    exact hx
  have hδ₁ : IsWoodin δ₁ := se_isWoodin_of_full he hδ₀
  obtain ⟨κ, hκ, hPκ, hκl, h5⟩ := (G.pull e).exists_measures hδ₁.hasStrongEmb (h4 hPV) (h4 hRV) haU
    (α := δ') (e.mem_iff.1 hδδ₀)
  rcases h5 with h5 | ⟨σ, D, h6, h7, h8⟩
  · obtain rfl : a = ∅ := ext fun x => by simp [h5 x]
    rw [E.map_empty]
    exact isUB_empty
  · have hc : Se_IsCode (G.pull e) κ σ D a := ⟨h6, h7, ha, h8⟩
    refine G.se_isUB_of_code hδ hW (e.isLim_iff.2 hκl) (e.mem_iff.2 hκ) ?_ (se_isCode_push he G hE hκl.1 hc)
    rw [← he.map_Vs hκl.1]
    exact e.mem_iff.2 hPκ

/-- **The universally Baire sets of `V_γ[G]`.** Let `δ` be supercompact, let there be a proper class of Woodin
cardinals, and let `V_{δ+1}` be countable in `V[G]`. Let `γ` be a limit of Woodin cardinals with `ℙ ∈ V_γ`. The
sets of reals that are universally Baire in `V_γ[G]` are the universally Baire sets of `V[G]`.

The proof takes measures for the set in `V_μ[G]`, where `μ < γ` is inaccessible above a Woodin cardinal, and
applies Magidor's reflection of the supercompact cardinal `δ` to these measures. -/
theorem se_ubBelow_iff_isUB (G : Generic ℙ) (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) (hγ : IsLim γ)
    (hγW : ∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ α ∈ κ ∧ IsWoodin κ) (hℙ : ℙ.P ∈ Vs γ) (A : G.Ext) :
    A ⊆ Rl G.Ext ∧ UBBelow (G.chkEmb γ) A ↔ IsUB A := by
  refine ⟨fun ⟨hA, hB⟩ => ?_, fun h => ⟨h.1, fun X τ f _ _ _ => h.2 X τ f⟩⟩
  have hδγ := se_mem_of_countable G hδ.isInacc hG hγ.1 hℙ
  obtain ⟨ℙ', h1, h2, G', f, hf⟩ := se_exists_restrict G
  let i : G'.Ext ↪ₑ[L] G.Ext := f.toElementaryEmbedding
  obtain ⟨A, rfl⟩ : ∃ a, i a = A := f.surjective A
  have h3 : ℙ'.R ∈ Vs γ := isTrans_mem_Vs hγ h2 (prod_mem_Vs hγ hℙ hℙ)
  have h4 : A ⊆ Rl G'.Ext ∧ UBBelow (G'.chkEmb γ) A :=
    (UP.map_iff (P := fun A c => c 1 ⊆ Rl A ∧ UBBelow (c 0) (c 1)) (by unfold UBBelow; prove_up) i
      ![G'.chkEmb γ, A]).1 ⟨hA, by
        change UBBelow (i (G'.chkEmb γ)) (i A)
        rwa [show i (G'.chkEmb γ) = G.chkEmb γ from hf γ]⟩
  exact (UP.isUB₁.map_iff i ![A]).2 (se_isUB_of_ubBelow' G' hδ hW hγ hγW hδγ (h1 ▸ hℙ) h3 h4.1 h4.2)

end Below

end Woodin2019
