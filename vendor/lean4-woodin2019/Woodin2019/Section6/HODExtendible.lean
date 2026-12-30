module

public import Woodin2019.Section3.HODHypothesis
public import Woodin2019.Section6.Genericity
public import SetModel.StationaryTower.HullPair

/-!
# HOD and an extendible cardinal: embeddings `π : V_{Λ+1} → V_{π(Λ)+1}` with an inaccessible `Λ`

Let `δ` be an extendible cardinal. The proofs of Theorems 6.33 and 6.34 use an embedding
`π : V_{λ+1} → V_{π(λ)+1}` with `V_λ ≺_{Σ₃} V` (`Woodin2019.Section6.HODReflectionEmbedding`). This file has
the general lemmas on such embeddings, and variants of the two arguments with an inaccessible cardinal `Λ` in
place of `λ`. Then `V_Λ` is a model of ZFC, and the class HOD of this model is used.

* `EndEmb.Full.lc_isDefAt_iff`, `EndEmb.Full.lc_hD`: ordinal definability in a submodel that contains
  the subsets of its elements, such as `V_Λ` for an inaccessible cardinal `Λ`. The elements of HOD in
  the sense of the submodel belong to HOD.
* `EndEmb.Full.lc_isStationary_iff`, `EndEmb.Full.lc_isStatPart_iff`: stationary sets and partitions
  into stationary sets in such a submodel.
* `EndEmb.Full.lc_isOmegaStronglyMeasurable`: a cardinal that is `ω`-strongly measurable in HOD is so in
  the sense of the submodel.
* `lc_exists_isInacc_of_isExtendible`: inaccessible cardinals above an extendible cardinal.
* `IsLimEmb π δ Λ`: an elementary embedding `π : V_{Λ+1} → V_{π(Λ)+1}` with critical point `δ`, where `Λ` is
  a limit ordinal and `ω < δ < Λ < π(δ)`. It is continuous at the ordinals of cofinality `ω`
  (`IsLimEmb.isCofCont`).
* `IsRankEmb π δ Λ`: such an embedding, where `Λ` is an inaccessible cardinal.
* `lc_exists_isRankEmb`: these embeddings exist, and HOD in the sense of `V_Λ` contains a given part
  `V_ε ∩ HOD` of HOD.
* `IsRankEmb.exists_image_hD`: the set `π[ρ]` belongs to HOD in the sense of `V_{π(Λ)}`.
* `lc_exists_measure_hD`: under the HOD Hypothesis there are normal fine ultrafilters `U` on
  `P_δ(l)` with `P_δ(l) ∩ HOD ∈ U` and `U ∩ HOD ∈ HOD`.
* `lc_hodHypothesis_of_not`: if some regular cardinal `κ ≥ δ` is not `ω`-strongly measurable in HOD,
  then the HOD Hypothesis holds.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open SetModel

namespace Woodin2019

universe u

/-! ### Ordinal definability in a full submodel -/

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {e : EndEmb W U}

theorem _root_.SetModel.EndEmb.lc_map_hfe (e : EndEmb W U) {n : W} (hn : n ∈ (omega : W)) :
    e (hfe n) = hfe (e n) := by
  have h1 : ∀ {n : W}, n ∈ (omega : W) → app (e (lam omega hfe)) (e n) = e (hfe n) := fun hn => by
    rw [← EndEmb.map_app, app_lam hn]
  have key : ∀ u : U, u ∈ (omega : U) → app (e (lam omega hfe)) u = hfe u := fun u hu => by
    refine IsOrd.induction (P := fun u => u ∈ (omega : U) → app (e (lam omega hfe)) u = hfe u)
      (fun u _ ih hu => ?_) (isOrd_of_mem_omega hu) (by prove_def) hu
    obtain ⟨n, hn, rfl⟩ := e.mem_map.1 (e.map_omega.symm ▸ hu)
    by_cases h0 : n = ∅
    · rw [h1 hn, h0, e.map_empty, hfe_empty, hfe_empty, e.map_empty]
    · obtain ⟨m, k, hm, hk, rfl⟩ := exists_pr hn h0
      obtain ⟨h2, h3⟩ := mem_pr hm hk
      have h4 : ∀ {x : W}, x ∈ (omega : W) → e x ∈ (omega : U) := fun hx => by
        rw [← e.map_omega]; exact e.mem_iff.2 hx
      rw [h1 hn, hfe_pr hm hk, e.map_pr, hfe_pr (h4 hm) (h4 hk), ← ih _ (e.map_pr m k ▸ e.mem_iff.2 h2)
        (h4 hm), ← ih _ (e.map_pr m k ▸ e.mem_iff.2 h3) (h4 hk), h1 hm, h1 hk]
      simp
  rw [← h1 hn, key _ (by rw [← e.map_omega]; exact e.mem_iff.2 hn)]

/-- Definability in `V_α` is absolute for a submodel that contains the subsets of its elements. -/
theorem _root_.SetModel.EndEmb.Full.lc_isDefAt_iff (he : e.Full) {α β n P z : W} (hα : IsOrd α)
    (hn : n ∈ (omega : W)) : IsDefAt (e α) (e β) (e n) (e P) (e z) ↔ IsDefAt α β n P z := by
  unfold IsDefAt
  rw [← he.map_Vs hα, ← e.lc_map_hfe hn, ← e.map_Sat, e.forall_mem, e.mem_iff, e.mem_iff, e.mem_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun y _ => ?_
  have h : sq ![e P, e β, e y] = e (sq ![P, β, y]) := by
    change snoc (snoc (snoc ∅ (e P)) (e β)) (e y) = e (snoc (snoc (snoc ∅ P) β) y)
    rw [e.map_snoc, e.map_snoc, e.map_snoc, e.map_empty]
  rw [h, e.mem_iff, e.inj.eq_iff]

theorem _root_.SetModel.EndEmb.Full.lc_isOD (he : e.Full) {P z : W} (h : IsOD P z) :
    IsOD (e P) (e z) := by
  obtain ⟨α, β, n, hα, hβ, hn, h⟩ := h
  exact ⟨e α, e β, e n, e.isOrd_iff.2 hα, e.isOrd_iff.2 hβ, by rw [← e.map_omega]; exact e.mem_iff.2 hn,
    (he.lc_isDefAt_iff hα hn).2 h⟩

/-- The elements of HOD in the sense of a submodel that contains the subsets of its elements belong to
HOD. -/
theorem _root_.SetModel.EndEmb.Full.lc_hD (he : e.Full) {P z : W} (h : HD P z) : HD (e P) (e z) := by
  unfold HD
  rw [← e.map_upair, ← e.map_tc, e.forall_mem]
  exact fun u hu => he.lc_isOD (h u hu)

theorem _root_.SetModel.EndEmb.lc_isClub_iff (e : EndEmb W U) {C κ : W} :
    IsClubIn (e C) (e κ) ↔ IsClubIn C κ := by
  unfold IsClubIn
  rw [e.subset_iff, e.forall_mem, e.forall_mem]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun α => imp_congr_right fun _ => ?_
    exact (e.exists_mem (P := fun β => e α ∈ β)).trans (exists_congr fun β => by rw [e.mem_iff])
  · refine forall_congr' fun α => imp_congr_right fun _ => ?_
    rw [← e.map_empty, e.mem_iff, e.mem_iff, e.forall_mem]
    refine imp_congr_right fun _ => imp_congr_left (forall_congr' fun β =>
      imp_congr_right fun _ => ?_)
    exact (e.exists_mem (P := fun η => η ∈ e α ∧ e β ∈ η)).trans
      (exists_congr fun η => by rw [e.mem_iff, e.mem_iff])

/-- Stationarity is absolute for a submodel that contains the subsets of its elements. -/
theorem _root_.SetModel.EndEmb.Full.lc_isStationary_iff (he : e.Full) {S κ : W} :
    IsStationary (e S) (e κ) ↔ IsStationary S κ := by
  constructor
  · intro h C hC
    obtain ⟨α, h1, h2⟩ := h (e C) (e.lc_isClub_iff.2 hC)
    obtain ⟨α, h1', rfl⟩ := e.mem_map.1 h1
    exact ⟨α, h1', e.mem_iff.1 h2⟩
  · intro h C hC
    obtain ⟨C, rfl⟩ := he κ C hC.1
    obtain ⟨α, h1, h2⟩ := h C (e.lc_isClub_iff.1 hC)
    exact ⟨e α, e.mem_iff.2 h1, e.mem_iff.2 h2⟩

theorem _root_.SetModel.EndEmb.Full.lc_map_cofOmega (he : e.Full) {κ : W} :
    e (cofOmega κ) = cofOmega (e κ) := by
  refine e.eq_of fun u => ⟨fun hu => ?_, ?_⟩
  · obtain ⟨h1, h2, a, ⟨g, hg⟩, h3, h4⟩ := mem_cofOmega.1 hu
    obtain ⟨α, hα, rfl⟩ := e.mem_map.1 h1
    obtain ⟨a, rfl⟩ := he α a h3
    rw [← e.map_omega] at hg
    obtain ⟨g, hg', rfl⟩ := he.exists_func hg.1
    refine ⟨α, mem_cofOmega.2 ⟨hα, ?_, a, ⟨g, e.isInj_iff.1 hg⟩, e.subset_iff.1 h3, fun β hβ => ?_⟩, rfl⟩
    · rwa [← e.map_empty, e.mem_iff] at h2
    · obtain ⟨η, hη, h5⟩ := h4 (e β) (e.mem_iff.2 hβ)
      obtain ⟨η, hη', rfl⟩ := e.mem_map.1 hη
      exact ⟨η, hη', e.mem_iff.1 h5⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨h1, h2, a, ⟨g, hg⟩, h3, h4⟩ := mem_cofOmega.1 hα
    refine mem_cofOmega.2 ⟨e.mem_iff.2 h1, ?_, e a, ⟨e g, ?_⟩, e.subset_iff.2 h3,
      e.forall_mem.2 fun β hβ => ?_⟩
    · rw [← e.map_empty]; exact e.mem_iff.2 h2
    · rw [← e.map_omega]; exact e.isInj_iff.2 hg
    · obtain ⟨η, hη, h5⟩ := h4 β hβ
      exact ⟨e η, e.mem_iff.2 hη, e.mem_iff.2 h5⟩

/-- Partitions into stationary sets are absolute for a submodel that contains the subsets of its
elements. -/
theorem _root_.SetModel.EndEmb.Full.lc_isStatPart_iff (he : e.Full) {T ρ κ S : W} :
    IsStatPart (e T) (e ρ) (e κ) (e S) ↔ IsStatPart T ρ κ S := by
  rw [isStatPart_iff, isStatPart_iff, e.isFn_iff, e.forall_mem, e.forall_mem, e.forall_mem]
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact forall₂_congr fun α _ => by rw [← e.map_app, e.subset_iff]
  · exact forall₂_congr fun α _ => by rw [← e.map_app, he.lc_isStationary_iff]
  · constructor
    · intro h α β hα hβ hne
      have h1 := h (e α) (e β) (e.mem_iff.2 hα) (e.mem_iff.2 hβ) fun h => hne (e.inj h)
      rwa [← e.map_app, ← e.map_app, ← e.map_inter, ← e.map_empty, e.inj.eq_iff] at h1
    · intro h α β hα hβ hne
      obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
      obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
      rw [← e.map_app, ← e.map_app, ← e.map_inter, ← e.map_empty, e.inj.eq_iff]
      exact h α β hα' hβ' fun h => hne (h ▸ rfl)
  · refine forall₂_congr fun x _ => ?_
    rw [e.exists_mem]
    exact exists_congr fun α => by rw [← e.map_app, e.mem_iff]

/-- Let `e` be the inclusion of a submodel that contains the subsets of its elements. If `e(κ)` is
`ω`-strongly measurable in HOD, then `κ` is `ω`-strongly measurable in HOD in the sense of the
submodel. -/
theorem _root_.SetModel.EndEmb.Full.lc_isOmegaStronglyMeasurable {W U : Type u} [L.Structure W]
    [L.Structure U] [IsZFC W] [IsZFC U] {e : EndEmb W U} (he : e.Full) {κ : W}
    (h : IsOmegaStronglyMeasurable (e κ)) : IsOmegaStronglyMeasurable κ := by
  obtain ⟨h1, h2, lam, hl, h0, h3, h4⟩ := h
  have hκ := he.isReg_iff.1 h1
  obtain ⟨lam, hl', rfl⟩ := e.mem_map.1 hl
  have hR : HD ∅ (sep (power lam) (HD ∅)) := .of_subset (IsOD.op₁ (F := fun _ x =>
    sep (power x) (HD ∅)) (by prove_up) (.ord (hκ.1.1.mem hl'))) fun x hx =>
      ((mem_sep (by prove_def)).1 hx).2
  have hRm : ∀ x, x ∈ sep (power lam) (HD ∅) ↔ x ⊆ lam ∧ HD ∅ x := fun x => by
    rw [mem_sep (by prove_def), mem_power]
  refine ⟨hκ, by rwa [← e.map_omega, e.mem_iff] at h2, lam, hl',
    by rwa [← e.map_empty, e.mem_iff] at h0, ?_, fun ⟨T, hT, hT'⟩ => h4 ⟨e T, ?_, ?_⟩⟩
  · generalize sep (power lam) (HD ∅) = R at hR hRm
    let R' : HM (∅ : W) := ⟨R, hR⟩
    let κ' : HM (∅ : W) := ⟨κ, .ord hκ.1.1⟩
    have htr : ∀ x y : W, HD ∅ x → y ∈ x → HD ∅ y := fun _ _ h h' => h.mem h'
    have hc : IsCard κ' := (isCardIn_iff htr κ').1 ⟨hκ.1.1, fun α hα ⟨g, _, hg⟩ =>
      hκ.isCard.2 α hα ⟨g, hg⟩⟩
    refine (sizeLtIn_iff htr R' κ').2 (hc.sizeLt_iff.2 fun ⟨g, hg⟩ => ?_)
    have h5 : IsInj (HM.emb ∅ g) (HM.emb ∅ κ') (HM.emb ∅ R') := (HM.emb ∅).isInj_iff.2 hg
    change IsInj (g : W) κ R at h5
    obtain ⟨α, hα, k, -, hk⟩ := h3
    have h9 : e κ ≼ᶜ e R := ⟨_, e.isInj_iff.2 h5⟩
    refine h1.isCard.2 α hα (h9.trans (LeC.trans (leC_of_subset fun x hx => ?_) ⟨k, hk⟩))
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    obtain ⟨h6, h7⟩ := (hRm x).1 hx'
    have h8 := he.lc_hD h7
    rw [e.map_empty] at h8
    exact (mem_sep (by prove_def)).2 ⟨mem_power.2 (e.subset_iff.2 h6), h8⟩
  · have h8 := he.lc_hD hT
    rwa [e.map_empty] at h8
  · rw [← he.lc_map_cofOmega, he.lc_isStatPart_iff]
    exact hT'

end Absolute

/-! ### Inaccessible cardinals above an extendible cardinal -/

section Inacc

/-- `κ` is an inaccessible cardinal, as far as the set `v` tells: the quantifiers over functions and
over subsets are bounded by `v`. -/
def InaccAt {V : Type u} [L.Structure V] [IsZF V] (v κ w : V) : Prop :=
  IsLim κ ∧ w ∈ κ ∧
    (∀ α, α ∈ κ → ∀ f, f ∈ v → IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α →
      ∃ z, z ∈ β ∧ z = app f ξ) ∧
    ∀ α, α ∈ κ → ∃ p, p ∈ v ∧ (∀ y, y ∈ v → (∀ z, z ∈ y → z ∈ α) → y ∈ p) ∧
      ∃ β, β ∈ κ ∧ ∃ f, f ∈ v ∧ IsFunc f p β ∧
        ∀ x, x ∈ p → ∀ y, y ∈ p → ∀ z, z ∈ β → z = app f x → z = app f y → x = y

theorem D0.inaccAt : D0 fun (A : ZModel.{u}) (c : Fin 3 → A) => InaccAt (c 0) (c 1) (c 2) := by
  have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i :=
    fun i => ⟨i, fun _ _ => rfl⟩
  refine .and (.isLim (v 1)) (.and (.mem (v 2) (v 1)) (.and ?_ ?_))
  · refine .ball (v 1) (.ball (v 0) (.imp (.isFunc (v 4) (v 3) (v 1)) (.bex (v 1) (.ball (v 3) ?_))))
    prove_d0
  · refine .ball (v 1) (.bex (v 0) (.and (.ball (v 0) (by prove_d0)) (.bex (v 1) (.bex (v 0)
      (.and (.isFunc (v 6) (v 4) (v 5)) (.ball (v 4) (.ball (v 4) (.ball (v 5) ?_))))))))
    prove_d0

variable {V : Type u} [L.Structure V]

theorem inaccAt_iff [IsZF V] {κ Λ : V} (hΛ : IsLim Λ) (hκ : κ ∈ Λ) :
    InaccAt (Vs Λ) κ omega ↔ IsInacc κ := by
  have hordV : ∀ {α : V}, α ∈ Λ → α ∈ Vs Λ := fun hα => ord_mem_Vs hΛ hα
  have hfV : ∀ {f a b : V}, a ∈ Vs Λ → b ∈ Vs Λ → IsFunc f a b → f ∈ Vs Λ := fun ha hb hf =>
    mem_Vs_of_subset hf.1 (prod_mem_Vs hΛ ha hb)
  have hpV : ∀ {α : V}, α ∈ κ → power α ∈ Vs Λ := fun hα =>
    power_mem_Vs hΛ (hordV (hΛ.1.trans hα hκ))
  unfold InaccAt IsInacc IsReg
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, fun α hα f hf => ?_⟩, h2, fun α hα => ?_⟩
    · obtain ⟨β, hβ, h⟩ := h3 α hα f (hfV (hordV (hΛ.1.trans hα hκ)) (hordV hκ) hf) hf
      exact ⟨β, hβ, fun ξ hξ => by obtain ⟨z, hz, rfl⟩ := h ξ hξ; exact hz⟩
    · obtain ⟨p, -, hp, β, hβ, f, -, hf, hf'⟩ := h4 α hα
      refine ⟨β, hβ, LeC.trans (leC_of_subset fun y hy => ?_) ⟨f, hf, fun x y hx hy h =>
        hf' x hx y hy _ (hf.app_mem hx) rfl h⟩⟩
      exact hp y (mem_Vs_of_subset (mem_power.1 hy) (hordV (hΛ.1.trans hα hκ))) (mem_power.1 hy)
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨h1, h2, fun α hα f _ hf => ?_, fun α hα => ?_⟩
    · obtain ⟨β, hβ, h⟩ := h3 α hα f hf
      exact ⟨β, hβ, fun ξ hξ => ⟨_, h ξ hξ, rfl⟩⟩
    · obtain ⟨β, hβ, f, hf, hf'⟩ := h4 α hα
      exact ⟨power α, hpV hα, fun y _ hy => mem_power.2 hy, β, hβ, f,
        hfV (hpV hα) (hordV (hΛ.1.trans hβ hκ)) hf, hf,
        fun x hx y hy z _ h h' => hf' x y hx hy (h.symm.trans h')⟩

/-- An ordinal above two given ordinals. -/
theorem lc_exists_ord₂ [IsZF V] {a b : V} (ha : IsOrd a) (hb : IsOrd b) :
    ∃ c, IsOrd c ∧ a ⊆ c ∧ b ⊆ c := by
  rcases ha.mem_or_subset hb with h | h
  · exact ⟨b, hb, hb.1 a h, Subset.refl b⟩
  · exact ⟨a, ha, Subset.refl a, h⟩

variable [IsZFC V] {δ : V}

/-- An extendible cardinal is inaccessible, and there are arbitrarily large inaccessible cardinals. -/
theorem lc_exists_isInacc_of_isExtendible (hδ : IsExtendible δ) {ε : V} (hε : IsOrd ε) :
    ∃ Λ : V, IsInacc Λ ∧ ε ∈ Λ := by
  have hδi : IsInacc δ := (lemma1_27 hδ).1.isInacc
  obtain ⟨-, hω, hext⟩ := hδ
  have hδO := hδi.1.1.1
  obtain ⟨a, ha, h1, h2⟩ := lc_exists_ord₂ hε hδO
  obtain ⟨Λ, hΛr, h3⟩ := exists_isReg_mem _ ha
  have hΛ := hΛr.1
  have hεΛ := hε.mem_of_subset_of_mem hΛ.1 h1 h3
  have hδΛ := hδO.mem_of_subset_of_mem hΛ.1 h2 h3
  obtain ⟨π, hπ, ⟨hfix, -⟩, hΛδ⟩ := hext Λ hΛ.1 hδΛ
  have h := hπ.setEmb
  have hL := lc_isLim_map hΛ h
  have hM := isTrans_Vs hΛ.1.succ
  have hN := isTrans_Vs hL.1.succ
  have hv : Vs Λ ∈ Vs (succ Λ) := Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))
  have hord : ∀ {β}, β ∈ succ Λ → β ∈ Vs (succ Λ) := fun {β} hβ =>
    (ord_mem_Vs_iff hΛ.1.succ (hΛ.1.succ.mem hβ)).2 hβ
  have hδΛ' : δ ∈ succ Λ := mem_succ.2 (.inl hδΛ)
  have h3 := (h.d0_iff hM hN D0.inaccAt ![Vs Λ, δ, omega] fun i => by
    fin_cases i <;> [exact hv; exact hord hδΛ'; exact hord (hΛ.1.succ.trans hω hδΛ')]).2
      ((inaccAt_iff hΛ hδΛ).2 hδi)
  change InaccAt (app π (Vs Λ)) (app π δ) (app π omega) at h3
  rw [lc_map_Vs hΛ h, hfix omega hω] at h3
  have h4 : app π δ ∈ app π Λ := (h.mem_iff_mem hM hN (hord hδΛ') (hord (mem_succ.2 (.inr rfl)))).2 hδΛ
  have h5 := (inaccAt_iff hL h4).1 h3
  exact ⟨_, h5, h5.1.1.1.trans hεΛ hΛδ⟩

end Inacc

/-! ### The image of an ordinal -/

/-- Let `λ` be a limit ordinal. The supremum of `p[λ]` has a closed cofinal subset whose elements of
cofinality `ω` belong to `p[λ]`. -/
theorem IsCofCont.lc_exists_club {V : Type u} [L.Structure V] [IsZFC V] {p : V → V} {lam : V}
    (hj : IsCofCont p lam) (hl : IsLim lam) : ∃ C, IsClubIn C (sUnion (repl lam p)) ∧
      ∀ x ν : V, x ∈ C → x ∈ cofOmega ν → ∃ ξ, ξ ∈ lam ∧ x = p ξ := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => p (f c) := fun hf =>
    hj.def_p.subst (t := fun _ => _) fun _ => hf
  have hs : ∀ ξ, ξ ∈ lam → p ξ ∈ sUnion (repl lam p) := fun ξ hξ => hj.mem_sup.2
    ⟨_, hl.2.2 ξ hξ, (hj.mem_iff _ _ hξ (hl.2.2 ξ hξ)).2 (mem_succ.2 (.inr rfl))⟩
  have hC : ∀ x, x ∈ sep (sUnion (repl lam p)) (fun x => (∃ ξ, ξ ∈ lam ∧ x = p ξ) ∨
      (∅ ∈ x ∧ ∀ β, β ∈ x → ∃ ξ, ξ ∈ lam ∧ p ξ ∈ x ∧ β ∈ p ξ)) ↔ x ∈ sUnion (repl lam p) ∧
      ((∃ ξ, ξ ∈ lam ∧ x = p ξ) ∨ (∅ ∈ x ∧ ∀ β, β ∈ x → ∃ ξ, ξ ∈ lam ∧ p ξ ∈ x ∧ β ∈ p ξ)) :=
    fun x => mem_sep (by prove_def)
  refine ⟨_, ⟨fun x hx => ((hC x).1 hx).1, fun α hα => ?_, fun α hα h0 h => ?_⟩, fun x ν hx hν => ?_⟩
  · obtain ⟨ξ, hξ, h3⟩ := hj.mem_sup.1 hα
    exact ⟨p ξ, (hC _).2 ⟨hs ξ hξ, .inl ⟨ξ, hξ, rfl⟩⟩, h3⟩
  · refine (hC α).2 ⟨hα, .inr ⟨h0, fun β hβ => ?_⟩⟩
    obtain ⟨η, hη, h3, h4⟩ := h β hβ
    rcases ((hC η).1 hη).2 with ⟨ξ, hξ, rfl⟩ | ⟨-, h5⟩
    · exact ⟨ξ, hξ, h3, h4⟩
    · obtain ⟨ξ, h6, h7, h8⟩ := h5 β h4
      exact ⟨ξ, h6, (hj.isOrd_sup.mem hα).trans h7 h3, h8⟩
  · obtain ⟨h1, h2 | ⟨-, h2⟩⟩ := (hC x).1 hx
    · exact h2
    · obtain ⟨ξ, hξ, h3⟩ := hj.exists_eq_map hl.1 h1 hν h2
      exact ⟨ξ, (mem_cofOmega.1 hξ).1, h3⟩

/-! ### The embeddings -/

section RankEmb

variable {V : Type u} [L.Structure V]

/-- `Λ` is a limit ordinal, and `π : V_{Λ+1} → V_{π(Λ)+1}` is an elementary embedding with critical point `δ`
and `ω < δ < Λ < π(δ)`. -/
structure IsLimEmb [IsZF V] (π δ Λ : V) : Prop where
  omega_mem : omega ∈ δ
  lim : IsLim Λ
  mem : δ ∈ Λ
  emb : SetEmb π (Vs (succ Λ)) (Vs (succ (app π Λ)))
  crit : IsCrit π δ
  lt : Λ ∈ app π δ

/-- `Λ` is an inaccessible cardinal, and `π : V_{Λ+1} → V_{π(Λ)+1}` is an elementary embedding with
critical point `δ` and `ω < δ < Λ < π(δ)`. -/
structure IsRankEmb [IsZF V] (π δ Λ : V) : Prop extends IsLimEmb π δ Λ where
  inacc : IsInacc Λ

variable [IsZFC V] {δ : V}

/-- The sets in `V_ε ∩ HOD` belong to HOD in the sense of `V_Λ`, if `Λ` is large enough. -/
theorem lc_exists_bound_hD {ε : V} (hε : IsOrd ε) : ∃ ξ : V, IsOrd ξ ∧
    ∀ Λ : V, IsLim Λ → ξ ∈ Λ → ∀ [IsZF (setSub (Vs Λ))], ∀ x : setSub (Vs Λ), (x : V) ∈ Vs ε →
      HD ∅ (x : V) → HD (∅ : setSub (Vs Λ)) x := by
  obtain ⟨a, -, ha⟩ := exists_fn (R := fun u α => IsOrd α ∧ (IsOD ∅ u →
    ∃ β n, IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n ∅ u)) (Vs ε) fun u _ => by
      by_cases h : IsOD ∅ u
      · obtain ⟨α, β, n, h1, h2, h3, h4⟩ := h
        exact ⟨α, h1, fun _ => ⟨β, n, h2, h3, h4⟩⟩
      · exact ⟨∅, isOrd_empty, fun h1 => (h h1).elim⟩
  have hξ : IsOrd (sUnion (repl (Vs ε) (app a))) := isOrd_sUnion fun x hx => by
    obtain ⟨u, hu, rfl⟩ := (mem_repl).1 hx
    exact (ha u hu).1
  refine ⟨_, hξ, fun Λ hΛ hξΛ _ x hx hxH u hu => ?_⟩
  let e := setEmb (isTrans_Vs hΛ.1)
  have he : e.Full := full_setEmb_Vs hΛ
  have hu' : (u : V) ∈ tc (upair (x : V) x) := by
    have h : e u ∈ e (tc (upair x x)) := e.mem_iff.2 hu
    rwa [e.map_tc, e.map_upair] at h
  have huε : (u : V) ∈ Vs ε := tc_subset (isTrans_Vs hε) (fun w hw => by
    rw [mem_upair, or_self] at hw; exact hw ▸ hx) _ hu'
  obtain ⟨hαO, h⟩ := ha _ huε
  obtain ⟨β, n, hβ, hn, h⟩ := h (hxH _ hu')
  have hαΛ : app a u ∈ Λ := hαO.mem_of_subset_of_mem hΛ.1 (fun z hz => (mem_sUnion).2
    ⟨_, (mem_repl).2 ⟨_, huε, rfl⟩, hz⟩) hξΛ
  have hVs := Vs_mem_Vs_of_mem hαΛ
  obtain ⟨n, hn', rfl⟩ := e.mem_map.1 (e.map_omega.symm ▸ hn)
  let α' : setSub (Vs Λ) := ⟨app a u, ord_mem_Vs hΛ hαΛ⟩
  let β' : setSub (Vs Λ) := ⟨β, isTrans_Vs hΛ.1 _ hVs _ h.2.2.1⟩
  have h' : IsDefAt (e α') (e β') (e n) (e ∅) (e u) := by rw [e.map_empty]; exact h
  have hα' : IsOrd α' := e.isOrd_iff.1 hαO
  exact ⟨α', β', n, hα', e.isOrd_iff.1 hβ, hn', (he.lc_isDefAt_iff hα' hn').1 h'⟩

/-- For an extendible cardinal `δ` and every ordinal `ε` there is an embedding
`π : V_{Λ+1} → V_{π(Λ)+1}` with critical point `δ` and `ε < Λ < π(δ)` such that the sets in
`V_ε ∩ HOD` belong to HOD in the sense of `V_Λ`. -/
theorem lc_exists_isRankEmb (hδ : IsExtendible δ) {ε : V} (hε : IsOrd ε) :
    ∃ π Λ : V, IsRankEmb π δ Λ ∧ ε ∈ Λ ∧ ∀ [IsZF (setSub (Vs Λ))], ∀ x : setSub (Vs Λ),
      (x : V) ∈ Vs ε → HD (∅ : V) (x : V) → HD (∅ : setSub (Vs Λ)) x := by
  obtain ⟨ξ, hξ, h⟩ := lc_exists_bound_hD hε
  have hδO := hδ.1.1.1
  obtain ⟨a, ha, h1, h2⟩ := lc_exists_ord₂ hε hδO
  obtain ⟨b, hb, h3, h4⟩ := lc_exists_ord₂ hξ ha
  obtain ⟨Λ, hΛ, h5⟩ := lc_exists_isInacc_of_isExtendible hδ hb
  have hΛO := hΛ.1.1.1
  have haΛ := ha.mem_of_subset_of_mem hΛO h4 h5
  have hδΛ := hδO.mem_of_subset_of_mem hΛO h2 haΛ
  obtain ⟨π, hπ, h6, h7⟩ := hδ.2.2 Λ hΛO hδΛ
  exact ⟨π, Λ, ⟨⟨hδ.2.1, hΛ.1.1, hδΛ, hπ.setEmb, h6, h7⟩, hΛ⟩, hε.mem_of_subset_of_mem hΛO h1 haΛ,
    h Λ hΛ.1.1 (hξ.mem_of_subset_of_mem hΛO h3 h5)⟩

namespace IsLimEmb

variable {π Λ : V} (h : IsLimEmb π δ Λ)

include h

theorem isLim_map : IsLim (app π Λ) := lc_isLim_map h.lim h.emb

/-- The restriction of `π` is an elementary embedding of the structure `V_Λ` in the structure
`V_{π(Λ)}`. -/
theorem exists_emb : ∃ f : setSub (Vs Λ) ↪ₑ[L] setSub (Vs (app π Λ)), ∀ x, (f x : V) = app π x := by
  have hΛ := h.lim
  have h1 := h.emb.restrict (isTrans_Vs hΛ.1.succ) (isTrans_Vs h.isLim_map.1.succ)
    (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl)) : Vs Λ ∈ Vs (succ Λ))
  rw [lc_map_Vs hΛ h.emb] at h1
  exact ⟨h1.emb, fun x => by rw [SetEmb.emb_coe, app_lam x.2]⟩

theorem mem_iff {x y : V} (hx : x ∈ Vs (succ Λ)) (hy : y ∈ Vs (succ Λ)) :
    app π x ∈ app π y ↔ x ∈ y :=
  h.emb.mem_iff_mem (isTrans_Vs h.lim.1.succ) (isTrans_Vs h.isLim_map.1.succ) hx hy

omit [IsZFC V] h in
theorem _root_.Woodin2019.lc_mem_Vs_succ [IsZF V] {Λ x : V} (hx : x ∈ Vs Λ) : x ∈ Vs (succ Λ) :=
  isTrans_Vs_of_any _ _ (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))) x hx

theorem map_mem {x : V} (hx : x ∈ Vs Λ) : app π x ∈ Vs (app π Λ) := by
  rw [← lc_map_Vs h.lim h.emb]
  exact (h.mem_iff (lc_mem_Vs_succ hx) (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl)))).2 hx

theorem isOrd_map {x : V} (hx : x ∈ Vs Λ) (hxO : IsOrd x) : IsOrd (app π x) :=
  h.emb.isOrd (isTrans_Vs h.lim.1.succ) (isTrans_Vs h.isLim_map.1.succ) (lc_mem_Vs_succ hx) hxO

theorem map_eq {α : V} (hα : α ∈ δ) : app π α = α := h.crit.1 α hα

/-- An embedding `π : V_{Λ+1} → V_{π(Λ)+1}` is continuous at the ordinals of cofinality `ω`. -/
theorem isCofCont {lam : V} (hl : lam ∈ Λ) : IsCofCont (app π) lam where
  def_p := by prove_def
  ord ξ hξ := by
    have hO := h.lim.1
    exact h.isOrd_map (ord_mem_Vs h.lim (hO.trans hξ hl)) (hO.mem (hO.trans hξ hl))
  mem_iff ξ η hξ hη := by
    have hO := h.lim.1
    exact h.mem_iff (lc_mem_Vs_succ (ord_mem_Vs h.lim (hO.trans hξ hl)))
      (lc_mem_Vs_succ (ord_mem_Vs h.lim (hO.trans hη hl)))
  cont ξ hξ γ hγ := by
    have hΛ := h.lim
    obtain ⟨h1, h0, a, ha, haξ, h2⟩ := mem_cofOmega.1 hξ
    obtain ⟨z, hz, -⟩ := h2 ∅ h0
    obtain ⟨g, hg, h3, h4⟩ := exists_enum_omega z ha
    have h5 : ∀ k, k ∈ (omega : V) → app g k ∈ ξ := fun k hk => haξ _ ((h3 k hk).elim id (· ▸ hz))
    have hξV := ord_mem_Vs hΛ (hΛ.1.trans h1 hl)
    have hωV : (omega : V) ∈ Vs Λ := ord_mem_Vs hΛ (hΛ.1.trans h.omega_mem h.mem)
    have hgV : g ∈ Vs Λ := mem_Vs_of_subset (hg.isFunc h5).1 (prod_mem_Vs hΛ hωV hξV)
    obtain ⟨k, hk, h6⟩ := (h.emb.d0_iff (isTrans_Vs hΛ.1.succ) (isTrans_Vs h.isLim_map.1.succ)
      (P := fun _ c => ∀ β, β ∈ c 0 → ∃ k, k ∈ c 1 ∧ β ∈ app (c 2) k) (by prove_d0) ![ξ, omega, g]
      fun i => by fin_cases i <;> [exact lc_mem_Vs_succ hξV; exact lc_mem_Vs_succ hωV;
        exact lc_mem_Vs_succ hgV]).2 (fun β hβ => by
          obtain ⟨η, hη, h6⟩ := h2 β hβ
          obtain ⟨k, hk, rfl⟩ := h4 η hη
          exact ⟨k, hk, h6⟩) γ hγ
    have hk : k ∈ app π omega := hk
    have h6 : γ ∈ app (app π g) k := h6
    rw [h.map_eq h.omega_mem] at hk
    have hkδ : k ∈ δ := (hΛ.1.mem h.mem).trans hk h.omega_mem
    have h7 := h.emb.app (isTrans_Vs hΛ.1.succ) (isTrans_Vs h.isLim_map.1.succ)
      (lc_mem_Vs_succ hgV) (lc_mem_Vs_succ (ord_mem_Vs hΛ (hΛ.1.trans hkδ h.mem)))
      (lc_mem_Vs_succ (isTrans_Vs hΛ.1 _ hξV _ (h5 k hk)))
    rw [h.map_eq hkδ] at h7
    exact ⟨_, h5 k hk, h7 ▸ h6⟩

end IsLimEmb

namespace IsRankEmb

variable {π Λ : V} (h : IsRankEmb π δ Λ)

include h

theorem isZFC : IsZFC (setSub (Vs Λ)) := h.inacc.isZFC_Vs

theorem isZFC_map : IsZFC (setSub (Vs (app π Λ))) := by
  have := h.isZFC
  obtain ⟨f, -⟩ := h.exists_emb
  have h1 : setSub (Vs (app π Λ)) ⊨ ZFC := (f.theory_model_iff ZFC).1 models_ZFC
  infer_instance

theorem map_cofOmega {κ : V} (hκ : κ ∈ Λ) : app π (cofOmega κ) = cofOmega (app π κ) := by
  have := h.isZFC
  have := h.isZFC_map
  have hΛ := h.inacc.1.1
  obtain ⟨f, hf⟩ := h.exists_emb
  let e := setEmb (isTrans_Vs hΛ.1)
  let e' := setEmb (isTrans_Vs h.isLim_map.1)
  have he : e.Full := full_setEmb_Vs hΛ
  have he' : e'.Full := full_setEmb_Vs h.isLim_map
  let κ' : setSub (Vs Λ) := ⟨κ, ord_mem_Vs hΛ hκ⟩
  have h1 : f (cofOmega κ') = cofOmega (f κ') :=
    UT.map_eq (f := fun _ c => cofOmega (c 0)) (by prove_up) f ![κ']
  have h2 := congrArg e' h1
  rw [he'.lc_map_cofOmega] at h2
  have h3 : ((cofOmega κ' : setSub (Vs Λ)) : V) = cofOmega κ := he.lc_map_cofOmega (κ := κ')
  change (f (cofOmega κ') : V) = cofOmega (f κ' : V) at h2
  rwa [hf, hf, h3] at h2

/-- The image of an ordinal, for an inaccessible cardinal `Λ`. Let `κ` be an uncountable
regular cardinal and let `⟨T_α | α < ρ⟩` be a partition of `{α < κ | cof(α) = ω}` into stationary sets
that belongs to HOD in the sense of `V_Λ`. Let `θ = sup π[κ]`. Then `π[ρ]` is the set of all
`α < π(ρ)` such that `π(T)_α` is stationary in `θ`, and so it belongs to HOD in the sense of
`V_{π(Λ)}`. -/
theorem exists_image_hD {κ ρ T : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hκΛ : κ ∈ Λ) (hρ : ρ ∈ Λ)
    (hTV : T ∈ Vs Λ) (hT : IsStatPart T ρ κ (cofOmega κ)) [IsZF (setSub (Vs Λ))]
    [IsZF (setSub (Vs (app π Λ)))] (hTH : HD (∅ : setSub (Vs Λ)) ⟨T, hTV⟩) :
    ∃ P : setSub (Vs (app π Λ)), HD ∅ P ∧ (P : V) = repl ρ (app π) := by
  have hΛ := h.inacc.1.1
  have hL := h.isLim_map
  obtain ⟨f, hf⟩ := h.exists_emb
  let e := setEmb (isTrans_Vs hΛ.1)
  let e' := setEmb (isTrans_Vs hL.1)
  have he : e.Full := full_setEmb_Vs hΛ
  have he' : e'.Full := full_setEmb_Vs hL
  let T' : setSub (Vs Λ) := ⟨T, hTV⟩
  let κ' : setSub (Vs Λ) := ⟨κ, ord_mem_Vs hΛ hκΛ⟩
  let ρ' : setSub (Vs Λ) := ⟨ρ, ord_mem_Vs hΛ hρ⟩
  have hρO : IsOrd ρ' := e.isOrd_iff.1 (hΛ.1.mem hρ)
  -- the partition `π(T)`
  have h1 : IsStatPart T' ρ' κ' (cofOmega κ') := he.lc_isStatPart_iff.1 (by
    rw [he.lc_map_cofOmega]; exact hT)
  have h2 : IsStatPart (f T') (f ρ') (f κ') (cofOmega (f κ')) :=
    (UP.map_iff (P := fun _ c => IsStatPart (c 0) (c 1) (c 2) (cofOmega (c 2))) (by prove_up) f
      ![T', ρ', κ']).2 h1
  have h3 : IsStatPart (app π T) (app π ρ) (app π κ) (cofOmega (app π κ)) := by
    have h4 := he'.lc_isStatPart_iff.2 h2
    rw [he'.lc_map_cofOmega] at h4
    simpa only [e', setEmb_apply, hf] using h4
  have hj := h.isCofCont hκΛ
  -- the supremum of `π[κ]`
  have hθL : sUnion (repl κ (app π)) ∈ Vs (app π Λ) := by
    refine mem_Vs_of_subset (fun z hz => ?_) (h.map_mem (ord_mem_Vs hΛ hκΛ))
    obtain ⟨ξ, hξ, h4⟩ := hj.mem_sup.1 hz
    have hξΛ := hΛ.1.trans hξ hκΛ
    exact (h.isOrd_map (ord_mem_Vs hΛ hκΛ) hκ.1.1).trans h4 ((h.mem_iff (lc_mem_Vs_succ
      (ord_mem_Vs hΛ hξΛ)) (lc_mem_Vs_succ (ord_mem_Vs hΛ hκΛ))).2 hξ)
  let θ : setSub (Vs (app π Λ)) := ⟨_, hθL⟩
  have hTO : IsOrd (f ρ') := e'.isOrd_iff.1 (by
    change IsOrd (f ρ' : V)
    rw [hf]; exact h.isOrd_map (ord_mem_Vs hΛ hρ) (hΛ.1.mem hρ))
  have hθO : IsOrd θ := e'.isOrd_iff.1 hj.isOrd_sup
  have hTH' : HD ∅ (f T') :=
    (UP.map_iff (P := fun _ c => HD ∅ (c 0)) (by prove_up) f ![T']).2 hTH
  have hm : ∀ α, α ∈ sep (f ρ') (fun α => IsStationary (app (f T') α) θ) ↔
    α ∈ f ρ' ∧ IsStationary (app (f T') α) θ := fun α => mem_sep (by prove_def)
  refine ⟨sep (f ρ') fun α => IsStationary (app (f T') α) θ, HD.lc_of_ord hTO
    (fun α hα => ((hm α).1 hα).1) (IsOD.op₃ (F := fun _ x y z => sep x fun α =>
      IsStationary (app y α) z) (by prove_up) (.ord hTO) hTH'.isOD (.ord hθO)), ?_⟩
  refine e'.eq_of fun z => ?_
  rw [mem_repl]
  have hordV : ∀ {α : V}, α ∈ Λ → α ∈ Vs (succ Λ) := fun hα => lc_mem_Vs_succ (ord_mem_Vs hΛ hα)
  have happ : ∀ α, α ∈ ρ → app π (app T α) = app (app π T) (app π α) := fun α hα =>
    h.emb.app (isTrans_Vs hΛ.1.succ) (isTrans_Vs hL.1.succ) (lc_mem_Vs_succ hTV)
      (hordV (hΛ.1.trans hα hρ)) (lc_mem_Vs_succ (mem_Vs_of_subset (fun x hx =>
        (mem_cofOmega.1 (hT.subset α hα x hx)).1) (ord_mem_Vs hΛ hκΛ)))
  have hTκ : ∀ α, α ∈ ρ → ∀ ξ, ξ ∈ κ → (app π ξ ∈ app (app π T) (app π α) ↔ ξ ∈ app T α) :=
    fun α hα ξ hξ => by
      rw [← happ α hα]
      exact h.mem_iff (hordV (hΛ.1.trans hξ hκΛ)) (lc_mem_Vs_succ (mem_Vs_of_subset (fun x hx =>
        (mem_cofOmega.1 (hT.subset α hα x hx)).1) (ord_mem_Vs hΛ hκΛ)))
  constructor
  · rintro ⟨α, hα, rfl⟩
    have h4 : app π α ∈ app π ρ := (h.mem_iff (hordV (hΛ.1.trans hα hρ)) (hordV hρ)).2 hα
    let α' : setSub (Vs (app π Λ)) := ⟨app π α, h.map_mem (ord_mem_Vs hΛ (hΛ.1.trans hα hρ))⟩
    refine ⟨α', (hm α').2 ⟨e'.mem_iff.1 ?_, he'.lc_isStationary_iff.1 ?_⟩, rfl⟩
    · change app π α ∈ (f ρ' : V)
      rw [hf]; exact h4
    · rw [e'.map_app]
      change IsStationary (app (f T' : V) (app π α)) (sUnion (repl κ (app π)))
      rw [hf]
      intro C hC
      obtain ⟨ξ, hξ, h5⟩ := hj.exists_map_mem_club (hκ.smallCard hω) (hT.stationary α hα)
        (hT.subset α hα) hC
      exact ⟨_, (hTκ α hα ξ (mem_cofOmega.1 (hT.subset α hα ξ hξ)).1).2 hξ, h5⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨h4, h5⟩ := (hm α).1 hα
    have h4' : (α : V) ∈ app π ρ := by rw [← hf ρ']; exact e'.mem_iff.2 h4
    have h5' : IsStationary (app (app π T) α) (sUnion (repl κ (app π))) := by
      have h6 := he'.lc_isStationary_iff.2 h5
      rw [e'.map_app] at h6
      simpa only [e', setEmb_apply, hf] using h6
    obtain ⟨C, hC, h6⟩ := hj.lc_exists_club hκ.1
    obtain ⟨x, hx, hxC⟩ := h5' C hC
    obtain ⟨ξ, hξ, rfl⟩ := h6 x _ hxC (h3.subset _ h4' x hx)
    have h7 : ξ ∈ cofOmega κ := by
      have h7 := h3.subset _ h4' _ hx
      rwa [← h.map_cofOmega hκΛ, h.mem_iff (hordV (hΛ.1.trans hξ hκΛ)) (lc_mem_Vs_succ
        (mem_Vs_of_subset (fun x hx => (mem_cofOmega.1 hx).1) (ord_mem_Vs hΛ hκΛ)))] at h7
    obtain ⟨β, hβ, h8⟩ := hT.cover ξ h7
    refine ⟨β, hβ, ?_⟩
    by_contra hne
    have hβ' : app π β ∈ app π ρ := (h.mem_iff (hordV (hΛ.1.trans hβ hρ)) (hordV hρ)).2 hβ
    exact eq_empty_iff.1 (h3.disjoint _ _ h4' hβ' hne) (app π ξ)
      (mem_inter.2 ⟨hx, (hTκ β hβ ξ hξ).2 h8⟩)

end IsRankEmb

/-- An order preserving function `p` on an ordinal `ρ` is the inverse of the transitive collapse of
`p[ρ]`. -/
theorem lc_col_repl {ρ g : V} (hρ : IsOrd ρ)
    (hg : ∀ ξ η, ξ ∈ ρ → η ∈ ρ → (app g ξ ∈ app g η ↔ ξ ∈ η)) {η : V} (hη : η ∈ ρ) :
    col (repl ρ (app g)) (app g η) = η := by
  refine IsOrd.induction (P := fun η => η ∈ ρ → col (repl ρ (app g)) (app g η) = η)
    (fun η _ ih hη => SetModel.ext fun z => ?_) (hρ.mem hη) (by prove_def) hη
  rw [mem_col]
  constructor
  · rintro ⟨y, h1, h2, rfl⟩
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 h2
    have h3 := (hg ξ η hξ hη).1 h1
    rwa [ih ξ h3 hξ]
  · intro hz
    have h1 := hρ.trans hz hη
    exact ⟨_, (hg z η h1 hη).2 hz, (mem_repl).2 ⟨z, h1, rfl⟩, (ih z hz h1).symm⟩

/-- Assume the HOD Hypothesis. For every nonzero ordinal `ρ` there are a regular cardinal `κ > ρ` and a
partition `⟨T_α | α < ρ⟩ ∈ HOD` of `{α < κ | cof(α) = ω}` into stationary sets. -/
theorem lc_exists_partition_hD (hH : HODHypothesis V) {ρ : V} (hρ : IsOrd ρ) (h0 : ∅ ∈ ρ) :
    ∃ κ T, IsReg κ ∧ omega ∈ κ ∧ ρ ∈ κ ∧ HD ∅ T ∧ IsStatPart T ρ κ (cofOmega κ) := by
  have hN := isInnerModel_HD (∅ : V)
  have hR : HD ∅ (sep (power ρ) (HD ∅)) := .of_subset (IsOD.op₁ (F := fun _ x =>
    sep (power x) (HD ∅)) (by prove_up) (.ord hρ)) fun x hx => ((mem_sep (by prove_def)).1 hx).2
  obtain ⟨R, hRe⟩ : ∃ R, R = sep (power ρ) (HD ∅) := ⟨_, rfl⟩
  rw [← hRe] at hR
  obtain ⟨ζ, hζ, ⟨g, hg⟩, -⟩ := SetModel.exists_card (⟨R, hR⟩ : HM (∅ : V))
  have hg' : IsInj (HM.emb ∅ g) (HM.emb ∅ (⟨R, hR⟩ : HM (∅ : V))) (HM.emb ∅ ζ) :=
    (HM.emb ∅).isInj_iff.2 hg
  change IsInj (g : V) R (ζ : V) at hg'
  have hζO : IsOrd (ζ : V) := (HM.emb ∅).isOrd_iff.2 hζ.1
  obtain ⟨a, ha, h1, h2⟩ := lc_exists_ord₂ hρ isOrd_omega
  obtain ⟨b, hb, h3, h4⟩ := lc_exists_ord₂ hζO ha
  obtain ⟨κ, hbκ, hκ, hn⟩ := hH b hb
  have hO := hκ.1.1
  have haκ := ha.mem_of_subset_of_mem hO h4 hbκ
  have hω := isOrd_omega.mem_of_subset_of_mem hO h2 haκ
  have hρκ := hρ.mem_of_subset_of_mem hO h1 haκ
  have h5 : SizeLtIn (HD ∅) R κ := ⟨ζ, hζO.mem_of_subset_of_mem hO h3 hbκ, g, g.2, hg'⟩
  rw [hRe] at h5
  by_contra hne
  exact hn ⟨hκ, hω, ρ, hρκ, h0, h5, fun ⟨T, hT, hT'⟩ => hne ⟨κ, T, hκ, hω, hρκ, hT, hT'⟩⟩

/-- Let `δ` be an extendible cardinal and assume the HOD Hypothesis. For every ordinal `l > δ` there is
a `δ`-complete normal fine ultrafilter `U` on `P_δ(l)` with `P_δ(l) ∩ HOD ∈ U` and
`U ∩ HOD ∈ HOD`. -/
theorem lc_exists_measure_hD (hδ : IsExtendible δ) (hH : HODHypothesis V) {l : V} (hl : IsOrd l)
    (hδl : δ ∈ l) : ∃ U, IsNormalMeasure U δ l ∧ sep (Pk δ l) (HD ∅) ∈ U ∧ HD ∅ (sep U (HD ∅)) := by
  have hN := isInnerModel_HD (∅ : V)
  have hδO := hδ.1.1.1
  -- an enumeration `F ∈ HOD` of `P(P_δ(l)) ∩ HOD`
  have hQm : ∀ x, x ∈ sep (power (Pk δ l)) (HD ∅) ↔ x ⊆ Pk δ l ∧ HD ∅ x := fun x => by
    rw [mem_sep (by prove_def), mem_power]
  have hQ : HD ∅ (sep (power (Pk δ l)) (HD ∅)) := .of_subset (IsOD.op₂ (F := fun _ x y =>
    sep (power (Pk x y)) (HD ∅)) (by unfold SetModel.Pk; prove_up) (.ord hδO) (.ord hl))
      fun x hx => ((hQm x).1 hx).2
  generalize sep (power (Pk δ l)) (HD ∅) = Q at hQm hQ
  obtain ⟨γ, F, hγ, hF, ⟨⟨hF1, -⟩, hF2⟩, -⟩ := hN.exists_enum hQ
  obtain ⟨ρ, hρ, hγρ, hlρ⟩ := lc_exists_ord₂ hγ hl
  obtain ⟨κ, T, hκ, hω, hρκ, hT, hTP⟩ := lc_exists_partition_hD hH hρ
    (hρ.lc_empty_mem (hlρ δ hδl))
  -- an embedding `π : V_{Λ+1} → V_{π(Λ)+1}` with `T` and `F` in HOD in the sense of `V_Λ`
  obtain ⟨ε, hε, hTε, hε'⟩ : ∃ ε, IsOrd ε ∧ T ∈ Vs ε ∧ F ∈ Vs ε ∧ Pk δ l ∈ Vs ε ∧ κ ∈ ε := by
    obtain ⟨a, ha, h1, h2⟩ := lc_exists_ord₂ (isOrd_rk T).succ (isOrd_rk F).succ
    obtain ⟨b, hb, h3, h4⟩ := lc_exists_ord₂ (isOrd_rk (Pk δ l)).succ hκ.1.1.succ
    obtain ⟨c, hc, h5, h6⟩ := lc_exists_ord₂ ha hb
    exact ⟨c, hc, Vs_mono (isOrd_rk T).succ hc (Subset.trans h1 h5) _ (mem_Vs_succ_rk T),
      Vs_mono (isOrd_rk F).succ hc (Subset.trans h2 h5) _ (mem_Vs_succ_rk F),
      Vs_mono (isOrd_rk _).succ hc (Subset.trans h3 h6) _ (mem_Vs_succ_rk _),
      h6 _ (h4 _ (mem_succ.2 (.inr rfl)))⟩
  obtain ⟨hFε, hPε, hκε⟩ := hε'
  obtain ⟨π, Λ, h, hεΛ, hW⟩ := lc_exists_isRankEmb hδ hε
  have hΛ := h.inacc.1.1
  have hL := h.isLim_map
  have := h.isZFC
  have := h.isZFC_map
  obtain ⟨f, hf⟩ := h.exists_emb
  let e := setEmb (isTrans_Vs hΛ.1)
  let e' := setEmb (isTrans_Vs hL.1)
  have he : e.Full := full_setEmb_Vs hΛ
  have he' : e'.Full := full_setEmb_Vs hL
  have hεV : ∀ {x : V}, x ∈ Vs ε → x ∈ Vs Λ := fun hx => Vs_mono hε hΛ.1 (hΛ.1.1 _ hεΛ) _ hx
  have hκΛ := hΛ.1.trans hκε hεΛ
  have hρΛ := hΛ.1.trans hρκ hκΛ
  have hlΛ := hl.mem_of_subset_of_mem hΛ.1 hlρ hρΛ
  have hγΛ := hγ.mem_of_subset_of_mem hΛ.1 hγρ hρΛ
  obtain ⟨P, hP, hPm⟩ := h.exists_image_hD hκ hω hκΛ hρΛ (hεV hTε) hTP (hW ⟨T, hεV hTε⟩ hTε hT)
  have hlV := ord_mem_Vs hΛ hlΛ
  have hordV : ∀ {α : V}, α ∈ Λ → α ∈ Vs (succ Λ) := fun hα => lc_mem_Vs_succ (ord_mem_Vs hΛ hα)
  have hπ : ∀ ξ η, ξ ∈ ρ → η ∈ ρ → (app π ξ ∈ app π η ↔ ξ ∈ η) := fun ξ η hξ hη =>
    h.mem_iff (hordV (hΛ.1.trans hξ hρΛ)) (hordV (hΛ.1.trans hη hρΛ))
  have hU := lc_isNormalMeasure_der hΛ h.emb hδO h.mem hlΛ (fun α hα => h.map_eq hα)
    ((h.isOrd_map (ord_mem_Vs hΛ h.mem) hδO).trans hlΛ h.lt)
  -- `π[l] = π[ρ] ∩ π(l)`
  have hs : repl l (app π) = (P : V) ∩ app π l := SetModel.ext fun z => by
    rw [mem_inter, hPm, mem_repl, mem_repl]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨⟨ξ, hlρ ξ hξ, rfl⟩, (h.mem_iff (hordV (hΛ.1.trans hξ hlΛ)) (hordV hlΛ)).2 hξ⟩
    · rintro ⟨⟨ξ, hξ, rfl⟩, h1⟩
      exact ⟨ξ, (h.mem_iff (hordV (hΛ.1.trans hξ hρΛ)) (hordV hlΛ)).1 h1, rfl⟩
  have hsK : repl l (app π) ∈ app π (Pk δ l) := (mem_der.1 (hU.mono _ _ (hU.fine δ hδl)
    (hU.subset _ (hU.fine δ hδl)) (Subset.refl _))).2
  refine ⟨_, hU, mem_der.2 ⟨fun x hx => ((mem_sep (by prove_def)).1 hx).1, ?_⟩, ?_⟩
  · -- `π[l]` belongs to HOD in the sense of `V_{π(Λ)}`
    let K : setSub (Vs Λ) := ⟨Pk δ l, hεV hPε⟩
    let l' : setSub (Vs Λ) := ⟨l, hlV⟩
    have h1 : f (sep K (HD ∅)) = sep (f K) (HD ∅) :=
      UT.map_eq (f := fun _ c => sep (c 0) (HD ∅)) (by prove_up) f ![K]
    have h2 : ((sep K (HD ∅) : setSub (Vs Λ)) : V) = sep (Pk δ l) (HD ∅) := e.eq_of fun x => by
      rw [mem_sep (by prove_def)]
      constructor
      · rintro ⟨h3, h4⟩
        have h5 := isTrans_Vs hε _ hPε x h3
        exact ⟨⟨x, hεV h5⟩, (mem_sep (by prove_def)).2 ⟨coe_mem_coe.1 h3, hW _ h5 h4⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨h3, h4⟩ := (mem_sep (by prove_def)).1 hx
        refine ⟨coe_mem_coe.2 h3, ?_⟩
        have h5 := he.lc_hD h4
        rwa [e.map_empty] at h5
    have hfl : IsOrd (f l') := e'.isOrd_iff.1 (by
      change IsOrd (f l' : V)
      rw [hf]; exact h.isOrd_map hlV hl)
    have h3 : HD ∅ (P ∩ f l') := .of_subset (hP.isOD.inter (.ord hfl)) fun x hx =>
      hP.mem (mem_inter.1 hx).1
    have h4 : ((P ∩ f l' : setSub (Vs (app π Λ))) : V) = repl l (app π) := by
      rw [hs, ← hf l']; exact e'.map_inter _ _
    have h5 : P ∩ f l' ∈ f (sep K (HD ∅)) := by
      rw [h1]
      refine (mem_sep (by prove_def)).2 ⟨coe_mem_coe.1 ?_, h3⟩
      rw [h4, hf]; exact hsK
    have h6 := coe_mem_coe.2 h5
    rwa [h4, hf, h2] at h6
  · -- the function `π(F)` belongs to HOD
    let F' : setSub (Vs Λ) := ⟨F, hεV hFε⟩
    have hF' : HD (∅ : V) (app π F) := by
      have h1 := he'.lc_hD ((UP.map_iff (P := fun _ c => HD ∅ (c 0)) (by prove_up) f ![F']).2
        (hW F' hFε hF))
      rw [e'.map_empty] at h1
      change HD ∅ (f F' : V) at h1
      rwa [hf] at h1
    have hP' : HD (∅ : V) (P : V) := by
      have h1 := he'.lc_hD hP
      rwa [e'.map_empty] at h1
    have hP₀ : (P : V) = repl ρ (app π) := hPm
    have hγV : γ ∈ Vs (succ Λ) := hordV hγΛ
    have hπγ := h.isOrd_map (ord_mem_Vs hΛ hγΛ) hγ
    have hπl := h.isOrd_map hlV hl
    have happ : ∀ i, i ∈ γ → app π (app F i) = app (app π F) (app π i) := fun i hi =>
      h.emb.app (isTrans_Vs hΛ.1.succ) (isTrans_Vs hL.1.succ) (lc_mem_Vs_succ (hεV hFε))
        (hordV (hΛ.1.trans hi hγΛ)) (lc_mem_Vs_succ (mem_Vs_of_subset
          ((hQm _).1 (hF1.app_mem hi)).1 (hεV hPε)))
    have hD : HD ∅ (sep Q fun x => ∃ y, y ∈ (P : V) ∧ y ∈ app π γ ∧ x = app F (col P y) ∧
        (P : V) ∩ app π l ∈ app (app π F) y) := by
      refine .of_subset (IsOD.of_UT (f := fun _ c => sep (c 0) fun x => ∃ y, y ∈ c 1 ∧ y ∈ c 2 ∧
        x = app (c 3) (col (c 1) y) ∧ c 1 ∩ c 4 ∈ app (c 5) y) (by prove_up)
        (c := ![Q, P, app π γ, F, app π l, app π F]) fun i => ?_) fun x hx =>
          hQ.mem ((mem_sep (by prove_def)).1 hx).1
      fin_cases i
      exacts [hQ.isOD, hP'.isOD, .ord hπγ, hF.isOD, .ord hπl, hF'.isOD]
    convert hD using 1
    refine SetModel.ext fun x => ?_
    rw [mem_sep (by prove_def), mem_sep (by prove_def), hQm, mem_der, ← hs]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h3⟩, ?_⟩
      obtain ⟨i, hi, rfl⟩ := hF2 x ((hQm x).2 ⟨h1, h3⟩)
      have hiρ := hγρ i hi
      refine ⟨app π i, hP₀ ▸ (mem_repl).2 ⟨i, hiρ, rfl⟩, (h.mem_iff (hordV (hΛ.1.trans hi hγΛ))
        hγV).2 hi, ?_, happ i hi ▸ h2⟩
      rw [hP₀, lc_col_repl hρ hπ hiρ]
    · rintro ⟨⟨h1, h3⟩, y, hy, hyγ, rfl, h2⟩
      obtain ⟨i, hiρ, rfl⟩ := (mem_repl).1 (hP₀ ▸ hy)
      have hi := (h.mem_iff (hordV (hΛ.1.trans hiρ hρΛ)) hγV).1 hyγ
      rw [hP₀, lc_col_repl hρ hπ hiρ] at h1 h3 ⊢
      exact ⟨⟨h1, happ i hi ▸ h2⟩, h3⟩

/-- Let `δ` be an extendible cardinal. If some regular cardinal `κ ≥ δ` is not `ω`-strongly measurable
in HOD, then the HOD Hypothesis holds. For `π : V_{Λ+1} → V_{π(Λ)+1}` with critical point `δ` and
`Λ < π(δ)`, the cardinal `π(κ) > Λ` is not `ω`-strongly measurable in HOD in the sense of
`V_{π(Λ)}`, and so it is not `ω`-strongly measurable in HOD. -/
theorem lc_hodHypothesis_of_not (hδ : IsExtendible δ) {κ : V} (hκ : IsReg κ) (hδκ : δ ⊆ κ)
    (hn : ¬ IsOmegaStronglyMeasurable κ) : HODHypothesis V := by
  intro α hα
  obtain ⟨a, ha, h1, h2⟩ := lc_exists_ord₂ hα hκ.1.1
  obtain ⟨ε, hεr, haε⟩ := exists_isReg_mem a ha
  have hε := hεr.1
  have hαε := hα.mem_of_subset_of_mem hε.1 h1 haε
  have hκε := hκ.1.1.mem_of_subset_of_mem hε.1 h2 haε
  obtain ⟨π, Λ, h, hεΛ, hW⟩ := lc_exists_isRankEmb hδ hε.1
  have hΛ := h.inacc.1.1
  have hL := h.isLim_map
  have := h.isZFC
  have := h.isZFC_map
  obtain ⟨f, hf⟩ := h.exists_emb
  let e := setEmb (isTrans_Vs hΛ.1)
  let e' := setEmb (isTrans_Vs hL.1)
  have he : e.Full := full_setEmb_Vs hΛ
  have he' : e'.Full := full_setEmb_Vs hL
  have hεV : ∀ {x : V}, x ∈ Vs ε → x ∈ Vs Λ := fun hx => Vs_mono hε.1 hΛ.1 (hΛ.1.1 _ hεΛ) _ hx
  have hκΛ := hΛ.1.trans hκε hεΛ
  have hκV := ord_mem_Vs hε hκε
  let κ' : setSub (Vs Λ) := ⟨κ, hεV hκV⟩
  have h3 : ¬ IsOmegaStronglyMeasurable κ' := by
    rintro ⟨-, h4, lam, hl, h0, ⟨β, hβ, g, hg, hg'⟩, h5⟩
    have hlκ : (lam : V) ∈ κ := coe_mem_coe.2 hl
    have hlO := hκ.1.1.mem hlκ
    have h4' : e omega ∈ e κ' := e.mem_iff.2 h4
    have h0' : e ∅ ∈ e lam := e.mem_iff.2 h0
    rw [e.map_omega] at h4'
    rw [e.map_empty] at h0'
    refine hn ⟨hκ, h4', lam, hlκ, h0', ⟨β, coe_mem_coe.2 hβ, g, ?_, ?_⟩, fun ⟨T, hT, hT'⟩ => h5 ?_⟩
    · have h6 := he.lc_hD hg
      rwa [e.map_empty] at h6
    · have h6 : e (sep (power lam) (HD ∅)) = sep (power (lam : V)) (HD ∅) := e.eq_of fun x => by
        rw [mem_sep (by prove_def), mem_power]
        constructor
        · rintro ⟨h6, h7⟩
          have h8 : x ∈ Vs ε := mem_Vs_of_subset h6 (ord_mem_Vs hε (hε.1.trans hlκ hκε))
          exact ⟨⟨x, hεV h8⟩, (mem_sep (by prove_def)).2 ⟨mem_power.2 (e.subset_iff.1 h6),
            hW _ h8 h7⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨h6, h7⟩ := (mem_sep (by prove_def)).1 hx
          have h8 := he.lc_hD h7
          rw [e.map_empty] at h8
          exact ⟨e.subset_iff.2 (mem_power.1 h6), h8⟩
      have h7 : IsInj (e g) (e (sep (power lam) (HD ∅))) (e β) := e.isInj_iff.2 hg'
      rw [h6] at h7
      exact h7
    · have h6 : T ∈ Vs ε := mem_Vs_of_subset (hT'.isFn.isFunc fun α hα => mem_power.2 (Subset.trans
        (hT'.subset α hα) fun x hx => (mem_cofOmega.1 hx).1)).1 (prod_mem_Vs hε
          (ord_mem_Vs hε (hε.1.trans hlκ hκε)) (power_mem_Vs hε hκV))
      refine ⟨⟨T, hεV h6⟩, hW _ h6 hT, he.lc_isStatPart_iff.1 ?_⟩
      rw [he.lc_map_cofOmega]
      exact hT'
  have h4 : ¬ IsOmegaStronglyMeasurable (f κ') := fun h5 => h3
    ((UP.map_iff (P := fun _ c => IsOmegaStronglyMeasurable (c 0)) (by prove_up) f ![κ']).1 h5)
  have h5 : IsReg (f κ') := (UP.map_iff (P := fun _ c => IsReg (c 0)) (by prove_up) f ![κ']).2
    (he.isReg_iff.1 hκ)
  have h6 := he'.isReg_iff.2 h5
  have h7 : ¬ IsOmegaStronglyMeasurable (f κ' : V) := fun h7 => h4 (he'.lc_isOmegaStronglyMeasurable h7)
  change IsReg (f κ' : V) at h6
  rw [hf] at h6 h7
  refine ⟨app π κ, h6.1.1.trans (hΛ.1.trans hαε hεΛ) ?_, h6, h7⟩
  -- `Λ < π(δ) ≤ π(κ)`
  exact h.emb.subset (isTrans_Vs hΛ.1.succ) (isTrans_Vs hL.1.succ) (lc_mem_Vs_succ
    (ord_mem_Vs hΛ h.mem)) (lc_mem_Vs_succ (ord_mem_Vs hΛ hκΛ)) hδκ _ h.lt

end RankEmb

end Woodin2019
