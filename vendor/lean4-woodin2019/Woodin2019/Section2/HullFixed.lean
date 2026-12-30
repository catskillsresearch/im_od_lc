module

public import Woodin2019.Defs
public import SetModel.SetTheory.ModerateMeasures
public import SetModel.StationaryTower.HullPair

/-!
# Hulls that do not move given measurable cardinals

Let `X` be a countable elementary submodel of `V_Λ`, and let `Y` be the set of the values `F(X ∩ w)`
for `F ∈ X` and `w ∈ X ∩ V_l` (`HullPair`). Let `ν > l` be a measurable cardinal in `X`. Then `X` has
a countable elementary extension `X'` with the same trace on `V_η` for all `η ∈ X ∩ ν`, such that
`X' ∩ ν` and `Y' ∩ ν` have the same order type. So the embedding of the collapse of `X'` in the
collapse of `Y'` does not move the image of `ν`.

For the proof, a point `γ < ν` that belongs to all the sets of `X` in the normal ultrafilter on `ν` is
added to `X`. The new elements in `V_ν` are above all the elements of `X ∩ ν`. The repetition of this
step gives extensions in which the order type of `X' ∩ ν` is as large as any given countable ordinal,
and the union of a chain in which the order type of `X_{n+1} ∩ ν` is at least the order type of
`Y_n ∩ ν` has the required property.

* `UbEnd ν X Y`: `Y` is an extension of `X` with the same traces below `ν`.
* `ub_exists_point`: the addition of one point.
* `ub_exists_long`: extensions with a large order type.
* `ub_exists_fixed`: extensions that do not move the elements of a finite set of measurable cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V] {n : ℕ}

/-- The set `Y` contains `X`, and it has the same trace as `X` on each `a ∈ X` of size less than
`ν`. -/
def UbEnd (ν X Y : V) : Prop :=
  X ⊆ Y ∧ ∀ a, a ∈ X → SizeLt a ν → ∀ z, z ∈ Y → z ∈ a → z ∈ X

@[defn] theorem DP.ubEnd {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => UbEnd (f c) (g c) (h c) := by unfold UbEnd; prove_def

theorem UbEnd.refl (ν X : V) : UbEnd ν X X := ⟨Subset.refl _, fun _ _ _ _ h _ => h⟩

theorem UbEnd.trans {ν X Y Z : V} (h : UbEnd ν X Y) (h' : UbEnd ν Y Z) : UbEnd ν X Z :=
  ⟨Subset.trans h.1 h'.1, fun a h1 h2 z h3 h4 => h.2 a h1 h2 z (h'.2 a (h.1 a h1) h2 z h3 h4) h4⟩

/-- Ordinals in the extension below an element of `X ∩ ν` belong to `X`. -/
theorem UbEnd.ord_mem {ν X Y ξ η : V} (h : UbEnd ν X Y) (hη : η ∈ X) (hην : η ∈ ν) (hξ : ξ ∈ Y)
    (hξη : ξ ∈ η) : ξ ∈ X := h.2 η hη ⟨η, hην, .refl _⟩ ξ hξ hξη

/-- The set of the ordinals `F(X ∩ w) < ν`, for `F ∈ X` and `w ∈ X ∩ V_l`. -/
noncomputable def ubT (l ν X : V) : V :=
  sep ν fun ξ => ∃ F, F ∈ X ∧ ∃ w, w ∈ X ∧ w ∈ Vs l ∧ ξ = app F (X ∩ w)

@[defn] theorem DT.ubT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => ubT (f c) (g c) (h c) := by unfold Woodin2019.ubT; prove_def

theorem mem_ubT {l ν X ξ : V} :
    ξ ∈ ubT l ν X ↔ ξ ∈ ν ∧ ∃ F, F ∈ X ∧ ∃ w, w ∈ X ∧ w ∈ Vs l ∧ ξ = app F (X ∩ w) := by
  rw [ubT, mem_sep]

/-- The collapse of an ordinal along a smaller set is not larger. -/
theorem ub_col_mono {m m' ν : V} (hν : IsOrd ν) (h : ∀ z, z ∈ m → z ∈ ν → z ∈ m') :
    col m ν ⊆ col m' ν := by
  refine mem_induction (P := fun ξ => IsOrd ξ → ξ ⊆ ν → col m ξ ⊆ col m' ξ) (by prove_def)
    (fun ξ ih hξ hξν z hz => ?_) ν hν (Subset.refl _)
  obtain ⟨y, hy, hym, rfl⟩ := mem_col.1 hz
  have hyo := hξ.mem hy
  exact (hyo.col).1.mem_of_subset_of_mem hξ.col.1 (ih y hy hyo fun x hx => hξν x (hξ.1 y hy x hx))
    (mem_col.2 ⟨y, hy, h y hym (hξν y hy), rfl⟩)

theorem ub_col_congr {m m' ν : V} (hν : IsOrd ν) (h : ∀ z, z ∈ ν → (z ∈ m ↔ z ∈ m')) :
    col m ν = col m' ν :=
  Subset.antisymm (ub_col_mono hν fun z hz hzν => (h z hzν).1 hz)
    (ub_col_mono hν fun z hz hzν => (h z hzν).2 hz)

/-- A nonempty finite set of ordinals has a largest element. -/
theorem ub_exists_max {b : V} (hb : b ∈ fins b) (hbo : ∀ ν, ν ∈ b → IsOrd ν) (h0 : ∃ ν, ν ∈ b) :
    ∃ ν, ν ∈ b ∧ ∀ ξ, ξ ∈ b → ξ ⊆ ν := by
  have key : b = ∅ ∨ ∃ ν, ν ∈ b ∧ ∀ ξ, ξ ∈ b → ξ ⊆ ν := by
    refine fins_induction (X := b) (P := fun s => s = ∅ ∨ ∃ ν, ν ∈ s ∧ ∀ ξ, ξ ∈ s → ξ ⊆ ν) (.inl rfl)
      (fun s x hs hx ih => .inr ?_) hb
    rcases ih with rfl | ⟨ν, hν, h1⟩
    · exact ⟨x, mem_union.2 (.inr (mem_upair.2 (.inl rfl))), fun ξ hξ => by
        rcases mem_union.1 hξ with h | h
        · exact (notMem_empty _ h).elim
        · rw [mem_upair, or_self] at h; exact h ▸ Subset.refl _⟩
    · have hνo := hbo ν (fins_subset hs ν hν)
      have hxo := hbo x hx
      rcases or_iff_not_imp_right.2 (hxo.not_mem_iff hνo).1 with h2 | h2
      · refine ⟨x, mem_union.2 (.inr (mem_upair.2 (.inl rfl))), fun ξ hξ => ?_⟩
        rcases mem_union.1 hξ with h | h
        · exact Subset.trans (h1 ξ h) h2
        · rw [mem_upair, or_self] at h; exact h ▸ Subset.refl _
      · refine ⟨ν, mem_union.2 (.inl hν), fun ξ hξ => ?_⟩
        rcases mem_union.1 hξ with h | h
        · exact h1 ξ h
        · rw [mem_upair, or_self] at h; exact h ▸ hνo.1 x h2
  rcases key with h | h
  · obtain ⟨ν, hν⟩ := h0
    exact (notMem_empty ν (h ▸ hν)).elim
  · exact h

/-- The set `D` is a measure on the inaccessible cardinal `ν`. -/
def UbMeas (ν D : V) : Prop := IsInacc ν ∧ IsModMeas ν D

@[defn] theorem DP.ubMeas {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => UbMeas (f c) (g c) := by unfold UbMeas; prove_def

end Defs

variable [IsZFC V] {Λ g c l ν D X : V}

/-- A function on `ν` with values in a small set is constant on a set of the measure. -/
theorem UbMeas.const (h : UbMeas ν D) {a : V} {F : V → V} (ha : SizeLt a ν)
    (hF : DT fun d : Fin 1 → V => F (d 0)) (hFa : ∀ ξ, ξ ∈ ν → F ξ ∈ a) :
    ∃ Z, Z ∈ D ∧ ∃ v, v ∈ a ∧ ∀ ξ, ξ ∈ Z → F ξ = v := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨ζ, hζ, j, hj⟩ := ha
  obtain ⟨Z, hZ, i, -, hi⟩ := h.2.const ζ hζ (lam ν fun ξ => app j (F ξ))
    ((isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact hj.1.app_mem (hFa ξ hξ))
  obtain ⟨ξ₀, hξ₀⟩ := h.2.nonempty_of_mem hZ
  have hs := h.2.sub Z hZ
  refine ⟨Z, hZ, F ξ₀, hFa _ (hs _ hξ₀), fun ξ hξ => hj.2 _ _ (hFa _ (hs _ hξ)) (hFa _ (hs _ hξ₀)) ?_⟩
  have h1 := hi ξ hξ
  have h2 := hi ξ₀ hξ₀
  rw [app_lam (hs _ hξ)] at h1
  rw [app_lam (hs _ hξ₀)] at h2
  rw [h1, h2]

/-- Countably many sets of the measure have a common element above a given ordinal. -/
theorem UbMeas.exists_mem (h : UbMeas ν D) {S β : V} (hS : S ≼ᶜ omega) (hSD : S ⊆ D)
    (hβ : β ∈ ν) : ∃ γ, γ ∈ ν ∧ β ∈ γ ∧ ∀ Z, Z ∈ S → γ ∈ Z := by
  by_cases h0 : ∃ z, z ∈ S
  swap
  · obtain ⟨γ, h1, h2⟩ := h.2.cofinal ν h.2.self_mem β hβ
    exact ⟨γ, h1, h2, fun Z hZ => (h0 ⟨Z, hZ⟩).elim⟩
  have hl : SizeLt (power (omega : V)) ν := h.1.power h.1.smallCard.omega_lt
  obtain ⟨e, he, he'⟩ := exists_isEnumOf hS h0
  obtain ⟨Z, hZ, v, -, hv⟩ := h.const (F := fun ξ => sep omega fun n => ξ ∈ app e n) hl
    (by prove_def) fun ξ _ => mem_power.2 fun z hz => ((mem_sep).1 hz).1
  obtain ⟨γ, hγ, hβγ⟩ := h.2.cofinal Z hZ β hβ
  refine ⟨γ, h.2.sub Z hZ γ hγ, hβγ, fun U hU => ?_⟩
  obtain ⟨n, hn, rfl⟩ := he' U hU
  obtain ⟨T, hT, h1, h2⟩ := h.2.inter Z hZ _ (hSD _ hU)
  obtain ⟨ξ, hξ⟩ := h.2.nonempty_of_mem hT
  have h3 : n ∈ v := by rw [← hv ξ (h1 ξ hξ)]; exact (mem_sep).2 ⟨hn, h2 ξ hξ⟩
  rw [← hv γ hγ] at h3
  exact ((mem_sep).1 h3).2

section Alg

variable (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c)
include hΛ hB

/-- **One new point.** The submodel `X` has a countable elementary extension with the same trace on
`V_η`, for all `η ∈ X ∩ ν`, and with an element of `ν` above all the elements of `X ∩ ν`. -/
theorem ub_exists_point (h : UbMeas ν D) (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega) (hν : ν ∈ X)
    (hD : D ∈ X) : ∃ Y, (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ UbEnd ν X Y ∧
      ∃ γ, γ ∈ Y ∧ γ ∈ ν ∧ ∀ ξ, ξ ∈ X → ξ ∈ ν → ξ ∈ γ := by
  have hκ := h.1.smallCard
  have hνΛ : ν ∈ Vs Λ := hX.1 ν hν
  have hsk := isElem_iff.1 hX
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have hsm : SizeLt (X ∩ ν) ν :=
    ⟨omega, hκ.2.1, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hXω⟩
  obtain ⟨β, hβ, hβ'⟩ := hκ.bounded hsm (F := fun x => x) (by prove_def)
    fun x hx => (mem_inter.1 hx).2
  obtain ⟨γ, hγ, hβγ, hγD⟩ := h.exists_mem (S := X ∩ D)
    ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hXω) (fun z hz => (mem_inter.1 hz).2) hβ
  have hγΛ : γ ∈ Vs Λ := (isTrans_Vs hΛ.1) _ hνΛ γ hγ
  have hγs : upair γ γ ⊆ Vs Λ := fun z hz => (mem_upair.1 hz).elim (· ▸ hγΛ) (· ▸ hγΛ)
  have hsub := subset_hul_left hB hX.1 hγs ⟨γ, mem_upair.2 (.inl rfl)⟩
  refine ⟨hul (Vs Λ) g c X (upair γ γ), ⟨isElem_hul_singleton hB hX hγΛ, ?_⟩, ⟨hsub, ?_⟩, γ,
    subset_hul_right hB hX.1 hγs hX.2.1 γ (mem_upair.2 (.inl rfl)), hγ, fun ξ h1 h2 =>
      (h.1.1.1.1.mem hγ).trans (hβ' ξ (mem_inter.2 ⟨h1, h2⟩)) hβγ⟩
  · refine hω₁.sizeLt_iff.1 (sizeLt_hul hω₁.smallCard (hω₁.sizeLt_iff.2 hXω) ?_)
    exact hω₁.smallCard.singleton γ
  · intro a ha haν z hz hza
    obtain ⟨f, hf, x, hx, y, hy, rfl⟩ := mem_hul.1 hz
    obtain rfl : y = γ := (mem_upair.1 hy).elim id id
    let F := cut f (opair x (opair ν a))
    have hF : F ∈ X := hsk.cut hB hf hx hν ha
    have hFa : ∀ ξ, app F ξ ∈ a ∪ upair ∅ ∅ := fun ξ => by
      by_cases h1 : ∃ v, opair ξ v ∈ F
      · obtain ⟨v, hv⟩ := h1
        obtain ⟨-, h2, h3⟩ := opair_mem_cut.1 hv
        rw [app_eq_of hv fun c hc => (opair_mem_cut.1 hc).2.2.trans h3.symm]
        exact mem_union.2 (.inl h2)
      · refine mem_union.2 (.inr (mem_upair.2 (.inl (eq_empty_iff.2 fun u hu => ?_))))
        obtain ⟨v, hv, -⟩ := mem_app.1 hu
        exact h1 ⟨v, hv⟩
    obtain ⟨Z, hZ, v, -, hv⟩ := h.const (F := app F) (hκ.union haν (hκ.singleton ∅)) (by prove_def)
      fun ξ _ => hFa ξ
    have hvΛ : v ∈ Vs Λ := by
      obtain ⟨ξ, hξ⟩ := h.2.nonempty_of_mem hZ
      rw [← hv ξ hξ]
      exact app_mem_Vs hΛ (hX.1 F hF)
    have hsf : SkF (Vs Λ) g c fun z => app (pfst (pfst (pfst z))) (psnd z) :=
      .app₂ hΛ hB (by prove_sk) (by prove_sk)
    obtain ⟨u, hu, h1, h2⟩ := hsk.exists_mem hB
      (P := fun x u => pfst u ∈ psnd x ∧ ∀ ξ, ξ ∈ Vs Λ → ξ ∈ pfst u → app (pfst x) ξ = psnd u)
      (by prove_sk) (hsk.opair _ _ hF hD) ⟨opair Z v, hB.opair_mem _ _
        (isTrans_Vs hΛ.1 _ (hX.1 D hD) Z hZ) hvΛ, by simpa using ⟨hZ, fun ξ _ => hv ξ⟩⟩
    simp only [pfst_opair, psnd_opair] at h1 h2
    have h3 := h2 y hγΛ (hγD _ (mem_inter.2 ⟨hsk.fst hB hu, h1⟩))
    rw [app_cut hγ hza] at h3
    rw [h3]
    exact hsk.snd hB hu

omit hΛ hB in
/-- The union of a chain of extensions. -/
theorem ub_bigU_end {f : V} (hf : ∀ n, n ∈ (omega : V) → IsElem (Vs Λ) g c (app f n) ∧
      app f n ≼ᶜ omega)
    (h : ∀ n, n ∈ (omega : V) → UbEnd ν (app f n) (app f (succ n))) :
    (IsElem (Vs Λ) g c (bigU omega (app f)) ∧ bigU omega (app f) ≼ᶜ omega) ∧
      (∀ n, n ∈ (omega : V) → UbEnd ν (app f n) (bigU omega (app f))) := by
  have h1 : ∀ n, n ∈ (omega : V) → app f n ⊆ app f (succ n) := fun n hn => (h n hn).1
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  refine ⟨⟨isElem_bigU (by prove_def) h1 fun n hn => (hf n hn).1, ?_⟩, fun n hn => ⟨fun z hz =>
    (mem_bigU).2 ⟨n, hn, hz⟩, fun a ha haν z hz hza => ?_⟩⟩
  · exact hω₁.sizeLt_iff.1 (hω₁.smallCard.bigU (hω₁.sizeLt_iff.2 (.refl _)) (by prove_def)
      fun n hn => hω₁.sizeLt_iff.2 (hf n hn).2)
  · obtain ⟨m, hm, hz⟩ := (mem_bigU).1 hz
    have key : ∀ k, k ∈ (omega : V) → n ⊆ k → UbEnd ν (app f n) (app f k) := fun k hk => by
      refine omega_induction (P := fun k => n ⊆ k → UbEnd ν (app f n) (app f k)) (by prove_def)
        (fun h2 => ?_) (fun k hk ih h2 => ?_) hk
      · rw [show n = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h2 z hz)]
        exact .refl _ _
      · rcases ((isOrd_of_mem_omega hn).subset_iff (isOrd_of_mem_omega hk).succ).1 h2 with h2 | rfl
        · exact (ih (((isOrd_of_mem_omega hn).mem_succ_iff (isOrd_of_mem_omega hk)).1 h2)).trans
            (h k hk)
        · exact .refl _ _
    rcases or_iff_not_imp_right.2 ((isOrd_of_mem_omega hm).not_mem_iff (isOrd_of_mem_omega hn)).1
      with h2 | h2
    · exact (key m hm h2).2 a ha haν z hz hza
    · exact subset_of_omega (F := app f) (by prove_def) h1 hm hn
        ((isOrd_of_mem_omega hn).1 m h2) z hz

/-- **Extensions with a large order type.** Let `α` be a countable ordinal. The submodel `X` has a
countable elementary extension `Y` with the same trace on the elements of size less than `ν`, such
that `Y ∩ ν` has order type at least `α`. -/
theorem ub_exists_long (h : UbMeas ν D) (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega) (hν : ν ∈ X)
    (hD : D ∈ X) {α : V} (hα : IsOrd α) (hαω : α ≼ᶜ omega) :
    ∃ Y, (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ UbEnd ν X Y ∧ α ⊆ col Y ν := by
  have hνo : IsOrd ν := h.1.1.1.1
  revert X
  suffices h1 : ∀ X, (IsElem (Vs Λ) g c X ∧ X ≼ᶜ omega) ∧ ν ∈ X ∧ D ∈ X →
      ∃ Y, (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ UbEnd ν X Y ∧ α ⊆ col Y ν from
    fun {X} h2 h3 h4 h5 => h1 X ⟨⟨h2, h3⟩, h4, h5⟩
  refine mem_induction (P := fun α => IsOrd α → α ≼ᶜ omega →
    ∀ X, (IsElem (Vs Λ) g c X ∧ X ≼ᶜ omega) ∧ ν ∈ X ∧ D ∈ X →
      ∃ Y, (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ UbEnd ν X Y ∧ α ⊆ col Y ν) (by prove_def)
    (fun α ih hα hαω X hX => ?_) α hα hαω
  by_cases h0 : ∃ t, t ∈ α
  swap
  · exact ⟨X, hX.1, .refl _ _, fun z hz => (h0 ⟨z, hz⟩).elim⟩
  let S : V := sep (power (Vs Λ)) fun X => (IsElem (Vs Λ) g c X ∧ X ≼ᶜ omega) ∧ ν ∈ X ∧ D ∈ X
  have hS : ∀ X, X ∈ S ↔ (IsElem (Vs Λ) g c X ∧ X ≼ᶜ omega) ∧ ν ∈ X ∧ D ∈ X := fun X =>
    (mem_sep).trans ⟨fun h => h.2, fun h => ⟨mem_power.2 h.1.1.1, h⟩⟩
  obtain ⟨f, hf, hf0, hf1, hf2⟩ := exists_dc_tasks (S := S) (s₀ := X) (Z := fun _ => α)
    (R := fun t x y => UbEnd ν x y ∧ t ∈ col y ν) (by prove_def) (by prove_def) ((hS X).2 hX)
    (fun _ _ => hαω) (fun _ _ => h0) fun t x hx ht => by
      obtain ⟨hx1, hx2, hx3⟩ := (hS x).1 hx
      obtain ⟨y, hy, hxy, hty⟩ := ih t ht (hα.mem ht)
        ((leC_of_subset (hα.1 t ht)).trans hαω) x ⟨hx1, hx2, hx3⟩
      obtain ⟨y', hy', hyy, γ, hγ, hγν, hγ'⟩ := ub_exists_point hΛ hB h hy.1 hy.2 (hxy.1 _ hx2)
        (hxy.1 _ hx3)
      have h2 := hxy.trans hyy
      refine ⟨y', (hS y').2 ⟨hy', h2.1 _ hx2, h2.1 _ hx3⟩, Subset.refl _, h2, ?_⟩
      refine (hα.mem ht).mem_of_subset_of_mem hνo.col.1 (Subset.trans hty ?_)
        (mem_col.2 ⟨γ, hγν, hγ, rfl⟩)
      intro z hz
      obtain ⟨ξ, hξ, hξy, rfl⟩ := mem_col.1 hz
      refine (hνo.mem hξ).col.1.mem_of_subset_of_mem (hνo.mem hγν).col.1
        (ub_col_mono (m' := y') (hνo.mem hξ) fun z hz _ => hyy.1 z hz)
        (mem_col.2 ⟨ξ, hγ' ξ hξy hξ, hyy.1 _ hξy, rfl⟩)
  have hfS : ∀ n, n ∈ (omega : V) → app f n ∈ S := fun n hn => hf.app_mem hn
  obtain ⟨h1, h2⟩ := ub_bigU_end (Λ := Λ) (ν := ν) (f := f)
    (fun n hn => ((hS _).1 (hfS n hn)).1) fun n hn => (hf1 n hn).elim fun t ht => ht.1
  refine ⟨_, h1, hf0 ▸ h2 ∅ empty_mem_omega, fun t ht => ?_⟩
  obtain ⟨i, hi, -, -, h3⟩ := hf2 ∅ t empty_mem_omega ht
  exact ub_col_mono hνo (fun z hz _ => (h2 _ (succ_mem_omega hi)).1 z hz) t h3

theorem ub_prod_mem (hX : IsElem (Vs Λ) g c X) {a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    prod a b ∈ X := by
  have hsk := isElem_iff.1 hX
  have h1 : prod a b ∈ Vs Λ := prod_mem_Vs hΛ (hX.1 a ha) (hX.1 b hb)
  have hT := isTrans_Vs hΛ.1
  obtain ⟨u, hu, h2⟩ := hsk.exists_mem hB
    (P := fun x u => ∀ z, z ∈ Vs Λ → (z ∈ u ↔ z = opair (pfst z) (psnd z) ∧ pfst z ∈ pfst x ∧
      psnd z ∈ psnd x)) (by prove_sk) (hsk.opair _ _ ha hb) ⟨_, h1, fun z _ => by
        rw [pfst_opair, psnd_opair]
        constructor
        · intro hz
          obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hz
          simpa using ⟨hx, hy⟩
        · rintro ⟨h3, h4, h5⟩
          rw [h3]; exact opair_mem_prod.2 ⟨h4, h5⟩⟩
  simp only [pfst_opair, psnd_opair] at h2
  have h3 : u = prod a b := SetModel.ext fun z => by
    constructor
    · intro hz
      obtain ⟨h3, h4, h5⟩ := (h2 z (hT _ (hX.1 u hu) z hz)).1 hz
      rw [h3]; exact opair_mem_prod.2 ⟨h4, h5⟩
    · intro hz
      refine (h2 z (hT _ h1 z hz)).2 ?_
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hz
      simpa using ⟨hx, hy⟩
  exact h3 ▸ hu

omit hΛ hB in
theorem UbEnd.inter_eq {X Y w : V} (h : UbEnd ν X Y) (hl : IsOrd l) (hVX : Vs l ∈ X)
    (hlν : SizeLt (Vs l) ν) (hw : w ∈ Vs l) : Y ∩ w = X ∩ w := SetModel.ext fun z => by
  rw [mem_inter, mem_inter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h.2 _ hVX hlν z h1 (isTrans_Vs hl w hw z h2), h2⟩,
    fun ⟨h1, h2⟩ => ⟨h.1 z h1, h2⟩⟩

omit hΛ hB in
theorem UbEnd.ubT_subset {X Y ν' : V} (h : UbEnd ν X Y) (hl : IsOrd l) (hVX : Vs l ∈ X)
    (hlν : SizeLt (Vs l) ν) : ubT l ν' X ⊆ ubT l ν' Y := fun ξ hξ => by
  obtain ⟨h1, F, hF, w, hw, hwl, rfl⟩ := mem_ubT.1 hξ
  exact mem_ubT.2 ⟨h1, F, h.1 F hF, w, h.1 w hw, hwl, by rw [h.inter_eq hl hVX hlν hwl]⟩

/-- The values `F(Y ∩ w)` below an element of `X ∩ ν` are values for `X`. -/
theorem UbEnd.ubT_local (hl : IsOrd l) (hν : IsInacc ν) {X Y ν' ξ η : V} (h : UbEnd ν X Y)
    (hX : IsElem (Vs Λ) g c X) (hY : IsElem (Vs Λ) g c Y) (hVX : Vs l ∈ X)
    (hlν : SizeLt (Vs l) ν) (hη : η ∈ X) (hην : η ∈ ν) (hξ : ξ ∈ ubT l ν' Y) (hξη : ξ ∈ η) :
    ξ ∈ ubT l ν' X := by
  obtain ⟨h1, F, hF, w, hw, hwl, rfl⟩ := mem_ubT.1 hξ
  have hsk := isElem_iff.1 hX
  have hskY := isElem_iff.1 hY
  have hwX : w ∈ X := h.2 _ hVX hlν w hw hwl
  rw [h.inter_eq hl hVX hlν hwl] at h1 hξη ⊢
  obtain ⟨f, hf, hf'⟩ : SkF (Vs Λ) g c fun z => app (pfst z) (psnd z) :=
    .app₂ hΛ hB (by prove_sk) (by prove_sk)
  have hpX : power w ∈ X := hsk.skF (SkF.power hΛ hB .id) hwX
  have hXw : X ∩ w ∈ power w := mem_power.2 fun z hz => (mem_inter.1 hz).2
  have hval : app f (opair F (X ∩ w)) = app F (X ∩ w) := by
    rw [← hf' _ (hB.opair_mem _ _ (hY.1 F hF) ((isTrans_Vs hΛ.1) _ (hX.1 _ hpX) _ hXw))]; simp
  have hκ := hν.smallCard
  have hs : SizeLt (power (prod (power w) η)) ν :=
    hν.power (hκ.prod (hν.power (.mono (leC_of_subset (isTrans_Vs hl w hwl)) hlν)) ⟨η, hην, .refl _⟩)
  have h2 : cut f (opair F (opair (power w) η)) ∈ X :=
    h.2 _ (hsk.skF (SkF.power hΛ hB .id) (ub_prod_mem hΛ hB hX hpX hη)) hs _
      (hskY.cut hB hf hF (h.1 _ hpX) (h.1 _ hη)) (mem_power.2 (cut_subset _ _ _ _))
  exact mem_ubT.2 ⟨h1, _, h2, w, hwX, hwl, by rw [app_cut hXw (hval ▸ hξη), hval]⟩

/-- The values `F(X ∩ w) < ν` are bounded by elements of `X ∩ ν`. -/
theorem ub_exists_bound (hl : IsOrd l) (hν : IsInacc ν) (hX : IsElem (Vs Λ) g c X) (hνX : ν ∈ X)
    (hlν : SizeLt (Vs l) ν) {ξ : V} (hξ : ξ ∈ ubT l ν X) : ∃ η, η ∈ X ∧ η ∈ ν ∧ ξ ∈ η := by
  obtain ⟨h1, F, hF, w, hw, hwl, rfl⟩ := mem_ubT.1 hξ
  have hsk := isElem_iff.1 hX
  have hs : SizeLt (power w) ν := hν.power (.mono (leC_of_subset (isTrans_Vs hl w hwl)) hlν)
  have hsf : SkF (Vs Λ) g c fun z => app (pfst (pfst (pfst z))) (psnd z) :=
    .app₂ hΛ hB (by prove_sk) (by prove_sk)
  have hpX : power w ∈ X := hsk.skF (SkF.power hΛ hB .id) hw
  obtain ⟨β, hβ, h2⟩ := hν.smallCard.bounded (a := sep (power w) fun v => app F v ∈ ν)
    (.mono (leC_of_subset fun z hz => ((mem_sep).1 hz).1) hs) (F := app F) (by prove_def)
    fun x hx => ((mem_sep).1 hx).2
  obtain ⟨u, hu, h3, h4⟩ := hsk.exists_mem hB
    (P := fun x u => u ∈ pfst (psnd x) ∧ ∀ v, v ∈ Vs Λ → v ∈ psnd (psnd x) →
      app (pfst x) v ∈ pfst (psnd x) → app (pfst x) v ∈ u) (by prove_sk)
    (hsk.opair _ _ hF (hsk.opair _ _ hνX hpX)) ⟨β, isTrans_Vs hΛ.1 _ (hX.1 ν hνX) β hβ, by
      simpa using ⟨hβ, fun v _ h5 h6 => h2 v ((mem_sep).2 ⟨mem_power.2 h5, h6⟩)⟩⟩
  simp only [pfst_opair, psnd_opair] at h3 h4
  have hXw : X ∩ w ∈ power w := mem_power.2 fun z hz => (mem_inter.1 hz).2
  exact ⟨u, hu, h3, h4 _ (isTrans_Vs hΛ.1 _ (hX.1 _ hpX) _ hXw) hXw h1⟩

/-- **Extensions that do not move `ν`.** The submodel `X` has a countable elementary extension `Y`
with the same trace on the elements of size less than `ν`, such that the set of the values
`F(Y ∩ w) < ν` for `F ∈ Y` and `w ∈ Y ∩ V_l` has the same order type as `Y ∩ ν`. -/
theorem ub_exists_fixed_one (hl : IsOrd l) (h : UbMeas ν D) (hX : IsElem (Vs Λ) g c X)
    (hXω : X ≼ᶜ omega) (hν : ν ∈ X) (hD : D ∈ X) (hVX : Vs l ∈ X) (hlν : SizeLt (Vs l) ν) :
    ∃ Y, (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ UbEnd ν X Y ∧ col (ubT l ν Y) ν ⊆ col Y ν := by
  have hνo : IsOrd ν := h.1.1.1.1
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  let S : V := sep (power (Vs Λ)) fun X => (IsElem (Vs Λ) g c X ∧ X ≼ᶜ omega) ∧ ν ∈ X ∧ D ∈ X ∧
    Vs l ∈ X
  have hS : ∀ X, X ∈ S ↔ (IsElem (Vs Λ) g c X ∧ X ≼ᶜ omega) ∧ ν ∈ X ∧ D ∈ X ∧ Vs l ∈ X := fun X =>
    (mem_sep).trans ⟨fun h => h.2, fun h => ⟨mem_power.2 h.1.1.1, h⟩⟩
  obtain ⟨f, hf, hf0, hf1⟩ := exists_dc (S := S) (s₀ := X)
    (R := fun _ x y => UbEnd ν x y ∧ col (ubT l ν x) ν ⊆ col y ν) (by prove_def)
    ((hS X).2 ⟨⟨hX, hXω⟩, hν, hD, hVX⟩) fun _ _ x hx => by
      obtain ⟨hx1, hx2, hx3, hx4⟩ := (hS x).1 hx
      have h1 : col (ubT l ν x) ν ≼ᶜ omega := by
        have h2 : SizeLt x ω₁ := hω₁.sizeLt_iff.2 hx1.2
        have h3 : SizeLt (repl (prod x x) fun p => app (pfst p) (x ∩ psnd p)) ω₁ :=
          SmallCard.repl (by prove_def) (hω₁.smallCard.prod h2 h2)
        rw [← hω₁.sizeLt_iff, col_eq]
        refine SmallCard.repl (by prove_def) (SmallCard.subset (fun z hz => ?_) h3)
        obtain ⟨-, F, hF, w, hw, -, rfl⟩ := mem_ubT.1 (mem_inter.1 hz).2
        exact (mem_repl).2 ⟨opair F w, opair_mem_prod.2 ⟨hF, hw⟩, by simp⟩
      obtain ⟨y, hy, hxy, h2⟩ := ub_exists_long hΛ hB h hx1.1 hx1.2 hx2 hx3 hνo.col.1 h1
      exact ⟨y, (hS y).2 ⟨hy, hxy.1 _ hx2, hxy.1 _ hx3, hxy.1 _ hx4⟩, hxy, h2⟩
  have hfS : ∀ n, n ∈ (omega : V) → app f n ∈ S := fun n hn => hf.app_mem hn
  obtain ⟨h1, h2⟩ := ub_bigU_end (Λ := Λ) (ν := ν) (f := f)
    (fun n hn => ((hS _).1 (hfS n hn)).1) fun n hn => (hf1 n hn).1
  have h3 := h2 ∅ empty_mem_omega
  rw [hf0] at h3
  refine ⟨_, h1, h3, fun t ht => ?_⟩
  obtain ⟨ξ, hξν, hξ, rfl⟩ := mem_col.1 ht
  obtain ⟨η, hη, hην, hξη⟩ := ub_exists_bound hΛ hB hl h.1 h1.1 (h3.1 _ hν) hlν hξ
  obtain ⟨n, hn, hηn⟩ := (mem_bigU).1 hη
  obtain ⟨hn1, hn2, hn3, hn4⟩ := (hS _).1 (hfS n hn)
  have h4 : ∀ z, z ∈ ubT l ν (bigU omega (app f)) → z ∈ η → z ∈ ubT l ν (app f n) := fun z hz hzη =>
    (h2 n hn).ubT_local hΛ hB hl h.1 hn1.1 h1.1 hn4 hlν hηn hην hz hzη
  have h5 : col (ubT l ν (bigU omega (app f))) ξ = col (ubT l ν (app f n)) ξ :=
    ub_col_congr (hνo.mem hξν) fun z hz => ⟨fun h6 => h4 z h6 ((hνo.mem hην).trans hz hξη),
      fun h6 => (h2 n hn).ubT_subset hl hn4 hlν z h6⟩
  rw [h5]
  exact ub_col_mono hνo (fun z hz _ => (h2 _ (succ_mem_omega hn)).1 z hz) _
    ((hf1 n hn).2 _ (mem_col.2 ⟨ξ, hξν, h4 ξ hξ hξη, rfl⟩))

/-- **Extensions that do not move a finite set of measurable cardinals.** Let `b ⊆ X` be a finite set
of inaccessible cardinals `ν > l` with measures `M(ν)`, for a function `M ∈ X`. The submodel `X` has a
countable elementary extension `Y` with the same trace on `V_l`, such that for every `ν ∈ b` the set of
the values `F(Y ∩ w) < ν` for `F ∈ Y` and `w ∈ Y ∩ V_l` has the same order type as `Y ∩ ν`. -/
theorem ub_exists_fixed (hl : IsOrd l) {b M : V} (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega)
    (hVX : Vs l ∈ X) (hMX : M ∈ X) (hb : b ∈ fins b) (hbX : b ⊆ X)
    (hbM : ∀ ν, ν ∈ b → l ∈ ν ∧ UbMeas ν (app M ν)) :
    ∃ Y, (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ X ⊆ Y ∧ (∀ z, z ∈ Y → z ∈ Vs l → z ∈ X) ∧
      ∀ ν, ν ∈ b → col (ubT l ν Y) ν ⊆ col Y ν := by
  suffices key : ∀ ρ, IsOrd ρ → ∀ b, b ∈ fins b → b ⊆ X → b ⊆ ρ →
      (∀ ν, ν ∈ b → l ∈ ν ∧ UbMeas ν (app M ν)) →
      ∃ Y, (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ X ⊆ Y ∧ (∀ z, z ∈ Y → z ∈ Vs l → z ∈ X) ∧
        ∀ ν, ν ∈ b → col (ubT l ν Y) ν ⊆ col Y ν from
    key Λ hΛ.1 b hb hbX (fun ν hν => by
      have h1 := (mem_Vs hΛ.1).1 (hX.1 ν (hbX ν hν))
      rwa [rk_ord (hbM ν hν).2.1.1.1.1] at h1) hbM
  intro ρ hρ
  refine mem_induction (P := fun ρ => IsOrd ρ → ∀ b, b ∈ fins b → b ⊆ X → b ⊆ ρ →
      (∀ ν, ν ∈ b → l ∈ ν ∧ UbMeas ν (app M ν)) →
      ∃ Y, (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ X ⊆ Y ∧ (∀ z, z ∈ Y → z ∈ Vs l → z ∈ X) ∧
        ∀ ν, ν ∈ b → col (ubT l ν Y) ν ⊆ col Y ν) (by prove_def)
    (fun ρ ih hρ b hb hbX hbρ hbM => ?_) ρ hρ
  by_cases h0 : ∃ ν, ν ∈ b
  swap
  · exact ⟨X, ⟨hX, hXω⟩, Subset.refl _, fun z hz _ => hz, fun ν hν => (h0 ⟨ν, hν⟩).elim⟩
  obtain ⟨ν, hν, hmax⟩ := ub_exists_max hb (fun ν hν => hρ.mem (hbρ ν hν)) h0
  have hνρ := hbρ ν hν
  have hνo := hρ.mem hνρ
  have hbs : b ∩ ν ⊆ b := fun z hz => (mem_inter.1 hz).1
  obtain ⟨Y, hY, hXY, hYl, hYb⟩ := ih ν hνρ hνo (b ∩ ν)
    (mem_fins_of_subset (fins_of_subset hb hbs) (Subset.refl _)) (Subset.trans hbs hbX) (fun z hz => (mem_inter.1 hz).2)
    fun ν' hν' => hbM ν' (hbs ν' hν')
  obtain ⟨hlν, hm⟩ := hbM ν hν
  have hsl := hm.1.sizeLt_Vs hlν
  have hνY : ν ∈ Y := hXY ν (hbX ν hν)
  have hVY := hXY _ hVX
  obtain ⟨Z, hZ, hYZ, h1⟩ := ub_exists_fixed_one hΛ hB hl hm hY.1 hY.2 hνY
    ((isElem_iff.1 hY.1).app_mem hΛ hB (hXY _ hMX) hνY) hVY hsl
  refine ⟨Z, hZ, Subset.trans hXY hYZ.1, fun z hz hzl => hYl z (hYZ.2 _ hVY hsl z hz hzl) hzl,
    fun ν' hν' => ?_⟩
  rcases (hρ.mem (hbρ ν' hν')).subset_iff hνo |>.1 (hmax ν' hν') with h2 | rfl
  · have h3 : ν' ∈ b ∩ ν := mem_inter.2 ⟨hν', h2⟩
    exact Subset.trans (ub_col_mono (hνo.mem h2) fun z hz hzν =>
      hYZ.ubT_local hΛ hB hl hm.1 hY.1 hZ.1 hVY hsl (hXY _ (hbX _ hν')) h2 hz hzν)
      (Subset.trans (hYb ν' h3) (ub_col_mono (hνo.mem h2) fun z hz _ => hYZ.1 z hz))
  · exact h1

end Alg

end Woodin2019
