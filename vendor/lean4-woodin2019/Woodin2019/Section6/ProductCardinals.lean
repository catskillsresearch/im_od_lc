module

public import Woodin2019.Section6.ProductUltrapower
public import SetModel.Suslin.TreeTypes

/-!
# The ultrapower at a singular limit of cardinals

Let `U` be a normal ultrafilter on `κ` and let `⟨l(α) : α < κ⟩` be an increasing and continuous sequence
of cardinals with supremum `λ`, such that `l(α)^κ ≤ l(α + 1)`.

* `IsNormalUF.ae_lim`: almost all ordinals are limit ordinals.
* `CofSeq`: the assumptions on the sequence.
* `CofSeq.jUlt_mem`: the ultrapower embedding maps `λ` to `λ`, so that `λ = sup j_U[λ]`.
* `CofSeq.cl_eq`: the sequence represents `λ` in the ultrapower.
* `CofSeq.cl_succ_eq`: the sequence of the successor cardinals of the `l(α)` represents `λ⁺`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {U κ l m μ : V}

/-- For a normal ultrafilter on `κ`, almost all ordinals are limit ordinals: otherwise the predecessor
is a regressive function that is not constant on a set in `U`. -/
theorem IsNormalUF.ae_lim (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsNormalUF U κ) :
    AE U κ fun α => IsLim α := by
  have hU' := hU.1.isCompleteUltrafilter (lemma1_17 hκ hω hU) hω
  by_contra h
  have h1 := (hU'.ae_not (P := fun α => IsLim α)).2 h
  have h0 : (∅ : V) ∈ κ := hκ.1.1.trans empty_mem_omega hω
  have h2 : AE U κ fun α => ∃ β, IsOrd β ∧ α = succ β := hU'.ae_mono
    (hU'.ae_and (P := fun α => ¬ IsLim α) (Q := fun α => (∅ : V) ∈ α) h1 (hU.2.1 ∅ h0)) fun α hα h => by
      rcases (hκ.1.1.mem hα).cases with rfl | h3 | h3
      · exact absurd h.2 (notMem_empty (∅ : V))
      · exact h3
      · exact absurd h3 h.1
  have hl : ∀ α, α ∈ κ → app (lam κ fun α => sUnion α) α = sUnion α := fun α hα => app_lam hα
  have h3 : ∀ β : V, IsOrd β → sUnion (succ β) = β := fun β hβ => sUnion_succ hβ.1
  obtain ⟨α₀, hα₀, h4⟩ := hU.2.2 (lam κ fun α => sUnion α) ((isFn_lam _).isFunc fun α hα => by
      rw [hl α hα]
      exact (isOrd_sUnion fun β hβ => hκ.1.1.mem (hκ.1.1.trans hβ hα)).mem_of_subset_of_mem hκ.1.1
        (fun x hx => by
          obtain ⟨β, hβ, h⟩ := mem_sUnion.1 hx
          exact (hκ.1.1.mem hα).trans h hβ) hα)
    (hU'.ae_mono h2 fun α hα ⟨β, hβ, h⟩ => by
      rw [hl α hα, h, h3 β hβ]; exact mem_succ.2 (.inr rfl))
  obtain ⟨α, hα, ⟨⟨β, hβ, rfl⟩, h5⟩, h6⟩ := hU'.ae_exists (hU'.ae_and (hU'.ae_and
    (P := fun α => ∃ β, IsOrd β ∧ α = succ β) (Q := fun α => app (lam κ fun α => sUnion α) α = α₀)
    h2 h4) (hU.2.1 _ (hκ.1.2.2 _ hα₀)))
  rw [hl _ hα, h3 β hβ] at h5
  subst h5
  exact mem_irrefl _ h6

/-- The ultrapower of an ordinal valued function is an ordinal. -/
theorem isOrd_cl {S f : V} (hU : IsCompleteUltrafilter U S) (hf : IsFn f S)
    (h : ∀ s, s ∈ S → IsOrd (app f s)) : IsOrd (cl U S f) := by
  have h1 : IsOrd (bigU S fun s => succ (app f s)) := isOrd_sUnion fun a ha => by
    obtain ⟨s, hs, rfl⟩ := (mem_repl (by prove_def)).1 ha; exact (h s hs).succ
  exact ((isEmbedding_jUlt hU).isOrd_iff.2 h1).mem ((cl_mem_jUlt_iff hU hf).2
    (hU.ae_of_forall fun s hs => (mem_bigU (by prove_def)).2 ⟨s, hs, mem_succ.2 (.inr rfl)⟩))

/-- An element of the ultrapower of `f` is represented by a function in the product of the sets
`f(s)`, if these sets are not empty. -/
theorem mem_cl_norm {S f y : V} (hU : IsCompleteUltrafilter U S) (hf : IsFn f S)
    (h : ∀ s, s ∈ S → ∃ x, x ∈ app f s) (hy : y ∈ cl U S f) :
    ∃ g, IsFn g S ∧ (∀ s, s ∈ S → app g s ∈ app f s) ∧ y = cl U S g := by
  obtain ⟨k, hk, h1, rfl⟩ := (mem_cl hU hf).1 hy
  obtain ⟨g, hg, h2⟩ := exists_fn (R := fun s x => x ∈ app f s ∧ (app k s ∈ app f s → x = app k s)) S
    fun s hs => by
      by_cases h3 : app k s ∈ app f s
      · exact ⟨_, h3, fun _ => rfl⟩
      · obtain ⟨x, hx⟩ := h s hs; exact ⟨x, hx, fun h4 => absurd h4 h3⟩
  exact ⟨g, hg, fun s hs => (h2 s hs).1, (cl_eq_iff hU hk hg).2
    (hU.ae_mono h1 fun s hs h3 => ((h2 s hs).2 h3).symm)⟩

/-- `l` is an increasing and continuous sequence of cardinals of length `κ` with supremum `μ`, such
that `l(α)^κ ≤ l(α + 1)`. -/
structure CofSeq (κ l μ : V) : Prop where
  isFn : IsFn l κ
  isCard : ∀ α, α ∈ κ → IsCard (app l α)
  omega_subset : ∀ α, α ∈ κ → omega ⊆ app l α
  mem : ∀ α β, β ∈ κ → α ∈ β → app l α ∈ app l β
  cont : ∀ α, α ∈ κ → IsLim α → ∀ x, x ∈ app l α → ∃ β, β ∈ α ∧ x ∈ app l β
  mem_iff : ∀ x, x ∈ μ ↔ ∃ α, α ∈ κ ∧ x ∈ app l α
  funcs_leC : ∀ α, α ∈ κ → funcs κ (app l α) ≼ᶜ app l (succ α)

namespace CofSeq

variable (h : CofSeq κ l μ)

include h

theorem isOrd : IsOrd μ := by
  have h1 : μ = sUnion (repl κ (app l)) := ext fun x => by
    rw [h.mem_iff, mem_sUnion]
    constructor
    · rintro ⟨α, hα, hx⟩; exact ⟨_, mem_repl_of_mem hα (by prove_def), hx⟩
    · rintro ⟨y, hy, hx⟩
      obtain ⟨α, hα, rfl⟩ := (mem_repl (by prove_def)).1 hy
      exact ⟨α, hα, hx⟩
  rw [h1]
  refine isOrd_sUnion fun a ha => ?_
  obtain ⟨α, hα, rfl⟩ := (mem_repl (by prove_def)).1 ha
  exact (h.isCard α hα).1

theorem app_mem (hκ : IsLim κ) {α : V} (hα : α ∈ κ) : app l α ∈ μ :=
  (h.mem_iff _).2 ⟨_, hκ.2.2 α hα, h.mem _ _ (hκ.2.2 α hα) (mem_succ.2 (.inr rfl))⟩

theorem subset (hκ : IsOrd κ) {α β : V} (hβ : β ∈ κ) (hαβ : α ⊆ β) (hα : α ∈ κ) :
    app l α ⊆ app l β := by
  rcases (hκ.mem hα).trichotomy (hκ.mem hβ) with h1 | rfl | h1
  · exact (h.isCard β hβ).1.1 _ (h.mem _ _ hβ h1)
  · exact fun _ h => h
  · exact (mem_irrefl _ (hαβ _ h1)).elim

variable (hκ : IsReg κ)

include hκ

/-- **The claim (4.3)** in the proof of Lemma 6.57: the ultrapower embedding maps `λ` into `λ`. An ordinal
`x < l(α)` has at most `l(α)^κ` functions from `κ` to `x`. -/
theorem jUlt_mem (hU : IsCompleteUltrafilter U κ) {x : V} (hx : x ∈ μ) : jUlt U κ x ∈ μ := by
  obtain ⟨α, hα, hx⟩ := (h.mem_iff x).1 hx
  have h1 := hκ.1.2.2 α hα
  have h2 := hκ.1.2.2 _ h1
  have hxO := (h.isCard α hα).1.mem hx
  have hO : IsOrd (jUlt U κ x) := (isEmbedding_jUlt hU).isOrd_iff.2 hxO
  have hsub : ∀ y, y ∈ x → y ∈ app l α := (h.isCard α hα).1.1 x hx
  have h3 : jUlt U κ x ≼ᶜ funcs κ (app l α) := by
    by_cases h0 : ∃ y, y ∈ x
    · obtain ⟨G, -, hG⟩ := exists_fn (jUlt U κ x) (R := fun y g => IsFunc g κ (app l α) ∧ y = cl U κ g)
        (fun y hy => by
          obtain ⟨g, hg, h3, h4⟩ := mem_cl_norm hU (isFn_constFn κ x)
            (fun s hs => by rw [app_constFn hs]; exact h0) hy
          exact ⟨g, hg.isFunc fun s hs => hsub _ (app_constFn (x := x) hs ▸ h3 s hs), h4⟩)
        (.and (by prove_def) (.eq (by prove_def) (dt_cl hU (by prove_def))))
      refine leC_of (F := app G) (fun y hy => mem_funcs.2 (hG y hy).1) fun y z hy hz h4 => ?_
      rw [(hG y hy).2, (hG z hz).2, h4]
    · have h4 : x = ∅ := ext fun y => ⟨fun hy => absurd ⟨y, hy⟩ h0, fun hy => absurd hy (notMem_empty y)⟩
      refine leC_of_subset fun y hy => ?_
      obtain ⟨g, hg, h5, -⟩ := (mem_cl hU (isFn_constFn κ x)).1 hy
      obtain ⟨s, hs, h6⟩ := hU.ae_exists h5
      rw [app_constFn hs] at h6
      exact absurd ⟨_, h6⟩ h0
  refine (h.mem_iff _).2 ⟨_, h2, (hO.mem_or_subset (h.isCard _ h2).1).resolve_right fun h4 => ?_⟩
  exact (h.isCard _ h2).2 _ (h.mem _ _ h2 (mem_succ.2 (.inr rfl)))
    ((leC_of_subset h4).trans (h3.trans (h.funcs_leC α hα)))

variable (hω : omega ∈ κ) (hU : IsNormalUF U κ)

include hω hU

/-- **The claim (4.3)** in the proof of Lemma 6.57: the sequence represents its supremum `λ` in the
ultrapower. If `g(α) < l(α)` for almost all `α`, then by continuity `g(α) < l(β)` for some `β < α`, and by
normality one `β` works for almost all `α`. -/
theorem cl_eq : cl U κ l = μ := by
  have hU' := hU.1.isCompleteUltrafilter (lemma1_17 hκ hω hU) hω
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨g, hg, h1, rfl⟩ := (mem_cl hU' h.isFn).1 hx
    have h2 : AE U κ fun α => ∃ β, β ∈ α ∧ app g α ∈ app l β := hU'.ae_mono
      (hU'.ae_and (P := fun α => app g α ∈ app l α) (Q := fun α => IsLim α) h1 (hU.ae_lim hκ hω))
      fun α hα h2 => h.cont α hα h2.2 _ h2.1
    obtain ⟨r, hr, h3⟩ := exists_fn κ (R := fun α β => β ∈ κ ∧ ((∃ β, β ∈ α ∧ app g α ∈ app l β) →
      β ∈ α ∧ app g α ∈ app l β)) (fun α hα => by
        by_cases h3 : ∃ β, β ∈ α ∧ app g α ∈ app l β
        · obtain ⟨β, hβ, h4⟩ := h3; exact ⟨β, hκ.1.1.trans hβ hα, fun _ => ⟨hβ, h4⟩⟩
        · exact ⟨α, hα, fun h4 => absurd h4 h3⟩) (by prove_def)
    obtain ⟨β, hβ, h4⟩ := hU.2.2 r (hr.isFunc fun α hα => (h3 α hα).1)
      (hU'.ae_mono h2 fun α hα h4 => ((h3 α hα).2 h4).1)
    have h5 : cl U κ g ∈ jUlt U κ (app l β) := (cl_mem_jUlt_iff hU' hg).2
      (hU'.ae_mono (hU'.ae_and (P := fun α => ∃ β, β ∈ α ∧ app g α ∈ app l β)
        (Q := fun α => app r α = β) h2 h4) fun α hα h5 => h5.2 ▸ ((h3 α hα).2 h5.1).2)
    exact h.isOrd.trans h5 (h.jUlt_mem hκ hU' (h.app_mem hκ.1 hβ))
  · obtain ⟨α, hα, h1⟩ := (h.mem_iff x).1 hx
    have hO := isOrd_cl hU' h.isFn fun s hs => (h.isCard s hs).1
    have hxO := h.isOrd.mem hx
    have h2 : jUlt U κ x ∈ cl U κ l := (cl_mem_cl_iff hU' h.isFn (isFn_constFn κ x)).2
      (hU'.ae_mono (hU.2.1 α hα) fun β hβ h2 => by
        rw [app_constFn hβ]; exact h.subset hκ.1.1 hβ ((hκ.1.1.mem hβ).1 _ h2) hα _ h1)
    exact hxO.mem_of_subset_of_mem hO ((isEmbedding_jUlt hU').subset_map hxO) h2

/-- If every element of `m(α)` has size at most `l(α)`, then every element of `[m]` has size at most
`[l] = λ`. -/
theorem leC_of_mem_cl (hm : IsFn m κ) (hlm : ∀ α, α ∈ κ → app l α ∈ app m α)
    (hml : ∀ α β, α ∈ κ → β ∈ app m α → β ≼ᶜ app l α) {x : V} (hx : x ∈ cl U κ m) : x ≼ᶜ μ := by
  have hU' := hU.1.isCompleteUltrafilter (lemma1_17 hκ hω hU) hω
  have hcl : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => cl U κ (f c) := fun hf => dt_cl hU' hf
  have h0 : ∀ α, α ∈ κ → ∃ x, x ∈ app m α := fun α hα => ⟨_, hlm α hα⟩
  have hle := h.cl_eq hκ hω hU
  obtain ⟨g, hg, hgm, rfl⟩ := mem_cl_norm hU' hm h0 hx
  obtain ⟨E, -, hE⟩ := exists_fn κ (R := fun α e => IsInj e (app g α) (app l α))
    (fun α hα => hml α _ hα (hgm α hα)) (by prove_def)
  obtain ⟨K, -, hK⟩ := exists_fn (cl U κ g) (R := fun y k => IsFn k κ ∧
    (AE U κ fun α => app k α ∈ app g α) ∧ y = cl U κ k) (fun y hy => (mem_cl hU' hg).1 hy)
    (.and (by prove_def) (.and (by prove_def) (.eq (by prove_def) (hcl (by prove_def)))))
  have hl : ∀ y α, α ∈ κ → app (lam κ fun α => app (app E α) (app (app K y) α)) α =
    app (app E α) (app (app K y) α) := fun y α hα => app_lam hα
  have hF : ∀ y, IsFn (lam κ fun α => app (app E α) (app (app K y) α)) κ := fun y => isFn_lam _
  refine leC_of (F := fun y => cl U κ (lam κ fun α => app (app E α) (app (app K y) α)))
    (fun y hy => ?_) (fun y z hy hz h2 => ?_) (hcl (by prove_def))
  · rw [← hle]
    refine (cl_mem_cl_iff hU' h.isFn (hF y)).2 (hU'.ae_mono (hK y hy).2.1 fun α hα h2 => ?_)
    rw [hl y α hα]; exact (hE α hα).1.app_mem h2
  · obtain ⟨h3, h4, h5⟩ := hK y hy
    obtain ⟨h6, h7, h8⟩ := hK z hz
    rw [h5, h8]
    refine (cl_eq_iff hU' h3 h6).2 (hU'.ae_mono (hU'.ae_and (hU'.ae_and
      (P := fun α => app (app K y) α ∈ app g α) (Q := fun α => app (app K z) α ∈ app g α) h4 h7)
      ((cl_eq_iff hU' (hF y) (hF z)).1 h2)) fun α hα h9 => ?_)
    obtain ⟨h9, h10⟩ := h9
    rw [hl y α hα, hl z α hα] at h10
    exact (hE α hα).2 _ _ h9.1 h9.2 h10

/-- If the `m(α)` are regular cardinals above `l(α)`, then `[m]` has more than `λ` elements: for `λ` many
functions `g_ξ` in the product of the `m(α)` there is one that is above `g_ξ(α)` for all `ξ < l(α)`. -/
theorem not_cl_leC (hm : IsFn m κ) (hmr : ∀ α, α ∈ κ → IsReg (app m α))
    (hlm : ∀ α, α ∈ κ → app l α ∈ app m α) : ¬ cl U κ m ≼ᶜ μ := by
  have hU' := hU.1.isCompleteUltrafilter (lemma1_17 hκ hω hU) hω
  have hcl : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => cl U κ (f c) := fun hf => dt_cl hU' hf
  have h0 : ∀ α, α ∈ κ → ∃ x, x ∈ app m α := fun α hα => ⟨_, hlm α hα⟩
  rintro ⟨j, hj, hinj⟩
  obtain ⟨G, -, hG⟩ := exists_fn μ (R := fun ξ g => IsFn g κ ∧ (∀ α, α ∈ κ → app g α ∈ app m α) ∧
    ∀ y, y ∈ cl U κ m → app j y = ξ → y = cl U κ g) (fun ξ _ => by
      by_cases h3 : ∃ y, y ∈ cl U κ m ∧ app j y = ξ
      · obtain ⟨y, hy, rfl⟩ := h3
        obtain ⟨g, hg, hgm, h4⟩ := mem_cl_norm hU' hm h0 hy
        exact ⟨g, hg, hgm, fun z hz h5 => (hinj _ _ hz hy h5).trans h4⟩
      · exact ⟨l, h.isFn, hlm, fun y hy h4 => absurd ⟨y, hy, h4⟩ h3⟩)
    (.and (by prove_def) (.and (by prove_def) (.all (.imp (.mem (by prove_def) (hcl (by prove_def)))
      (.imp (by prove_def) (.eq (by prove_def) (hcl (by prove_def))))))))
  obtain ⟨b, hb, hb'⟩ := exists_fn κ (R := fun α b => b ∈ app m α ∧ ∀ ξ, ξ ∈ app l α →
    app (app G ξ) α ∈ b) (fun α hα => (hmr α hα).exists_bound (hlm α hα) (.refl _)
      (F := fun ξ => app (app G ξ) α) fun ξ hξ => (hG ξ ((h.mem_iff ξ).2 ⟨α, hα, hξ⟩)).2.1 α hα)
    (by prove_def)
  have h3 : cl U κ b ∈ cl U κ m := (cl_mem_cl_iff hU' hm hb).2 (hU'.ae_of_forall
    fun α hα => (hb' α hα).1)
  have h4 := hj.app_mem h3
  obtain ⟨h5, -, h6⟩ := hG _ h4
  obtain ⟨β, hβ, h7⟩ := (h.mem_iff _).1 h4
  refine mem_irrefl (cl U κ b) ((congrArg (· ∈ cl U κ b) (h6 _ h3 rfl)).mpr
    ((cl_mem_cl_iff hU' hb h5).2 (hU'.ae_mono (hU.2.1 β hβ) fun α hα h8 => (hb' α hα).2 _
      (h.subset hκ.1.1 hα ((hκ.1.1.mem hα).1 _ h8) hβ _ h7))))

/-- **The claim (4.4)** in the proof of Lemma 6.57: if `m(α)` is a regular cardinal and is the successor
cardinal of `l(α)`, then the sequence `m` represents `λ⁺`. -/
theorem cl_succ_eq (hm : IsFn m κ) (hmr : ∀ α, α ∈ κ → IsReg (app m α))
    (hlm : ∀ α, α ∈ κ → app l α ∈ app m α) (hml : ∀ α β, α ∈ κ → β ∈ app m α → β ≼ᶜ app l α) :
    cl U κ m = cardSucc μ := by
  have hU' := hU.1.isCompleteUltrafilter (lemma1_17 hκ hω hU) hω
  have hO : IsOrd (cl U κ m) := isOrd_cl hU' hm fun α hα => (hmr α hα).1.1
  obtain ⟨β, hβ⟩ := hκ.1.2.1
  have h3 : omega ≼ᶜ μ := leC_of_subset fun n hn =>
    (h.mem_iff n).2 ⟨β, hβ, h.omega_subset β hβ n hn⟩
  refine ext fun x => ⟨fun hx => ((cardSucc_spec h3).2 x).2 ⟨hO.mem hx, h.leC_of_mem_cl hκ hω hU hm hlm hml hx⟩, fun hx => ?_⟩
  obtain ⟨h4, h5⟩ := ((cardSucc_spec h3).2 x).1 hx
  exact (h4.mem_or_subset hO).resolve_right fun h6 => h.not_cl_leC hκ hω hU hm hmr hlm ((leC_of_subset h6).trans h5)

end CofSeq

end Woodin2019
