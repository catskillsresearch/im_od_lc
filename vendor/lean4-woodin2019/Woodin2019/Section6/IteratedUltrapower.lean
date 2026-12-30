module

public import Woodin2019.Section6.IteratedUltrapowerMeasure
public import SetModel.Determinacy.CodedModels

/-!
# The iterates of a model by a normal measure

Let `U ∈ N` be a normal measure on `κ` in the inner model `N`. The iterates `(M_n, U_n)`, for `n ≤ ω`, of
`(N, U)` are given by `M_0 = N`, `M_{n+1} = Ult₀(M_n, U_n)` with `U_{n+1}` the image of `U_n`, and by the
transitive collapse `M_ω` of the direct limit.

* `IsIteration N U κ M i`: the classes `M n`, for `n ≤ ω`, with the embeddings `i m n : M m → M n`, are the
  iterates of `(N, U)`. The natural numbers here are those of `V`.
* `critS i κ`: the critical sequence `⟨κ_n : n < ω⟩`, where `κ_n` is the image of `κ` in `M_n`.
* `IsIteration.map_eq`: `i m n` fixes the ordinals below `κ_m`.
* `IsIteration.exists_rep`: every element of `M_n` is `i 0 n (f)(⟨κ_0, …, κ_{m-1}⟩)` for some `m ≤ n` and a
  function `f ∈ N`.
* `IsIteration.mem_iff`: `⟨κ_0, …, κ_{m-1}⟩ ∈ i 0 n (T)` if and only if `U` has an element `A` such that every
  increasing sequence of length `m` of elements of `A` belongs to `T`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

/-- The classes `M n` and the maps `i m n : M m → M n`, for `m ≤ n ≤ ω`, are the iterates of `(N, U)` and the
iterated ultrapower embeddings, where `U` is a normal measure on `κ` in `N`. -/
structure IsIteration {V : Type u} [L.Structure V] [IsZF V] (N : V → Prop) (U κ : V) (M : V → V → Prop)
    (i : V → V → V → V) : Prop where
  def_M : DP fun c : Fin 2 → V => M (c 0) (c 1)
  def_i : DT fun c : Fin 3 → V => i (c 0) (c 1) (c 2)
  mem : N U
  isOrd : IsOrd κ
  zero : ∀ x, M ∅ x ↔ N x
  trans : ∀ n, n ∈ succ (omega : V) → ∀ x y, M n x → y ∈ x → M n y
  emb : ∀ n, n ∈ succ (omega : V) → ∀ m, m ∈ succ n → IsClassEmb (i m n) (M m) (M n)
  refl : ∀ n, n ∈ succ (omega : V) → ∀ x, M n x → i n n x = x
  comp : ∀ n, n ∈ succ (omega : V) → ∀ m, m ∈ succ n → ∀ k, k ∈ succ m → ∀ x, M k x →
    i m n (i k m x) = i k n x
  ult : ∀ n, n ∈ (omega : V) → IsMeasUlt (M n) (i ∅ n U) (i ∅ n κ) (i n (succ n)) (M (succ n))
  limit : ∀ y, M omega y → ∃ n x, n ∈ (omega : V) ∧ M n x ∧ y = i n omega x

/-- The critical sequence of an iteration: the function `n ↦ i 0 n (κ)` on `ω`. -/
noncomputable def critS {V : Type u} [L.Structure V] [IsZF V] (i : V → V → V → V) (κ : V) : V :=
  lam omega fun n => i ∅ n κ

namespace IsIteration

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {U κ A T k l m n x : V} {M : V → V → Prop}
  {i : V → V → V → V}

section Order

theorem mem_succ_of_mem_omega (hn : n ∈ (omega : V)) : n ∈ succ (omega : V) := mem_succ.2 (.inl hn)

theorem omega_mem_succ : (omega : V) ∈ succ (omega : V) := mem_succ.2 (.inr rfl)

theorem isOrd_of_mem_succ_omega (hn : n ∈ succ (omega : V)) : IsOrd n := isOrd_omega.succ.mem hn

theorem empty_mem_succ (hn : n ∈ succ (omega : V)) : ∅ ∈ succ n :=
  ((isOrd_empty).mem_succ_iff (isOrd_of_mem_succ_omega hn)).2 fun _ h => (notMem_empty _ h).elim

theorem mem_succ_trans (hn : n ∈ succ (omega : V)) (hm : m ∈ succ n) (hk : k ∈ succ m) : k ∈ succ n := by
  have hnO := isOrd_of_mem_succ_omega hn
  have hmO := hnO.succ.mem hm
  exact ((hmO.succ.mem hk).mem_succ_iff hnO).2 (Subset.trans (((hmO.succ.mem hk).mem_succ_iff hmO).1 hk)
    ((hmO.mem_succ_iff hnO).1 hm))

theorem mem_succ_omega_of (hn : n ∈ succ (omega : V)) (hm : m ∈ succ n) : m ∈ succ (omega : V) :=
  mem_succ_trans omega_mem_succ hn hm

end Order

variable (h : IsIteration N U κ M i)

include h

theorem dp {r : ℕ} {f g : (Fin r → V) → V} (hf : DT f) (hg : DT g) : DP fun c => M (f c) (g c) :=
  DP.comp₂ h.def_M hf hg

theorem dt {r : ℕ} {f g k : (Fin r → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) :
    DT fun c => i (f c) (g c) (k c) :=
  h.def_i.subst (t := fun j => ![f, g, k] j) fun j => by fin_cases j <;> assumption

theorem emb_zero (hn : n ∈ succ (omega : V)) : IsClassEmb (i ∅ n) N (M n) := by
  have h1 : M ∅ = N := funext fun x => propext (h.zero x)
  exact h1 ▸ h.emb n hn ∅ (empty_mem_succ hn)

variable (hN : IsInnerModel N)

include hN

theorem isInnerModel (hn : n ∈ succ (omega : V)) : IsInnerModel (M n) :=
  (h.emb_zero hn).isInnerModel hN (h.dp (.const _) (.var 0)) (h.trans n hn)

omit hN in
theorem map_zero (hx : N x) : i ∅ ∅ x = x := h.refl ∅ (mem_succ_of_mem_omega empty_mem_omega) x ((h.zero x).2 hx)

theorem κ_mem : N κ := hN.ord _ h.isOrd

/-- `M_1` is the ultrapower of `N` by `U`. -/
theorem ult_zero : IsMeasUlt N U κ (i ∅ (succ ∅)) (M (succ ∅)) := by
  have h1 := h.ult ∅ empty_mem_omega
  rw [h.map_zero h.mem, h.map_zero (h.κ_mem hN)] at h1
  have h2 : M ∅ = N := funext fun x => propext (h.zero x)
  exact h2 ▸ h1

/-- `κ_n` is an ordinal. -/
theorem isOrd_crit (hn : n ∈ succ (omega : V)) : IsOrd (i ∅ n κ) :=
  ((h.emb_zero hn).isOrd_iff hN (h.isInnerModel hN hn) (h.κ_mem hN)).2 h.isOrd

theorem omega_mem : omega ∈ κ := by
  have h1 := (h.ult ∅ empty_mem_omega).omega_mem (h.isInnerModel hN (mem_succ_of_mem_omega empty_mem_omega))
  rwa [h.map_zero (h.κ_mem hN)] at h1

/-- The critical points are increasing. -/
theorem crit_lt (hm : m ∈ succ (omega : V)) (hn : n ∈ m) : i ∅ n κ ∈ i ∅ m κ := by
  have hmO := isOrd_of_mem_succ_omega hm
  have hnω : n ∈ (omega : V) := by
    rcases mem_succ.1 hm with h1 | rfl
    · exact isOrd_omega.trans hn h1
    · exact hn
  have hn' := succ_mem_omega hnω
  have h1 := (h.ult n hnω).crit_mem (h.isInnerModel hN (mem_succ_of_mem_omega hnω))
  have h2 : i n (succ n) (i ∅ n κ) = i ∅ (succ n) κ := h.comp _ (mem_succ_of_mem_omega hn') n
    (mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))) ∅ (empty_mem_succ (mem_succ_of_mem_omega hnω)) κ
      ((h.zero κ).2 (h.κ_mem hN))
  have hsm : succ n ∈ succ m := ((isOrd_of_mem_omega hn').mem_succ_iff hmO).2 fun z hz =>
    (mem_succ.1 hz).elim (hmO.trans · hn) (· ▸ hn)
  have h3 : i (succ n) m (i ∅ (succ n) κ) = i ∅ m κ := h.comp m hm _ hsm ∅
    (empty_mem_succ (mem_succ_of_mem_omega hn')) κ ((h.zero κ).2 (h.κ_mem hN))
  rw [← h3]
  exact (h.emb m hm _ hsm).subset_map (h.isInnerModel hN (mem_succ_of_mem_omega hn'))
    (h.isInnerModel hN hm) (h.isOrd_crit hN (mem_succ_of_mem_omega hn')) _ (h2 ▸ h1)

theorem crit_subset (hm : m ∈ succ (omega : V)) (hn : n ∈ succ m) : i ∅ n κ ⊆ i ∅ m κ := by
  rcases mem_succ.1 hn with h1 | rfl
  · exact (h.isOrd_crit hN hm).1 _ (h.crit_lt hN hm h1)
  · exact Subset.refl _

theorem omega_mem_crit (hn : n ∈ succ (omega : V)) : omega ∈ i ∅ n κ :=
  (h.emb_zero hn).subset_map hN (h.isInnerModel hN hn) h.isOrd _ (h.omega_mem hN)

/-- The embedding `i m n` fixes the ordinals below `κ_m`. -/
theorem map_eq (hn : n ∈ succ (omega : V)) (hm : m ∈ succ n) (hmω : m ∈ (omega : V)) {α : V}
    (hα : α ∈ i ∅ m κ) : i m n α = α := by
  have hd := fun {r : ℕ} {f g k : (Fin r → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) => h.dt hf hg hk
  have hmω' := mem_succ_of_mem_omega hmω
  have hmM := h.isInnerModel hN hmω'
  have hαO : ∀ {α}, α ∈ i ∅ m κ → IsOrd α := (h.isOrd_crit hN hmω').mem
  have hα' : ∀ {α}, α ∈ i ∅ m κ → M m α := fun hα => hmM.ord _ (hαO hα)
  -- the finite stages
  have h1 : ∀ n, n ∈ (omega : V) → m ∈ succ n → ∀ α, α ∈ i ∅ m κ → i m n α = α := fun n hn => by
    refine omega_induction (P := fun n => m ∈ succ n → ∀ α, α ∈ i ∅ m κ → i m n α = α) (by prove_def)
      (fun h1 α hα => ?_) (fun k hk ih h1 α hα => ?_) hn
    · obtain rfl : m = ∅ := (mem_succ.1 h1).elim (fun h => (notMem_empty _ h).elim) id
      exact h.refl _ hmω' α (hα' hα)
    · rcases mem_succ.1 h1 with h2 | rfl
      · have hk' := mem_succ_of_mem_omega hk
        rw [← h.comp _ (mem_succ_of_mem_omega (succ_mem_omega hk)) k (mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))
          m h2 α (hα' hα), ih h2 α hα]
        exact (h.ult k hk).crit.2.1 α (h.crit_subset hN hk' h2 α hα)
      · exact h.refl _ hmω' α (hα' hα)
  rcases mem_succ.1 hn with hn | rfl
  · exact h1 n hn hm α hα
  · -- the limit stage
    refine mem_induction (P := fun α => α ∈ i ∅ m κ → i m omega α = α) (by prove_def) (fun α ih hα =>
      SetModel.ext fun z => ?_) α hα
    have hmω₁ := mem_succ_of_mem_omega (n := m) hmω
    have hmem : ∀ {x}, x ∈ α → x ∈ i ∅ m κ := fun hx => (h.isOrd_crit hN hmω').trans hx hα
    constructor
    · intro hz
      obtain ⟨k, x, hk, hx, rfl⟩ := h.limit z (h.trans _ hn _ _
        ((h.emb _ hn m hm).mem _ (hα' hα)) hz)
      -- a common stage
      obtain ⟨l, hl, hkl, hml⟩ : ∃ l, l ∈ (omega : V) ∧ k ∈ succ l ∧ m ∈ succ l := by
        have hkO := isOrd_of_mem_omega hk
        have hmO := isOrd_of_mem_omega hmω
        rcases hkO.mem_or_subset hmO with h2 | h2
        · exact ⟨m, hmω, mem_succ.2 (.inl h2), mem_succ.2 (.inr rfl)⟩
        · exact ⟨k, hk, mem_succ.2 (.inr rfl), (hmO.mem_succ_iff hkO).2 h2⟩
      have hl' := mem_succ_of_mem_omega hl
      have hlω : l ∈ succ (omega : V) := hl'
      have h2 := h.comp omega hn l hl' k hkl x hx
      have h3 := h.comp omega hn l hl' m hml α (hα' hα)
      have hy : M l (i k l x) := (h.emb l hl' k hkl).mem x hx
      rw [h1 l hl hml α hα] at h3
      rw [← h2, ← h3] at hz
      have h4 := ((h.emb _ hn l hl').mem_iff (h.isInnerModel hN hl') (h.isInnerModel hN hn) hy
        ((h.isInnerModel hN hl').ord _ (hαO hα))).1 hz
      have h5 := h.comp omega hn l hl' m hml _ (hα' (hmem h4))
      rw [h1 l hl hml _ (hmem h4), ih _ h4 (hmem h4)] at h5
      rw [← h2, h5]
      exact h4
    · intro hz
      rw [← ih z hz (hmem hz)]
      exact ((h.emb _ hn m hm).mem_iff hmM (h.isInnerModel hN hn) (hα' (hmem hz)) (hα' hα)).2 hz

/-- `i m n` fixes the finite sequences of ordinals below `κ_m`. -/
theorem map_FinSeq (hn : n ∈ succ (omega : V)) (hm : m ∈ succ n) (hmω : m ∈ (omega : V)) {t : V}
    (ht : t ∈ FinSeq (i ∅ m κ)) : i m n t = t :=
  have hm' := mem_succ_of_mem_omega hmω
  (h.emb n hn m hm).map_FinSeq (h.isInnerModel hN hm') (h.isInnerModel hN hn) (h.isOrd_crit hN hm')
    (h.omega_mem_crit hN hm') (fun _ hξ => h.map_eq hN hn hm hmω hξ) ht

omit hN in
theorem app_critS (hn : n ∈ (omega : V)) : app (critS i κ) n = i ∅ n κ :=
  app_lam hn (h.dt (.const _) (.var 0) (.const _))

/-- The first `m` critical points form an increasing sequence of ordinals below `κ_m`. -/
theorem rst_mem (hm : m ∈ (omega : V)) : IsFunc (rst (critS i κ) m) m (i ∅ m κ) ∧
    rst (critS i κ) m ∈ FinSeq (i ∅ m κ) ∧ dom (rst (critS i κ) m) = m ∧
      ∀ k, k ∈ m → app (rst (critS i κ) m) k = i ∅ k κ := by
  have hsub := isOrd_omega.1 m hm
  have hfn : IsFn (critS i κ) omega := isFn_lam _ (h.dt (.const _) (.var 0) (.const _))
  have h1 : ∀ k, k ∈ m → app (rst (critS i κ) m) k = i ∅ k κ := fun k hk => by
    rw [hfn.app_rst hsub hk, h.app_critS (hsub k hk)]
  have h2 : IsFunc (rst (critS i κ) m) m (i ∅ m κ) := (hfn.rst hsub).isFunc fun k hk => by
    rw [h1 k hk]; exact h.crit_lt hN (mem_succ_of_mem_omega hm) hk
  exact ⟨h2, mem_FinSeq.2 ⟨m, hm, h2⟩, h2.dom_eq, h1⟩

/-- The critical point `κ_m` belongs to the image of every element of `U_k` under `i k n`, for
`k ≤ m < n`. -/
theorem crit_mem_map' (hn : n ∈ succ (omega : V)) (hm : m ∈ n) (hk : k ∈ succ m) (hA : A ∈ i ∅ k U) :
    i ∅ m κ ∈ i k n A := by
  have hnO := isOrd_of_mem_succ_omega hn
  have hmω : m ∈ (omega : V) := by
    rcases mem_succ.1 hn with h1 | rfl
    · exact isOrd_omega.trans hm h1
    · exact hm
  have hm' := succ_mem_omega hmω
  have hmω' := mem_succ_of_mem_omega hmω
  have hmω₁ := mem_succ_of_mem_omega hm'
  have hkω := mem_succ_omega_of hmω' hk
  have hUM : ∀ {l}, l ∈ succ (omega : V) → M l (i ∅ l U) := fun hl => (h.emb_zero hl).mem _ h.mem
  have hAN : M k A := h.trans _ hkω _ _ (hUM hkω) hA
  have hu := h.ult m hmω
  have hmm : m ∈ succ (succ m) := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
  have h1 : i k m A ∈ i ∅ m U := by
    rw [← h.comp _ hmω' k hk ∅ (empty_mem_succ hkω) U ((h.zero U).2 h.mem)]
    exact ((h.emb _ hmω' k hk).mem_iff (h.isInnerModel hN hkω) (h.isInnerModel hN hmω') hAN (hUM hkω)).2 hA
  have h2 := (hu.mem_iff _ ((h.emb _ hmω' k hk).mem _ hAN) (hu.subset _ h1)).1 h1
  rw [h.comp _ hmω₁ m hmm k hk A hAN] at h2
  have hsm : succ m ∈ succ n := ((isOrd_of_mem_omega hm').mem_succ_iff hnO).2 fun z hz =>
    (mem_succ.1 hz).elim (hnO.trans · hm) (· ▸ hm)
  have hks : k ∈ succ (succ m) := mem_succ.2 (.inl hk)
  have h3 := ((h.emb n hn _ hsm).mem_iff (h.isInnerModel hN hmω₁) (h.isInnerModel hN hn)
    ((h.isInnerModel hN hmω₁).ord _ (h.isOrd_crit hN hmω')) ((h.emb _ hmω₁ k hks).mem _ hAN)).2 h2
  rwa [h.map_eq hN hn hsm hm' (h.crit_lt hN hmω₁ (mem_succ.2 (.inr rfl))),
    h.comp n hn _ hsm k hks A hAN] at h3

/-- The critical point `κ_m` belongs to the image of every element of `U` under `i 0 n`, for `m < n`. -/
theorem crit_mem_map (hn : n ∈ succ (omega : V)) (hm : m ∈ n) (hA : A ∈ U) : i ∅ m κ ∈ i ∅ n A := by
  have hnO := isOrd_of_mem_succ_omega hn
  exact h.crit_mem_map' hN hn hm (((isOrd_empty).mem_succ_iff (hnO.mem hm)).2 fun _ h =>
    (notMem_empty _ h).elim) (by rwa [h.map_zero h.mem])

theorem rst_mem_incS (hn : n ∈ succ (omega : V)) (hm : m ∈ (omega : V)) (hmn : m ∈ succ n) (hA : A ∈ U) :
    rst (critS i κ) m ∈ incS (i ∅ n A) m := by
  obtain ⟨h1, -, h2, h3⟩ := h.rst_mem hN hm
  have hnO := isOrd_of_mem_succ_omega hn
  have hmO := isOrd_of_mem_omega hm
  refine mem_incS.2 ⟨mem_FinSeq.2 ⟨m, hm, h1.isFn.isFunc fun k hk => ?_⟩, h2, fun k hk l hl => ?_⟩
  · rw [h3 k hk]
    exact h.crit_mem_map hN hn ((hmO.mem_succ_iff hnO).1 hmn _ hk) hA
  · rw [h3 k hk, h3 l (hmO.trans hl hk)]
    exact h.crit_lt hN (mem_succ_of_mem_omega (isOrd_omega.trans hk hm)) hl

/-- The theorem of Łoś for the iterates: the sequence `⟨κ_0, …, κ_{m-1}⟩` belongs to `i 0 n (T)` if and only
if every increasing sequence of length `m` of elements of some `A ∈ U` belongs to `T`. -/
theorem mem_iff (hn : n ∈ succ (omega : V)) (hm : m ∈ (omega : V)) (hmn : m ∈ succ n) (hT : N T) :
    rst (critS i κ) m ∈ i ∅ n T ↔ ∃ A, A ∈ U ∧ ∀ s, s ∈ incS A m → s ∈ T := by
  have hE := h.emb_zero hn
  have hM := h.isInnerModel hN hn
  have h0 := h.ult_zero hN
  have hmN := hN.trans _ _ hN.omega hm
  have hfix : i ∅ n m = m := by
    refine h.map_eq hN hn (empty_mem_succ hn) empty_mem_omega ?_
    rw [h.map_zero (h.κ_mem hN)]
    exact h.isOrd.trans hm (h.omega_mem hN)
  -- the statement that all sequences of `A` belong to `T` transfers to `M_n`
  have key : ∀ A T, A ∈ U → N T → (∀ s, s ∈ incS A m → s ∈ T) → rst (critS i κ) m ∈ i ∅ n T :=
    fun A T hA hT h1 => by
      have h2 := (hE.d1_iff hN hM (P := fun A (c : Fin 3 → A) => ∀ s, s ∈ incS (c 0) (c 1) → s ∈ c 2)
        (by prove_s1) ![A, m, T] fun j => by
          fin_cases j <;> [exact hN.trans _ _ h.mem hA; exact hmN; exact hT]).2 h1
      refine h2 _ ?_
      change _ ∈ incS (i ∅ n A) (i ∅ n m)
      rw [hfix]
      exact h.rst_mem_incS hN hn hm hmn hA
  refine ⟨fun h1 => ?_, fun ⟨A, hA, h1⟩ => key A T hA hT h1⟩
  obtain ⟨A, hA, h2⟩ := h0.exists_homogeneous hN hT
  rcases h2 m hm with h3 | h3
  · exact ⟨A, hA, h3⟩
  · have hFN : N (FinSeq κ) := hN.s1T_mem₄ (F := fun _ a _ _ _ => FinSeq a) (by prove_s1) (h.κ_mem hN)
      (h.κ_mem hN) (h.κ_mem hN) (h.κ_mem hN)
    have h4 := key A (FinSeq κ \ T) hA (hN.sdiff hFN hT) fun s hs => mem_sdiff.2
      ⟨FinSeq_mono (h0.subset A hA) _ (mem_incS.1 hs).1, h3 s hs⟩
    rw [hE.map_s1T₄ hN hM (F := fun _ a b _ _ => a \ b) (.sdiff (by prove_s1) (by prove_s1)) hFN hT hFN
      hFN] at h4
    exact ((mem_sdiff.1 h4).2 h1).elim

theorem FinSeq_mem : N (FinSeq κ) := hN.s1T_mem₄ (F := fun _ a _ _ _ => FinSeq a) (by prove_s1) (h.κ_mem hN)
  (h.κ_mem hN) (h.κ_mem hN) (h.κ_mem hN)

/-- Every element of `M_n`, for `n < ω`, is `i 0 n (f)(⟨κ_0, …, κ_{n-1}⟩)` for a function `f ∈ N`. -/
theorem exists_rep_nat (hn : n ∈ (omega : V)) : ∀ y, M n y →
    ∃ f, N f ∧ IsFn f (FinSeq κ) ∧ y = app (i ∅ n f) (rst (critS i κ) n) := by
  have hd := fun {r : ℕ} {f g k : (Fin r → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) => h.dt hf hg hk
  have hdp := fun {r : ℕ} {f g : (Fin r → V) → V} (hf : DT f) (hg : DT g) => h.dp hf hg
  have hNd := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => hN.dp hf
  have hcd : DT fun c : Fin 1 → V => critS i κ := .const _
  refine omega_induction (P := fun n => ∀ y, M n y →
    ∃ f, N f ∧ IsFn f (FinSeq κ) ∧ y = app (i ∅ n f) (rst (critS i κ) n)) (by prove_def)
      (fun y hy => ?_) (fun k hk ih y hy => ?_) hn
  · have hyN := (h.zero y).1 hy
    have h1 : N (lam (FinSeq κ) fun _ => y) := hN.s1T_mem₄ (F := fun _ a b _ _ => lam a fun _ => b)
      (by prove_s1) (h.FinSeq_mem hN) hyN hyN hyN
    refine ⟨_, h1, isFn_lam _ (by prove_def), ?_⟩
    obtain ⟨-, h2, -, -⟩ := h.rst_mem hN empty_mem_omega
    rw [h.map_zero (h.κ_mem hN)] at h2
    rw [h.map_zero h1, app_lam h2 (by prove_def)]
  · have hk' := mem_succ_of_mem_omega hk
    have hk₁ := succ_mem_omega hk
    have hk₁' := mem_succ_of_mem_omega hk₁
    have hkk : k ∈ succ (succ k) := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
    have hMk := h.isInnerModel hN hk'
    have hM₁ := h.isInnerModel hN hk₁'
    obtain ⟨g, hg, -, rfl⟩ := (h.ult k hk).exists_rep y hy
    obtain ⟨f, hf, hfn, rfl⟩ := ih g hg
    obtain ⟨-, h1, -, -⟩ := h.rst_mem hN hk
    have hrM : M k (rst (critS i κ) k) := hMk.trans _ _ (hMk.s1T_mem₄ (F := fun _ a _ _ _ => FinSeq a)
      (by prove_s1) (hMk.ord _ (h.isOrd_crit hN hk')) (hMk.ord _ (h.isOrd_crit hN hk'))
        (hMk.ord _ (h.isOrd_crit hN hk')) (hMk.ord _ (h.isOrd_crit hN hk'))) h1
    have h2 : i k (succ k) (app (i ∅ k f) (rst (critS i κ) k)) =
        app (i ∅ (succ k) f) (rst (critS i κ) k) := by
      rw [(h.emb _ hk₁' k hkk).map_app hMk hM₁ ((h.emb_zero hk').mem f hf) hrM,
        h.comp _ hk₁' k hkk ∅ (empty_mem_succ hk') f ((h.zero f).2 hf), h.map_FinSeq hN hk₁' hkk hk h1]
    -- the function `s ↦ f(s ↾ m)(s(m))`, where the length of `s` is `m + 1`
    have hF : S1T fun A (c : Fin 4 → A) => lam (FinSeq (c 0)) fun s =>
        app (app (c 1) (rst s (sUnion (dom s)))) (app s (sUnion (dom s))) := by prove_s1
    have hf' := hN.s1T_mem₄ (F := fun _ a f _ _ => lam (FinSeq a) fun s =>
      app (app f (rst s (sUnion (dom s)))) (app s (sUnion (dom s)))) hF (h.κ_mem hN) hf hf hf
    refine ⟨_, hf', isFn_lam _ (by prove_def), ?_⟩
    obtain ⟨-, h3, h4, h5⟩ := h.rst_mem hN hk₁
    have h6 := sUnion_succ (isOrd_of_mem_omega hk).1
    have h7 : rst (rst (critS i κ) (succ k)) k = rst (critS i κ) k := SetModel.ext fun w => by
      rw [mem_rst_iff, mem_rst_iff, mem_rst_iff]
      constructor
      · exact fun ⟨⟨h8, _⟩, h9⟩ => ⟨h8, h9⟩
      · exact fun ⟨h8, x, hx, h9⟩ => ⟨⟨h8, x, mem_succ.2 (.inl hx), h9⟩, x, hx, h9⟩
    rw [h2, (h.emb_zero hk₁').map_s1T₄ hN hM₁ (F := fun _ a f _ _ => lam (FinSeq a) fun s =>
      app (app f (rst s (sUnion (dom s)))) (app s (sUnion (dom s)))) hF (h.κ_mem hN) hf hf hf,
      app_lam h3 (by prove_def), h4, h6, h7, h5 k (mem_succ.2 (.inr rfl))]

/-- Every element of `M_n` is `i 0 n (f)(⟨κ_0, …, κ_{m-1}⟩)` for some `m ≤ n` and a function `f ∈ N`. -/
theorem exists_rep (hn : n ∈ succ (omega : V)) {y : V} (hy : M n y) : ∃ m f, m ∈ (omega : V) ∧ m ∈ succ n ∧
    N f ∧ IsFn f (FinSeq κ) ∧ y = app (i ∅ n f) (rst (critS i κ) m) := by
  rcases mem_succ.1 hn with hn' | rfl
  · obtain ⟨f, hf, h1, h2⟩ := h.exists_rep_nat hN hn' y hy
    exact ⟨n, f, hn', mem_succ.2 (.inr rfl), hf, h1, h2⟩
  · obtain ⟨m, x, hm, hx, rfl⟩ := h.limit y hy
    obtain ⟨f, hf, h1, rfl⟩ := h.exists_rep_nat hN hm x hx
    have hm' := mem_succ_of_mem_omega hm
    have hMm := h.isInnerModel hN hm'
    obtain ⟨-, h2, -, -⟩ := h.rst_mem hN hm
    refine ⟨m, f, hm, hm', hf, h1, ?_⟩
    rw [(h.emb _ hn m hm').map_app hMm (h.isInnerModel hN hn) ((h.emb_zero hm').mem f hf) (hMm.trans _ _
      (hMm.s1T_mem₄ (F := fun _ a _ _ _ => FinSeq a) (by prove_s1) (hMm.ord _ (h.isOrd_crit hN hm'))
        (hMm.ord _ (h.isOrd_crit hN hm')) (hMm.ord _ (h.isOrd_crit hN hm'))
          (hMm.ord _ (h.isOrd_crit hN hm'))) h2),
      h.comp _ hn m hm' ∅ (empty_mem_succ hm') f ((h.zero f).2 hf), h.map_FinSeq hN hn hm' hm h2]

end IsIteration

end Woodin2019
