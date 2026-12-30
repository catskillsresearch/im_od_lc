module

public import SetModel.UniversallyBaire.HomogeneousTrees
public import SetModel.Forcing.Iteration

/-!
# The property of Baire from complementing trees, without choice

Let `V` be a countable model of ZF, let `(X, τ)` be a space, and let `T₀`, `T₁` be trees on `ω × α` for an
ordinal `α` that complement the set of reals `A` for the forcing notion of the nonempty open sets of `X`. Then
the preimage of `A` under every continuous function on `X` has the property of Baire (`cr_isCompl_hasBP`).

The proof with the axiom of choice takes names for branches of the trees. Here the leftmost branches are used
(`IsLeftBr`), which are definable: the sets `N_n` are the complements of the open sets that decide the tree and
the restriction to `n` of its leftmost branch over the generic real.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.OpenForcing

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `y` is the leftmost branch of the tree `T` on `ω × α` over the real `x`. -/
def IsLeftBr (T α x y : V) : Prop := IsBranch T α x y ∧ ∀ k, k ∈ (omega : V) → ∀ y', IsBranch T α x y' →
  rst y' k = rst y k → app y k ⊆ app y' k

@[defn] protected theorem DP.isLeftBr {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => IsLeftBr (f c) (g c) (h c) (k c) := by unfold IsLeftBr; prove_def

@[defnu] protected theorem UP.isLeftBr {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => IsLeftBr (f A c) (g A c) (h A c) (k A c) := by
  unfold IsLeftBr IsBranch; prove_up

/-- Two functions on `ω` with the same restrictions to `n + 1` agree at `n`. -/
theorem cr_app_eq_of_rst {y y' Y Y' n k : V} (hy : IsFunc y omega Y) (hy' : IsFunc y' omega Y')
    (hn : n ∈ (omega : V)) (h : rst y n = rst y' n) (hk : k ∈ n) : app y k = app y' k := by
  rw [← hy.app_rst (mem_omega_subset hn) hk, h, hy'.app_rst (mem_omega_subset hn) hk]

theorem cr_rst_succ_eq {y y' Y n : V} (hy : IsFunc y omega Y) (hy' : IsFunc y' omega Y)
    (hn : n ∈ (omega : V)) (h : rst y n = rst y' n) (h' : app y n = app y' n) :
    rst y (succ n) = rst y' (succ n) := by
  have hs := mem_omega_subset (succ_mem_omega hn)
  refine (hy.rst hs).ext (hy'.rst hs) fun k hk => ?_
  rw [hy.app_rst hs hk, hy'.app_rst hs hk]
  rcases mem_succ.1 hk with hk | rfl
  · exact cr_app_eq_of_rst hy hy' hn h hk
  · exact h'

/-- The branch `b` is leftmost up to `n`. -/
def IsLeftTo (T α x n b : V) : Prop := IsBranch T α x b ∧ ∀ k, k ∈ n → ∀ y', IsBranch T α x y' →
  rst y' k = rst b k → app b k ⊆ app y' k

@[defn] protected theorem DP.isLeftTo {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) (hl : DT l) : DP fun c => IsLeftTo (f c) (g c) (h c) (k c) (l c) := by
  unfold IsLeftTo; prove_def

theorem IsLeftTo.mono {T α x m n b : V} (h : IsLeftTo T α x n b) (hmn : m ⊆ n) : IsLeftTo T α x m b :=
  ⟨h.1, fun k hk => h.2 k (hmn k hk)⟩

/-- Branches that are leftmost up to `n` have the same restriction to `n`. -/
theorem IsLeftTo.rst_eq {T α x n b b' : V} (hn : n ∈ (omega : V)) (h : IsLeftTo T α x n b)
    (h' : IsLeftTo T α x n b') : rst b n = rst b' n := by
  have hsub := mem_omega_subset hn
  refine omega_induction (P := fun k => k ⊆ n → rst b k = rst b' k) (by prove_def) (fun _ => ?_)
    (fun k hk ih hkn => ?_) hn (Subset.refl n)
  · exact (h.1.1.rst (fun k hk => (notMem_empty k hk).elim)).ext (h'.1.1.rst (fun k hk => (notMem_empty k hk).elim))
      fun k hk => (notMem_empty k hk).elim
  · have hk' : k ∈ n := hkn k (mem_succ.2 (.inr rfl))
    have h1 := ih fun z hz => hkn z (mem_succ.2 (.inl hz))
    exact cr_rst_succ_eq h.1.1 h'.1.1 hk h1
      (Subset.antisymm (h.2 k hk' b' h'.1 h1.symm) (h'.2 k hk' b h.1 h1))

theorem exists_isLeftTo {T α x : V} (hα : IsOrd α) (h : ∃ y, IsBranch T α x y) {n : V}
    (hn : n ∈ (omega : V)) : ∃ b, IsLeftTo T α x n b := by
  refine omega_induction (P := fun n => ∃ b, IsLeftTo T α x n b) (by prove_def) ?_ (fun n hn ih => ?_) hn
  · obtain ⟨y, hy⟩ := h
    exact ⟨y, hy, fun k hk => (notMem_empty k hk).elim⟩
  · obtain ⟨y, hy, h1⟩ := ih
    obtain ⟨ξ, hξ, ⟨y₁, hy₁, h2, rfl⟩, h3⟩ := (hα.mem (hy.1.app_mem hn)).exists_least
      (P := fun ξ => ∃ y', IsBranch T α x y' ∧ rst y' n = rst y n ∧ app y' n = ξ)
      ⟨y, hy, rfl, rfl⟩
    refine ⟨y₁, hy₁, fun k hk y' hy' h4 => ?_⟩
    rcases mem_succ.1 hk with hk' | rfl
    · have h5 := h1 k hk' y' hy' (by
        have h6 := (isOrd_omega.mem hn).1 k hk'
        rw [h4, ← rst_rst h6, h2, rst_rst h6])
      rwa [← cr_app_eq_of_rst hy₁.1 hy.1 hn h2 hk'] at h5
    · refine ((hα.mem (hy'.1.app_mem hn)).mem_or_subset hξ).resolve_left fun h5 =>
        h3 _ h5 ⟨y', hy', h4.trans h2, rfl⟩

/-- **The leftmost branch**, without the axiom of choice. -/
theorem exists_isLeftBr {T α x : V} (hα : IsOrd α) (h : ∃ y, IsBranch T α x y) :
    ∃ y, IsLeftBr T α x y := by
  let F : V → V := fun k => lst fun ξ => ∃ b, IsLeftTo T α x (succ k) b ∧ app b k = ξ
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by simp only [F]; prove_def
  have hF : ∀ k b, k ∈ (omega : V) → IsLeftTo T α x (succ k) b → F k = app b k := fun k b hk hb => by
    obtain ⟨-, ⟨b', h1, h2⟩, -⟩ := lst_spec (P := fun ξ => ∃ b, IsLeftTo T α x (succ k) b ∧ app b k = ξ)
      (hα.mem (hb.1.1.app_mem hk)) ⟨b, hb, rfl⟩
    exact h2.symm.trans (cr_app_eq_of_rst h1.1.1 hb.1.1 (succ_mem_omega hk)
      (h1.rst_eq (succ_mem_omega hk) hb) (mem_succ.2 (.inr rfl)))
  let y : V := lam omega F
  have hy : ∀ k, k ∈ (omega : V) → app y k = F k := fun k hk => app_lam hk
  have hyf : IsFunc y omega α := (isFn_lam _).isFunc fun k hk => by
    obtain ⟨b, hb⟩ := exists_isLeftTo hα h (succ_mem_omega hk)
    rw [show app (lam omega F) k = _ from hy k hk, hF k b hk hb]
    exact hb.1.1.app_mem hk
  have hyr : ∀ n b, n ∈ (omega : V) → IsLeftTo T α x n b → rst y n = rst b n := fun n b hn hb => by
    have hs := mem_omega_subset hn
    refine (hyf.rst hs).ext (hb.1.1.rst hs) fun k hk => ?_
    rw [hyf.app_rst hs hk, hb.1.1.app_rst hs hk, hy k (hs k hk)]
    refine hF k b (hs k hk) (hb.mono fun z hz => ?_)
    rcases mem_succ.1 hz with hz | rfl
    · exact (isOrd_omega.mem hn).1 k hk z hz
    · exact hk
  have hyb : IsBranch T α x y := ⟨hyf, fun n hn => by
    obtain ⟨b, hb⟩ := exists_isLeftTo hα h hn
    rw [hyr n b hn hb]; exact hb.1.2 n hn⟩
  refine ⟨y, hyb, fun k hk y' hy' h1 => ?_⟩
  have hk' := succ_mem_omega hk
  obtain ⟨b, hb⟩ := exists_isLeftTo hα h hk'
  rw [hy k hk, hF k b hk hb]
  exact hb.2 k (mem_succ.2 (.inr rfl)) y' hy'
    (h1.trans (hyr k b hk (hb.mono fun z hz => mem_succ.2 (.inl hz))))

/-- The leftmost branch is unique. -/
theorem IsLeftBr.eq {T α x y y' : V} (h : IsLeftBr T α x y) (h' : IsLeftBr T α x y') : y = y' := by
  refine h.1.1.ext h'.1.1 fun k hk => ?_
  have h1 := succ_mem_omega hk
  have h2 : ∀ {b}, IsLeftBr T α x b → IsLeftTo T α x (succ k) b := fun hb =>
    ⟨hb.1, fun l hl => hb.2 l (mem_omega_subset h1 l hl)⟩
  exact cr_app_eq_of_rst h.1.1 h'.1.1 h1 ((h2 h).rst_eq h1 (h2 h')) (mem_succ.2 (.inr rfl))

/-! ### The property of Baire -/

section Baire

variable [Countable V] {X τ f A T₀ T₁ α : V}

/-- The open set `W` forces that the generic real is in the projection of `T` and that `t` is the restriction
to `n` of the leftmost branch over it. -/
def ForcesLeft (hτ : IsTop X τ) (hX : ∃ x, x ∈ X) (f T α W n t : V) : Prop :=
  W ∈ (opF hτ hX).P ∧ ∀ H : Generic (opF hτ hX), W ∈ H →
    ∃ y, IsLeftBr (H.chkEmb T) (H.chkEmb α) (gR H f) y ∧ rst y (H.chkEmb n) = H.chkEmb t

theorem DP.forcesLeft (hτ : IsTop X τ) (hX : ∃ x, x ∈ X) {m : ℕ} {g h k : (Fin m → V) → V} (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => ForcesLeft hτ hX f T₀ α (g c) (h c) (k c) := by
  have hQ : UP.{u} fun A (c : Fin 5 → A) =>
      ∃ y, IsLeftBr (c 0) (c 1) (c 2) y ∧ rst y (c 3) = c 4 := by prove_up
  have h1 := UP.forced (opF hτ hX) hQ
  exact h1.subst (t := Matrix.vecCons g ![fun _ => chk T₀, fun _ => chk α,
    fun _ => selN (rN τ f), fun c => chk (h c), fun c => chk (k c)]) fun i => by
      fin_cases i
      · exact hg
      · exact .const _
      · exact .const _
      · exact .const _
      · exact DT.chk hh
      · exact DT.chk hk

theorem exists_forcesLeft {hτ : IsTop X τ} {hX : ∃ x, x ∈ X} (H : Generic (opF hτ hX)) {y : H.Ext}
    (hy : IsLeftBr (H.chkEmb T₀) (H.chkEmb α) (gR H f) y) {n t : V}
    (h : rst y (H.chkEmb n) = H.chkEmb t) : ∃ W, W ∈ H ∧ ForcesLeft hτ hX f T₀ α W n t := by
  have hQ : UP.{u} fun A (c : Fin 5 → A) =>
      ∃ y, IsLeftBr (c 0) (c 1) (c 2) y ∧ rst y (c 3) = c 4 := by prove_up
  obtain ⟨W, hW, h1⟩ := UP.exists_forced hQ H ![chk T₀, chk α, selN (rN τ f), chk n, chk t] ⟨y, hy, h⟩
  exact ⟨W, hW, H.mem_P hW, h1⟩

/-- If near `x` the open sets decide the restrictions of the leftmost branch of `T` over the generic real, then
`f(x)` is in the projection of `T`. -/
theorem mem_proj_of_forcesLeft {hτ : IsTop X τ} {hX : ∃ x, x ∈ X} (hf : IsContR X τ f) (hα : IsOrd α)
    {T x : V} (hx : x ∈ X) (h : ∀ n, n ∈ (omega : V) → ∃ W t, (W ∈ τ ∧ x ∈ W) ∧
      (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) ∧ ForcesLeft hτ hX f T α W n t) :
    app f x ∈ proj T α := by
  have hfx := mem_Rl.1 (hf.1.app_mem hx)
  have hdec : ∀ {W n t m W' t'}, n ∈ (omega : V) → m ∈ (omega : V) → (W ∈ τ ∧ x ∈ W) →
      (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) → ForcesLeft hτ hX f T α W n t →
      (W' ∈ τ ∧ x ∈ W') → ForcesLeft hτ hX f T α W' m t' →
      ∃ (H : Generic (opF hτ hX)) (y : H.Ext), IsLeftBr (H.chkEmb T) (H.chkEmb α) (gR H f) y ∧
        rst y (H.chkEmb n) = H.chkEmb t ∧ rst y (H.chkEmb m) = H.chkEmb t' ∧
        rst (gR H f) (H.chkEmb n) = H.chkEmb (rst (app f x) n) := fun hn _ hW hc h1 hW' h2 => by
    have hI := mem_opF (hτ := hτ) (hX := hX).2
      ⟨hτ.2.2.1 _ _ hW.1 hW'.1, x, mem_inter.2 ⟨hW.2, hW'.2⟩⟩
    obtain ⟨H, hH⟩ := exists_generic (opF hτ hX) hI
    have hHW := H.up hH (le_opF.2 ⟨hI, h1.1, fun z hz => (mem_inter.1 hz).1⟩)
    have hHW' := H.up hH (le_opF.2 ⟨hI, h2.1, fun z hz => (mem_inter.1 hz).2⟩)
    obtain ⟨y, hy, h3⟩ := h1.2 H hHW
    obtain ⟨y', hy', h4⟩ := h2.2 H hHW'
    exact ⟨H, y, hy, h3, hy.eq hy' ▸ h4, rst_gR H hf hHW hn hc⟩
  have hsub : ∀ {n}, n ∈ (omega : V) → ∀ H : Generic (opF hτ hX), H.chkEmb n ⊆ omega := fun hn H =>
    mem_omega_subset (H.chkEmb.mem_omega_iff.2 hn)
  -- the values of the branch
  let F : V → V := fun k => lst fun ξ => ∃ W t, (W ∈ τ ∧ x ∈ W) ∧
    ForcesLeft hτ hX f T α W (succ k) t ∧ app t k = ξ
  have hFLd : ∀ {m : ℕ} {g h k : (Fin m → V) → V}, DT g → DT h → DT k →
      DP fun c => ForcesLeft hτ hX f T α (g c) (h c) (k c) := fun hg hh hk => DP.forcesLeft hτ hX hg hh hk
  have hPd : ∀ k, DP fun c : Fin 1 → V => ∃ W t, (W ∈ τ ∧ x ∈ W) ∧
    ForcesLeft hτ hX f T α W (succ k) t ∧ app t k = c 0 := fun k => by prove_def
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by simp only [F]; prove_def
  have htf : ∀ {W n t}, n ∈ (omega : V) → (W ∈ τ ∧ x ∈ W) → ForcesLeft hτ hX f T α W n t →
      IsFunc t n α := fun {W n t} hn hW h1 => by
    obtain ⟨H, hH⟩ := exists_generic (opF hτ hX) h1.1
    obtain ⟨y, hy, h2⟩ := h1.2 H hH
    have h3 := hy.1.1.rst (hsub hn H)
    rw [h2] at h3
    exact H.chkEmb.isFunc_iff.1 h3
  have hrs : ∀ {W n t W' m t'}, n ∈ (omega : V) → m ∈ (omega : V) → n ⊆ m → (W ∈ τ ∧ x ∈ W) →
      (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) → ForcesLeft hτ hX f T α W n t →
      (W' ∈ τ ∧ x ∈ W') → ForcesLeft hτ hX f T α W' m t' → rst t' n = t :=
    fun hn hm hnm hW hc h1 hW' h2 => by
      obtain ⟨H, y, -, h3, h4, -⟩ := hdec hn hm hW hc h1 hW' h2
      refine H.chkEmb.inj ?_
      rw [H.chkEmb.map_rst, ← h4, ← h3, rst_rst (H.chkEmb.subset_iff.2 hnm)]
  have hF : ∀ {k W t}, k ∈ (omega : V) → (W ∈ τ ∧ x ∈ W) →
      (∀ z, z ∈ W → rst (app f z) (succ k) = rst (app f x) (succ k)) →
      ForcesLeft hτ hX f T α W (succ k) t → F k = app t k := fun {k W t} hk hW hc h1 => by
    have hk' := succ_mem_omega hk
    obtain ⟨-, ⟨W', t', hW', h2, h3⟩, -⟩ := lst_spec (P := fun ξ => ∃ W t, (W ∈ τ ∧ x ∈ W) ∧
      ForcesLeft hτ hX f T α W (succ k) t ∧ app t k = ξ)
      (hα.mem ((htf hk' hW h1).app_mem (mem_succ.2 (.inr rfl)))) ⟨W, t, hW, h1, rfl⟩ (hPd k)
    have h4 := hrs hk' hk' (Subset.refl _) hW hc h1 hW' h2
    rw [(htf hk' hW' h2).rst_self] at h4
    exact h3.symm.trans (by rw [h4])
  let y : V := lam omega F
  have hy : ∀ k, k ∈ (omega : V) → app y k = F k := fun k hk => app_lam hk
  have hyf : IsFunc y omega α := (isFn_lam _).isFunc fun k hk => by
    obtain ⟨W, t, hW, hc, h1⟩ := h _ (succ_mem_omega hk)
    rw [show app (lam omega F) k = _ from hy k hk, hF hk hW hc h1]
    exact (htf (succ_mem_omega hk) hW h1).app_mem (mem_succ.2 (.inr rfl))
  refine mem_proj.2 ⟨hfx, y, hyf, fun n hn => ?_⟩
  obtain ⟨W, t, hW, hc, h1⟩ := h n hn
  have h2 : rst y n = t := by
    have hs := mem_omega_subset hn
    refine (hyf.rst hs).ext (htf hn hW h1) fun k hk => ?_
    have hk' := succ_mem_omega (hs k hk)
    have hkn : succ k ⊆ n := fun z hz => (mem_succ.1 hz).elim
      (fun hz => (isOrd_omega.mem hn).1 k hk z hz) fun hz => hz ▸ hk
    obtain ⟨W', t', hW', hc', h3⟩ := h _ hk'
    rw [hyf.app_rst hs hk, hy k (hs k hk), hF (hs k hk) hW' hc' h3,
      ← hrs hk' hn hkn hW' hc' h3 hW h1, (htf hn hW h1).app_rst hkn (mem_succ.2 (.inr rfl))]
  obtain ⟨H, y', hy', h3, -, h4⟩ := hdec hn hn hW hc h1 hW h1
  have h5 := hy'.1.2 _ (H.chkEmb.mem_omega_iff.2 hn)
  rw [h3, h4, ← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h5
  rwa [h2]

/-- **The property of Baire in one space, without choice.** If there are complementing trees for `A` and the
forcing notion of the nonempty open sets of a space, then the preimage of `A` under every continuous function on
this space has the property of Baire. -/
theorem cr_isCompl_hasBP {hτ : IsTop X τ} {hX : ∃ x, x ∈ X}
    (hT : IsCompl (opF hτ hX) A T₀ T₁ α) (hf : IsContR X τ f) : HasBP X τ (pre X f A) := by
  let ℙ := opF hτ hX
  have hFLd : ∀ {T : V} {m : ℕ} {g h k : (Fin m → V) → V}, DT g → DT h → DT k →
      DP fun c => ForcesLeft hτ hX f T α (g c) (h c) (k c) := fun hg hh hk => DP.forcesLeft hτ hX hg hh hk
  let D : V → V → Prop := fun W n => (∃ s, ∀ z, z ∈ W → rst (app f z) n = s) ∧
    ((∃ t, ForcesLeft hτ hX f T₀ α W n t) ∨ ∃ t, ForcesLeft hτ hX f T₁ α W n t)
  have hDd : ∀ {m : ℕ} {g h : (Fin m → V) → V}, DT g → DT h → DP fun c => D (g c) (h c) :=
    fun h1 h2 => by simp only [D]; prove_def
  let O : V → V := fun n => sUnion (sep τ fun W => D W n)
  have hO : ∀ n x, x ∈ O n ↔ ∃ W, (W ∈ τ ∧ D W n) ∧ x ∈ W := fun n x => by
    simp only [O]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  have hOd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => O (f c) := fun h1 => by
    simp only [O]; prove_def
  let N : V := lam omega fun n => X \ O n
  have hN : ∀ n, n ∈ (omega : V) → app N n = X \ O n := fun n hn => app_lam hn
  let Q : V := sUnion (sep τ fun U => ∃ t, ForcesLeft hτ hX f T₀ α U ∅ t)
  have hQ : ∀ x, x ∈ Q ↔ ∃ U, (U ∈ τ ∧ ∃ t, ForcesLeft hτ hX f T₀ α U ∅ t) ∧ x ∈ U := fun x => by
    simp only [Q]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  -- the two trees do not have a common point in an extension
  have hdisj : ∀ {x U W n t t'}, (U ∈ τ ∧ x ∈ U) → (W ∈ τ ∧ x ∈ W) → ForcesLeft hτ hX f T₀ α U n t →
      ∀ m, ¬ ForcesLeft hτ hX f T₁ α W m t' := fun hU hW h1 m h2 => by
    have hI := mem_opF (hτ := hτ) (hX := hX).2
      ⟨hτ.2.2.1 _ _ hU.1 hW.1, _, mem_inter.2 ⟨hU.2, hW.2⟩⟩
    obtain ⟨H, hH⟩ := exists_generic (opF hτ hX) hI
    obtain ⟨y, hy, -⟩ := h1.2 H (H.up hH (le_opF.2 ⟨hI, h1.1, fun z hz => (mem_inter.1 hz).1⟩))
    obtain ⟨y', hy', -⟩ := h2.2 H (H.up hH (le_opF.2 ⟨hI, h2.1, fun z hz => (mem_inter.1 hz).2⟩))
    have h3 : gR H f ∈ proj (H.chkEmb T₀) (H.chkEmb α) := mem_proj.2 ⟨isFunc_gR H hf, y, hy.1⟩
    rw [hT.generic H] at h3
    exact (mem_sdiff.1 h3).2 (mem_proj.2 ⟨isFunc_gR H hf, y', hy'.1⟩)
  refine ⟨Q, hτ.2.2.2 _ fun U hU => ((mem_sep).1 hU).1, N,
    isFn_lam _, fun n hn W hW ⟨x, hx⟩ => ?_, fun x hx hxN => ?_⟩
  · -- the complement of `O n` is nowhere dense
    obtain ⟨Z, hZ, hxZ, hZW, hZc⟩ := exists_const_rst hτ hf hW hx hn
    have hZP : Z ∈ ℙ.P := mem_opF.2 ⟨hZ, x, hxZ⟩
    obtain ⟨H, hH⟩ := exists_generic ℙ hZP
    have hαH := H.chkEmb.isOrd_iff.2 hT.isOrd
    have key : ∀ {T : V}, gR H f ∈ proj (H.chkEmb T) (H.chkEmb α) →
        ∃ W t, W ∈ H ∧ ForcesLeft hτ hX f T α W n t := fun {T} h => by
      obtain ⟨y, hy⟩ := exists_isLeftBr hαH (mem_proj.1 h).2
      obtain ⟨t, -, ht⟩ := H.chkEmb.exists_fin_func hn
        (hy.1.1.rst (mem_omega_subset (H.chkEmb.mem_omega_iff.2 hn)))
      obtain ⟨W, hW, h1⟩ := exists_forcesLeft H hy ht
      exact ⟨W, t, hW, h1⟩
    have hmono : ∀ {T W Z t}, ForcesLeft hτ hX f T α W n t → Le ℙ.P ℙ.R Z W →
        ForcesLeft hτ hX f T α Z n t := fun h hZ => ⟨hZ.1, fun H hH => h.2 H (H.up hH hZ)⟩
    obtain ⟨Z', hZ', h1⟩ : ∃ Z', Le ℙ.P ℙ.R Z' Z ∧
        ((∃ t, ForcesLeft hτ hX f T₀ α Z' n t) ∨ ∃ t, ForcesLeft hτ hX f T₁ α Z' n t) := by
      by_cases h : gR H f ∈ proj (H.chkEmb T₁) (H.chkEmb α)
      · obtain ⟨W, t, hW, h1⟩ := key h
        obtain ⟨Z', -, h2, h3⟩ := H.dir hH hW
        exact ⟨Z', h2, .inr ⟨t, hmono h1 h3⟩⟩
      · obtain ⟨W, t, hW, h1⟩ := key
          (hT.generic H ▸ mem_sdiff.2 ⟨mem_Rl.2 (isFunc_gR H hf), h⟩)
        obtain ⟨Z', -, h2, h3⟩ := H.dir hH hW
        exact ⟨Z', h2, .inl ⟨t, hmono h1 h3⟩⟩
    obtain ⟨h2, h3⟩ := mem_opF.1 hZ'.1
    have h4 : Z' ⊆ Z := (le_opF.1 hZ').2.2
    refine ⟨Z', h2, h3, fun z hz => hZW z (h4 z hz), fun z hz hz' => ?_⟩
    rw [hN n hn, mem_sdiff] at hz'
    exact hz'.2 ((hO _ _).2 ⟨Z', ⟨h2, ⟨_, fun z hz => hZc z (h4 z hz)⟩, h1⟩, hz⟩)
  · -- outside these sets, membership in `A` is membership in `Q`
    have h1 : ∀ n, n ∈ (omega : V) → ∃ W, (W ∈ τ ∧ x ∈ W) ∧
        (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) ∧
        ((∃ t, ForcesLeft hτ hX f T₀ α W n t) ∨ ∃ t, ForcesLeft hτ hX f T₁ α W n t) := fun n hn => by
      by_contra h
      refine hxN n hn ?_
      rw [hN n hn]
      refine mem_sdiff.2 ⟨hx, fun h' => h ?_⟩
      obtain ⟨W, ⟨hW, ⟨s, hs⟩, h2⟩, hxW⟩ := (hO _ _).1 h'
      exact ⟨W, ⟨hW, hxW⟩, fun z hz => (hs z hz).trans (hs x hxW).symm, h2⟩
    obtain ⟨W₀, hW₀, -, h2⟩ := h1 ∅ empty_mem_omega
    rw [mem_pre, and_iff_right hx, hQ]
    rcases h2 with ⟨t₀, h2⟩ | ⟨t₀, h2⟩
    · refine ⟨fun _ => ⟨W₀, ⟨hW₀.1, t₀, h2⟩, hW₀.2⟩, fun _ => ?_⟩
      rw [← hT.proj₀]
      refine mem_proj_of_forcesLeft (hτ := hτ) (hX := hX) hf hT.isOrd hx fun n hn => ?_
      obtain ⟨W, hW, hc, ⟨t, h3⟩ | ⟨t, h3⟩⟩ := h1 n hn
      · exact ⟨W, t, hW, hc, h3⟩
      · exact (hdisj hW₀ hW h2 _ h3).elim
    · have h4 : app f x ∈ proj T₁ α := by
        refine mem_proj_of_forcesLeft (hτ := hτ) (hX := hX) hf hT.isOrd hx fun n hn => ?_
        obtain ⟨W, hW, hc, ⟨t, h3⟩ | ⟨t, h3⟩⟩ := h1 n hn
        · exact (hdisj hW hW₀ h3 _ h2).elim
        · exact ⟨W, t, hW, hc, h3⟩
      rw [hT.proj₁] at h4
      exact ⟨fun h5 => ((mem_sdiff.1 h4).2 h5).elim, fun ⟨U, ⟨hU, t, h5⟩, hxU⟩ =>
        (hdisj ⟨hU, hxU⟩ hW₀ h5 _ h2).elim⟩

/-- A set of reals with complementing trees for every forcing notion is universally Baire, without the axiom
of choice. -/
theorem cr_isUB_of_isCompl (hA : A ⊆ Rl V)
    (h : ∀ ℙ : ForcingNotion V, ∃ T₀ T₁ α, IsCompl ℙ A T₀ T₁ α) : IsUB A := by
  refine ⟨hA, fun X τ f hτ hf => ?_⟩
  by_cases hX : ∃ x, x ∈ X
  · obtain ⟨T₀, T₁, α, hT⟩ := h (opF hτ hX)
    exact cr_isCompl_hasBP hT hf
  · exact ⟨X, hτ.2.1, lam omega fun _ => ∅, isFn_lam _, fun k hk => by
      rw [show app (lam omega fun _ => (∅ : V)) k = ∅ from app_lam hk]
      exact fun U hU hU' => ⟨U, hU, hU', Subset.refl _, fun x _ => notMem_empty x⟩,
      fun x hx => (hX ⟨x, hx⟩).elim⟩

end Baire

end Woodin2019
