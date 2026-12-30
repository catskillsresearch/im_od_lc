module

public import Woodin2019.Section4.InterpretationCodes
public import SetModel.Reflection.Main

/-!
# The value of a set under the interpretation (Section 4)

Let `W` be an extension of `V` in which every universally Baire set of `V` has a universally Baire
interpretation, and let there be a proper class of Woodin cardinals in `V`. If a universally Baire set `E₀` of
`V` codes a transitive set `N`, then its interpretation codes a transitive set `N'` of `W`, and the map that
carries the set with the code `r` for `E₀` to the set with the code `r` for the interpretation of `E₀` is an
elementary embedding of `N` in `N'`. These embeddings do not depend on the codes. So they define one map of
`L_Θ(Γ^∞, ℝ)` in the corresponding set of `W`.

* `IsTCode.exists_interp`: the interpretation of a code is a code.
* `IsTCode.rIn_interp`: the map between the coded sets is elementary.
* `IsTCode.interp_app_eq`: the map carries `A` to the interpretation of `A`, for `A` universally Baire.
* `ld_map_code`: a map that preserves the formulas with bounded quantifiers and carries `E₀` to its
  interpretation is the map given by `E₀`.
* `IsItp E x y`: the set `y` is the value of `x`. `IsItp.unique`, `exists_isItp`, `IsItp.mem_lTh`.
* `IsItp.d1_iff`: the absolute relations are preserved.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V W : Type u} [L.Structure V] [L.Structure W] [IsZFC V] [IsZFC W] {E : EndEmb V W}

/-! ### Maps that preserve the formulas with bounded quantifiers -/

section Jn

variable {n : ℕ}

/-- The real `w` is the join of `x` and `y`, in terms of the functions `δ₀(n) = 2n` and `δ₁(n) = 2n + 1`. -/
def LdJn {V : Type u} [L.Structure V] [IsZF V] (o δ₀ δ₁ x y w : V) : Prop :=
  ∀ n, n ∈ o → ∀ k, k ∈ o → (opair n k ∈ x ↔ ∃ d, d ∈ o ∧ opair n d ∈ δ₀ ∧ opair d k ∈ w) ∧
    (opair n k ∈ y ↔ ∃ d, d ∈ o ∧ opair n d ∈ δ₁ ∧ opair d k ∈ w)

theorem ldJn_iff {V : Type u} [L.Structure V] [IsZF V] {x y w : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V)
    (hw : w ∈ Rl V) : LdJn omega (lam omega dbl) (lam omega fun n => succ (dbl n)) x y w ↔ w = jn x y := by
  have key : ∀ {z : V} {F : V → V}, z ∈ Rl V → (∀ n, n ∈ (omega : V) → F n ∈ (omega : V)) →
      (DT fun c : Fin 1 → V => F (c 0)) → ∀ n, n ∈ (omega : V) → ((∀ k, k ∈ (omega : V) →
        (opair n k ∈ z ↔ ∃ d, d ∈ (omega : V) ∧ opair n d ∈ lam omega F ∧ opair d k ∈ w)) ↔
          app z n = app w (F n)) := by
    intro z F hz hF hFd n hn
    have h1 : ∀ d, opair n d ∈ lam omega F ↔ d = F n := fun d => by
      rw [mem_lam hFd]
      exact ⟨fun ⟨m, _, h⟩ => by obtain ⟨rfl, rfl⟩ := opair_inj.1 h; rfl, fun h => ⟨n, hn, by rw [h]⟩⟩
    have h2 : ∀ k, (∃ d, d ∈ (omega : V) ∧ opair n d ∈ lam omega F ∧ opair d k ∈ w) ↔
        k = app w (F n) := fun k => by
      rw [← (mem_Rl.1 hw).opair_mem_iff (hF n hn)]
      exact ⟨fun ⟨d, _, h, h'⟩ => (h1 d).1 h ▸ h', fun h => ⟨_, hF n hn, (h1 _).2 rfl, h⟩⟩
    simp only [h2, (mem_Rl.1 hz).opair_mem_iff hn]
    exact ⟨fun h => (h _ ((mem_Rl.1 hz).app_mem hn)).1 rfl, fun h k _ => by rw [h]⟩
  have h1 := key hx (fun n hn => dbl_mem hn) (by prove_def)
  have h2 := key (F := fun n => succ (dbl n)) hy (fun n hn => succ_mem_omega (dbl_mem hn)) (by prove_def)
  have h3 : LdJn omega (lam omega dbl) (lam omega fun n => succ (dbl n)) x y w ↔
      ∀ n, n ∈ (omega : V) → app x n = app w (dbl n) ∧ app y n = app w (succ (dbl n)) :=
    forall₂_congr fun n hn => by rw [← h1 n hn, ← h2 n hn, ← forall₂_and]
  rw [h3]
  constructor
  · intro h
    rw [← jn_evn_odd hw]
    congr 1
    · exact IsFunc.ext (mem_Rl.1 (evn_mem hw)) (mem_Rl.1 hx) fun n hn => by rw [app_evn hn, (h n hn).1]
    · exact IsFunc.ext (mem_Rl.1 (odd_mem hw)) (mem_Rl.1 hy) fun n hn => by rw [app_odd hn, (h n hn).2]
  · rintro rfl n hn
    rw [app_jn_dbl hx hy hn, app_jn_succ_dbl hx hy hn]
    exact ⟨rfl, rfl⟩

theorem ld_d0_jn : D0 fun (A : ZModel.{u}) (c : Fin 6 → A) => LdJn (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  unfold LdJn; prove_d0

end Jn

/-- **Uniqueness.** Let `σ` be a map on a transitive set `K` that preserves the formulas with bounded
quantifiers, and let `E₀ ∈ K` be a code of the transitive set `N ∈ K` with the function `f ∈ K`. If `σ(E₀)` is
a code with the function `f'` and `σ` fixes the set of the reals and the numbers, then `σ` carries the set with
the code `r` for `E₀` to the set with the code `r` for `σ(E₀)`. -/
theorem ld_map_code {V W : Type u} [L.Structure V] [L.Structure W] [IsZF V] [IsZF W] {E : EndEmb V W} {K : V}
    {σ : V → W} (hσ : ∀ {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop}, D0 P → ∀ c : Fin n → V,
      (∀ i, c i ∈ K) → (P ⟨W⟩ (fun i => σ (c i)) ↔ P ⟨V⟩ c)) {E₀ N f : V} {E₀' N' f' : W}
    (h : IsTCode E₀ N f) (h' : IsTCode E₀' N' f') (hNK : N ⊆ K) (hN : N ∈ K) (hf : f ∈ K) (hE₀ : E₀ ∈ K)
    (hR : Rl V ∈ K) (hω : omega ∈ K) (h1 : σ E₀ = E₀') (h2 : σ (Rl V) = Rl W)
    (h3 : ∀ m, m ∈ (omega : V) → σ m = E m) {r : V} (hr : r ∈ Rl V) : σ (app f r) = app f' (E r) := by
  have hRK : ∀ {x : V}, x ∈ Rl V → x ∈ K := fun hx => hNK _ (h.reals_subset _ hx)
  have hoK : ∀ {x : V}, x ∈ (omega : V) → x ∈ K := fun hx => hNK _ (h.omega_subset _ hx)
  have hmem : ∀ {x y : V}, x ∈ K → y ∈ K → (σ x ∈ σ y ↔ x ∈ y) := fun {x y} hx hy =>
    hσ (P := fun _ c => c 0 ∈ c 1) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ![x, y]
      (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have hop : ∀ {x y z : V}, x ∈ K → y ∈ K → z ∈ K → (opair (σ x) (σ y) ∈ σ z ↔ opair x y ∈ z) :=
    fun {x y z} hx hy hz => hσ (P := fun _ c => opair (c 0) (c 1) ∈ c 2)
      (.opairMem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ![x, y, z]
      (by simp [Fin.forall_fin_succ, hx, hy, hz])
  have h4 : σ omega = omega := (hσ (P := fun _ c => c 0 = omega) (.isOmega ⟨_, fun _ _ => rfl⟩) ![omega]
    (by simpa using hω)).2 rfl
  -- the reals are fixed
  have h5 : ∀ {x : V}, x ∈ Rl V → σ x = E x := fun {x} hx => by
    have hx' : σ x ∈ Rl W := h2 ▸ (hmem (hRK hx) hR).2 hx
    refine IsFunc.ext (mem_Rl.1 hx') (mem_Rl.1 (E.mem_Rl_iff.2 hx)) fun n hn => ?_
    rw [← E.map_omega] at hn
    obtain ⟨n, hnω, rfl⟩ := E.mem_map.1 hn
    clear hn
    have hn := hnω
    have hm := (mem_Rl.1 hx).app_mem hn
    have h6 := (hop (hoK hn) (hoK hm) (hRK hx)).2 ((mem_Rl.1 hx).opair_app_mem hn)
    rw [h3 _ hn, h3 _ hm] at h6
    rw [← E.map_app]
    refine (((mem_Rl.1 hx').opair_mem_iff ?_).1 h6).symm
    rw [← E.map_omega]; exact E.mem_iff.2 hn
  have hδ₀ : (lam omega dbl : V) ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by
    rw [app_lam hn]; exact dbl_mem hn)
  have hδ₁ : (lam omega fun n => succ (dbl n) : V) ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by
    rw [app_lam hn]; exact succ_mem_omega (dbl_mem hn))
  -- the image of the function is a collapsing function for `σ(E₀)`
  have h6 : IsFunc (σ f) (Rl W) (σ N) := h2 ▸ (hσ (P := fun _ c => IsFunc (c 0) (c 1) (c 2))
    (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ![f, Rl V, N]
    (by simp [Fin.forall_fin_succ, hf, hR, hN])).2 h.func
  have h7 : IsTrans (σ N) := (hσ (P := fun _ c => ∀ y, y ∈ c 0 → ∀ z, z ∈ y → z ∈ c 0) (by prove_d0) ![N]
    (by simpa using hN)).2 h.trans
  have h8 : ∀ y, y ∈ σ N → ∃ x, x ∈ Rl W ∧ opair x y ∈ σ f := h2 ▸
    (hσ (P := fun _ c => ∀ y, y ∈ c 1 → ∃ x, x ∈ c 2 ∧ opair x y ∈ c 0) (by prove_d0) ![f, N, Rl V]
      (by simp [Fin.forall_fin_succ, hf, hR, hN])).2 fun y hy => by
        obtain ⟨x, hx, rfl⟩ := h.surj y hy
        exact ⟨x, hx, h.func.opair_app_mem hx⟩
  have h9 := (hσ (P := fun _ c => ∀ x, x ∈ c 2 → ∀ y, y ∈ c 2 → ∀ w, w ∈ c 2 →
      LdJn (c 4) (c 5) (c 6) x y w → ∀ u, u ∈ c 1 → ∀ v, v ∈ c 1 → opair x u ∈ c 0 → opair y v ∈ c 0 →
        (w ∈ c 3 ↔ u ∈ v)) (by unfold LdJn; prove_d0)
    ![f, N, Rl V, E₀, omega, lam omega dbl, lam omega fun n => succ (dbl n)]
    (by simp [Fin.forall_fin_succ, hf, hR, hN, hE₀, hω, hRK hδ₀, hRK hδ₁])).2
      fun x hx y hy w hw hj u hu v hv hxu hyv => by
        have hj : w = jn x y := (ldJn_iff hx hy hw).1 hj
        change w ∈ E₀ ↔ _
        rw [hj, h.iff x y hx hy, (h.func.opair_mem_iff hx).1 hxu, (h.func.opair_mem_iff hy).1 hyv]
  replace h9 : ∀ x, x ∈ Rl W → ∀ y, y ∈ Rl W → ∀ w, w ∈ Rl W →
      LdJn omega (lam omega dbl) (lam omega fun n => succ (dbl n)) x y w → ∀ u, u ∈ σ N → ∀ v, v ∈ σ N →
        opair x u ∈ σ f → opair y v ∈ σ f → (w ∈ E₀' ↔ u ∈ v) := by
    have h10 : σ (lam omega dbl) = lam omega dbl := by
      rw [h5 hδ₀, E.map_lam (F' := dbl) fun n _ => E.map_dbl n, E.map_omega]
    have h11 : σ (lam omega fun n => succ (dbl n)) = lam omega fun n => succ (dbl n) := by
      rw [h5 hδ₁, E.map_lam (F' := fun n => succ (dbl n)) fun n _ => by rw [E.map_succ, E.map_dbl],
        E.map_omega]
    rw [← h10, ← h11, ← h4, ← h1, ← h2]
    exact h9
  have hC : IsCollE E₀' (σ N) (σ f) := by
    refine ⟨h7, fun x hx => h6.app_mem hx, fun y hy => ?_, fun x y hx hy => ?_⟩
    · obtain ⟨x, hx, hxy⟩ := h8 y hy
      exact ⟨x, hx, ((h6.opair_mem_iff hx).1 hxy).symm⟩
    · exact h9 x hx y hy _ (jn_mem hx hy) ((ldJn_iff hx hy (jn_mem hx hy)).2 rfl) _ (h6.app_mem hx) _
        (h6.app_mem hy) (h6.opair_app_mem hx) (h6.opair_app_mem hy)
  have h10 := (hop (hRK hr) (hNK _ (h.mem r hr)) hf).2 (h.func.opair_app_mem hr)
  rw [h5 hr, h6.opair_mem_iff (E.mem_Rl_iff.2 hr)] at h10
  rw [h10, ld_collE_app_eq hC h'.toIsCollE (E.mem_Rl_iff.2 hr)]

/-! ### The interpretation of a code -/

omit [L.Structure W] [IsZFC W] in
theorem ld_isUB_Rl : IsUB (Rl V) := by
  have h := (isUB_empty (V := V)).compl
  rwa [show Rl V \ (∅ : V) = Rl V from SetModel.ext fun z => by simp [mem_sdiff] ] at h

theorem ld_map_cnum {m : V} (hm : m ∈ (omega : V)) : E (cnum m) = cnum (E m) := by
  rw [cnum, E.map_mk (succ_mem_omega empty_mem_omega) (cstR_mem hm), E.map_cstR, E.map_succ, E.map_empty]
  rfl

theorem ld_map_crl {y : V} (hy : y ∈ Rl V) : E (crl y) = crl (E y) := by
  rw [crl, E.map_mk empty_mem_omega hy, E.map_empty]; rfl

section Code

variable (hW : ManyWoodin V) (hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A))
  {E₀ N f : V} {N' f' : W}

include hW hI

theorem ld_interp_real_iff {A : V} (hA : IsUB A) {n : ℕ} (φ : RF n) {c : Fin n → V}
    (hc : ∀ i, c i ∈ Rl V) : φ.Real (interp E A) (fun i => E (c i)) ↔ φ.Real A c :=
  IsInterp.real_elem hW (fun A hA => ⟨_, (hI A hA).1⟩) hA (hI A hA).1 φ hc

/-- The interpretation of the set of all reals is the set of all reals. -/
theorem ld_interp_Rl : interp E (Rl V) = Rl W := by
  have h0 := ld_isUB_Rl (V := V)
  have h := ld_interp_real_iff hW hI h0 (.all (.mem 0)) (c := Fin.elim0) fun i => i.elim0
  exact Subset.antisymm (hI _ h0).1.sub fun x hx => (h.2 fun y hy => hy) x hx

/-- The interpretation of a code of a transitive set is a code of a transitive set. -/
theorem IsTCode.exists_interp (hE₀ : IsUB E₀) (h : IsTCode E₀ N f) :
    ∃ N' f', IsTCode (interp E E₀) N' f' := by
  obtain ⟨ψ, hψ⟩ := ld_exists_tcodeRF.{u}
  have h1 : TCodeCl (interp E E₀) := by
    rw [hψ ⟨W⟩ _ (fun i => E (Fin.elim0 i)), ld_interp_real_iff hW hI hE₀ ψ fun i => i.elim0, ← hψ ⟨V⟩]
    exact h.cl
  exact h1.exists_isTCode (dc_of_isZFC W)

omit hI in
/-- **The map between the coded sets is elementary.** -/
theorem IsTCode.rIn_interp (hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A))
    (hE₀ : IsUB E₀) (h : IsTCode E₀ N f) (h' : IsTCode (interp E E₀) N' f')
    {n : ℕ} (φ : L.BoundedFormula Empty n) {r : Fin n → V} (hr : ∀ i, r i ∈ Rl V) :
    RIn N' φ (fun i => app f' (E (r i))) ↔ RIn N φ fun i => app f (r i) := by
  rw [← h'.real_tr φ fun i => E.mem_Rl_iff.2 (hr i), ld_interp_real_iff hW hI hE₀ _ hr, h.real_tr φ hr]

omit hI in
/-- The map between the coded sets preserves the predicates with bounded quantifiers. -/
theorem IsTCode.d0_interp (hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A))
    (hE₀ : IsUB E₀) (h : IsTCode E₀ N f) (h' : IsTCode (interp E E₀) N' f') {n : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D0 P) {r : Fin n → V} (hr : ∀ i, r i ∈ Rl V) :
    P ⟨W⟩ (fun i => app f' (E (r i))) ↔ P ⟨V⟩ fun i => app f (r i) := by
  obtain ⟨φ, hφ, h1⟩ := hP
  rw [h1, h1, ← rIn_iff_of_delta0 h.trans hφ fun i => h.mem _ (hr i),
    ← rIn_iff_of_delta0 h'.trans hφ fun i => h'.mem _ (E.mem_Rl_iff.2 (hr i))]
  exact h.rIn_interp hW hI hE₀ h' φ hr

/-- **The value of a universally Baire set.** If `r` is a code of the universally Baire set `A` for `E₀`, then
`r` is a code of the interpretation of `A` for the interpretation of `E₀`. -/
theorem IsTCode.interp_app_eq (hE₀ : IsUB E₀) (h : IsTCode E₀ N f) (h' : IsTCode (interp E E₀) N' f') {r A : V}
    (hr : r ∈ Rl V) (hA : IsUB A) (hrA : app f r = A) : app f' (E r) = interp E A := by
  have hr' := E.mem_Rl_iff.2 hr
  -- the elements of the coded set are reals
  obtain ⟨φ, hφ⟩ : ∃ φ : RF 1, ∀ (A : ZModel.{u}) (E : A) (c : Fin 1 → A), (∀ i, c i ∈ Rl A) →
      ((∀ d, d ∈ Rl A → jn d (c 0) ∈ E → ∃ y, y ∈ Rl A ∧ EqE E d (crl y)) ↔ φ.Real E c) :=
    (by prove_ur : UR fun (A : ZModel.{u}) E (c : Fin 1 → A) =>
      ∀ d, d ∈ Rl A → jn d (c 0) ∈ E → ∃ y, y ∈ Rl A ∧ EqE E d (crl y))
  have h1 : app f' (E r) ⊆ Rl W := fun z hz => by
    obtain ⟨d, hd, hdr, rfl⟩ := (h'.mem_iff hr').1 hz
    have h2 := (hφ ⟨W⟩ (interp E E₀) (fun _ => E r) fun _ => hr').2
      ((ld_interp_real_iff hW hI hE₀ φ (c := fun _ => r) fun _ => hr).2
        ((hφ ⟨V⟩ E₀ (fun _ => r) fun _ => hr).1 fun d hd hdr => ?_))
    · obtain ⟨y, hy, h3⟩ := h2 d hd hdr
      rw [(h'.eqE_iff hd (crl_mem hy)).1 h3, h'.rl y hy]; exact hy
    · have h3 := (h.iff d r hd hr).1 hdr
      rw [hrA] at h3
      have h4 := hA.1 _ h3
      exact ⟨_, h4, (h.eqE_iff hd (crl_mem h4)).2 (h.rl _ h4).symm⟩
  -- the reals in the coded set
  have h0 := empty_mem_omega (V := V)
  have hd : jn (jn (ldgK (cstR ∅)) (ldgI V)) (ldgK r) ∈ Rl V :=
    jn_mem (jn_mem (ldgK_mem (cstR_mem h0)) ldgI_mem) (ldgK_mem hr)
  have hdig : ∀ {U : Type u} [L.Structure U] [IsZFC U] {r x : U}, r ∈ Rl U → x ∈ Rl U →
      ubDig (jn (jn (ldgK (cstR ∅)) (ldgI U)) (ldgK r)) x = jn (crl x) r := fun {U} _ _ {r x} hr hx => by
    have h1 := cstR_mem (empty_mem_omega (V := U))
    rw [ubDig_jn (jn_mem (ldgK_mem h1) ldgI_mem) (ldgK_mem hr) hx, ubDig_jn (ldgK_mem h1) ldgI_mem hx,
      ubDig_ldgI hx, ubDig_ldgK hr hx, ubDig_ldgK h1 hx]
    rfl
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  all_goals
    have hxR : x ∈ Rl W := by first | exact h1 x hx | exact (hI A hA).1.sub x hx
    have h2 := (hI A hA).1.digits_iff hd (hI E₀ hE₀).1 (fun w hw => by
      rw [hdig hr hw, h.iff _ _ (crl_mem hw) hr, h.rl w hw, hrA]) hxR
    rw [show E (jn (jn (ldgK (cstR ∅)) (ldgI V)) (ldgK r)) = jn (jn (ldgK (cstR ∅)) (ldgI W)) (ldgK (E r)) by
      rw [E.map_jn (jn_mem (ldgK_mem (cstR_mem h0)) ldgI_mem) (ldgK_mem hr),
        E.map_jn (ldgK_mem (cstR_mem h0)) ldgI_mem, map_ldgI, map_ldgK, map_ldgK, E.map_cstR, E.map_empty],
      hdig hr' hxR, h'.iff _ _ (crl_mem hxR) hr',
      h'.rl x hxR] at h2
  · exact h2.2 hx
  · exact h2.1 hx

/-- **The maps do not depend on the codes.** If the sets that `r₁` codes for `E₁` and `r₂` codes for `E₂` are
equal, then the sets that they code for the interpretations of `E₁` and `E₂` are equal. The sets `E₁` and `E₂`
and their collapsing functions are elements of a transitive set that is coded by a third universally Baire set,
and the claim follows from the uniqueness of the map that is given by this set (`ld_map_code`). -/
theorem IsTCode.interp_eq {E₁ E₂ N₁ N₂ f₁ f₂ : V} {N₁' N₂' f₁' f₂' : W} (hE₁ : IsUB E₁) (hE₂ : IsUB E₂)
    (h₁ : IsTCode E₁ N₁ f₁) (h₁' : IsTCode (interp E E₁) N₁' f₁') (h₂ : IsTCode E₂ N₂ f₂)
    (h₂' : IsTCode (interp E E₂) N₂' f₂') {r₁ r₂ : V} (hr₁ : r₁ ∈ Rl V) (hr₂ : r₂ ∈ Rl V)
    (h : app f₁ r₁ = app f₂ r₂) : app f₁' (E r₁) = app f₂' (E r₂) := by
  classical
  obtain ⟨C, hC, hC₁, hC₂⟩ := ld_exists_ub_join hW hE₁ hE₂
  obtain ⟨T₁, hT₁, h1⟩ := h₁.exists_small hE₁.1
  obtain ⟨T₂, hT₂, h2⟩ := h₂.exists_small hE₂.1
  obtain ⟨φ, -, h3⟩ := ld_exists_ub_code hW (n := 0) (P := fun _ c => c 0 = c 0)
    (.of_d0 (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
  obtain ⟨E₃, N₃, f₃, hE₃, h₃, hTN, -⟩ := h3 hC ((hT₁.mono hC₁).union (hT₂.mono hC₂)) Fin.elim0 ∅
    (fun i => i.elim0) (InL.ord _ isOrd_empty) rfl
  obtain ⟨N₃', f₃', h₃'⟩ := h₃.exists_interp hW hI hE₃
  choose! ρ hρ hρ' using h₃.surj
  let σ : V → W := fun x => app f₃' (E (ρ x))
  have hσ : ∀ r, r ∈ Rl V → σ (app f₃ r) = app f₃' (E r) := fun r hr => by
    have h4 := h₃.mem r hr
    exact (h₃.d0_interp hW hI hE₃ h₃' (P := fun _ c => c 0 = c 1)
      (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (r := ![ρ (app f₃ r), r])
      (Fin.forall_fin_two.2 ⟨hρ _ h4, hr⟩)).2 (hρ' _ h4)
  have hσ' : ∀ {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop}, D0 P → ∀ c : Fin n → V,
      (∀ i, c i ∈ N₃) → (P ⟨W⟩ (fun i => σ (c i)) ↔ P ⟨V⟩ c) := fun {n P} hP c hc => by
    have h4 := h₃.d0_interp hW hI hE₃ h₃' hP (r := fun i => ρ (c i)) fun i => hρ _ (hc i)
    rwa [show (fun i => app f₃ (ρ (c i))) = c from funext fun i => hρ' _ (hc i)] at h4
  have hub : ∀ A, IsUB A → A ∈ N₃ → σ A = interp E A := fun A hA hAN =>
    h₃.interp_app_eq hW hI hE₃ h₃' (hρ A hAN) hA (hρ' A hAN)
  have key : ∀ {E₁ N₁ f₁ T₁ : V} {N₁' f₁' : W} {r₁ : V}, IsUB E₁ → IsTCode E₁ N₁ f₁ →
      IsTCode (interp E E₁) N₁' f₁' → T₁ ⊆ N₃ → (N₁ ⊆ T₁ ∧ N₁ ∈ T₁ ∧ f₁ ∈ T₁ ∧ E₁ ∈ T₁ ∧ Rl V ∈ T₁ ∧
        omega ∈ T₁) → r₁ ∈ Rl V → σ (app f₁ r₁) = app f₁' (E r₁) := by
    rintro E₁ N₁ f₁ T₁ N₁' f₁' r₁ hE₁ h₁ h₁' hT ⟨h4, h5, h6, h7, h8, h9⟩ hr₁
    refine ld_map_code hσ' h₁ h₁' (Subset.trans h4 hT) (hT _ h5) (hT _ h6) (hT _ h7) (hT _ h8) (hT _ h9)
      (hub _ hE₁ (hT _ h7)) ?_ (fun m hm => ?_) hr₁
    · rw [hub _ ld_isUB_Rl (hT _ h8), ld_interp_Rl hW hI]
    · have h10 := hσ _ (cnum_mem hm)
      rw [h₃.num m hm] at h10
      rw [h10, ld_map_cnum hm]
      exact h₃'.num _ (by rw [← E.map_omega]; exact E.mem_iff.2 hm)
  rw [← key hE₁ h₁ h₁' (fun z hz => hTN z (mem_union.2 (.inl hz))) h1 hr₁,
    ← key hE₂ h₂ h₂' (fun z hz => hTN z (mem_union.2 (.inr hz))) h2 hr₂, h]

end Code

/-! ### The value of a set -/

section Value

/-- The set `y` of `W` is the value of the set `x` of `V`: for some universally Baire set `E₀` that codes a
transitive set, the real `r` is a code of `x` for `E₀` and a code of `y` for the interpretation of `E₀`. -/
def IsItp {V W : Type u} [L.Structure V] [L.Structure W] [IsZF V] [IsZF W] (E : EndEmb V W) (x : V) (y : W) :
    Prop := ∃ E₀ N f N' f' r, IsUB E₀ ∧ IsTCode E₀ N f ∧ IsTCode (interp E E₀) N' f' ∧ r ∈ Rl V ∧
      app f r = x ∧ app f' (E r) = y

variable (hW : ManyWoodin V) (hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A))

include hW hI

theorem IsItp.unique {x : V} {y y' : W} (h : IsItp E x y) (h' : IsItp E x y') : y = y' := by
  obtain ⟨E₁, N₁, f₁, N₁', f₁', r₁, hE₁, h₁, h₁', hr₁, rfl, rfl⟩ := h
  obtain ⟨E₂, N₂, f₂, N₂', f₂', r₂, hE₂, h₂, h₂', hr₂, h3, rfl⟩ := h'
  exact h₁.interp_eq hW hI hE₁ hE₂ h₁' h₂ h₂' hr₁ hr₂ h3.symm

omit hW hI in
/-- The sets with a value are elements of `L_Θ(Γ^∞, ℝ)`. -/
theorem IsItp.left_mem {x : V} {y : W} (h : IsItp E x y) : x ∈ LTh V := by
  obtain ⟨E₀, N, f, N', f', r, hE₀, h₁, h₁', hr, rfl, rfl⟩ := h
  obtain ⟨T, hT, hNT, -⟩ := h₁.exists_small hE₀.1
  exact hT.mem_lTh hE₀ (hNT _ (h₁.mem _ hr))

omit hW in
/-- The value of an element of `L_Θ(Γ^∞, ℝ)` is an element of the set `L_Θ(Γ^∞, ℝ)` of `W`. -/
theorem IsItp.mem_lTh {x : V} {y : W} (h : IsItp E x y) : y ∈ LTh W := by
  obtain ⟨E₀, N, f, N', f', r, hE₀, h₁, h₁', hr, rfl, rfl⟩ := h
  have hB := (hI E₀ hE₀).2
  obtain ⟨T, hT, hNT, -⟩ := h₁'.exists_small hB.1
  exact hT.mem_lTh hB (hNT _ (h₁'.mem _ (E.mem_Rl_iff.2 hr)))

/-- **Values and absolute relations.** Let the absolute relation `P(c, y)` be true, where the `c(i)` are
elements of `L_Θ(Γ^∞, ℝ)` and `y` is constructible from a universally Baire set and the reals. Then there is
`y'` such that `P(c, y')` is true in `V` and in `W` for the values of the `c(i)` and of `y'`. -/
theorem ld_exists_values {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hP : D1 P) {c : Fin n → V}
    (hc : ∀ i, c i ∈ LTh V) {y : V} (hy : ∃ C, IsUB C ∧ InL (opair C (Rl V)) y)
    (h : P ⟨V⟩ (Fin.snoc c y)) : ∃ (c' : Fin n → W) (y' : V) (z : W), (∀ i, IsItp E (c i) (c' i)) ∧
      IsItp E y' z ∧ P ⟨V⟩ (Fin.snoc c y') ∧ P ⟨W⟩ (Fin.snoc c' z) := by
  obtain ⟨C, T, hC, hT, hcT⟩ := ld_exists_small_tuple hW hc
  obtain ⟨D, hD, hyD⟩ := hy
  obtain ⟨B, hB, hCB, hDB⟩ := ld_exists_ub_join hW hC hD
  obtain ⟨φ, h1, h2⟩ := ld_exists_ub_code hW hP
  obtain ⟨E₀, N, f, hE₀, h₀, hTN, y', hy', h3⟩ := h2 hB (hT.mono hCB) c y hcT
    (InL.trans (InL.opair_mem hDB (inL_right _ _)) hyD) h
  obtain ⟨N', f', h₀'⟩ := h₀.exists_interp hW hI hE₀
  choose r hr hrc using fun i => h₀.surj (c i) (hTN _ (hcT i))
  obtain ⟨s, hs, rfl⟩ := h₀.surj y' hy'
  have h4 : (fun i => app f ((Fin.snoc r s : Fin (n + 1) → V) i)) = Fin.snoc c (app f s) :=
    funext fun i => Fin.lastCases (by simp) (fun i => by simp [hrc]) i
  have h5 : (fun i => app f' (E ((Fin.snoc r s : Fin (n + 1) → V) i))) =
      Fin.snoc (fun i => app f' (E (r i))) (app f' (E s)) :=
    funext fun i => Fin.lastCases (by simp) (fun i => by simp) i
  have h6 := h₀.rIn_interp hW hI hE₀ h₀' φ (r := Fin.snoc r s) (ld_snoc_mem hr hs)
  rw [h4, h5] at h6
  refine ⟨fun i => app f' (E (r i)), app f s, app f' (E s),
    fun i => ⟨E₀, N, f, N', f', r i, hE₀, h₀, h₀', hr i, hrc i, rfl⟩,
    ⟨E₀, N, f, N', f', s, hE₀, h₀, h₀', hs, rfl, rfl⟩,
    h1 ⟨V⟩ N _ h₀.trans (ld_snoc_mem (fun i => hTN _ (hcT i)) hy') h3,
    h1 ⟨W⟩ N' _ h₀'.trans (ld_snoc_mem (fun i => h₀'.mem _ (E.mem_Rl_iff.2 (hr i)))
      (h₀'.mem _ (E.mem_Rl_iff.2 hs))) (h6.2 h3)⟩

/-- Every element of `L_Θ(Γ^∞, ℝ)` has a value. -/
theorem exists_isItp {x : V} (hx : x ∈ LTh V) : ∃ y, IsItp E x y := by
  obtain ⟨c', -, -, h, -⟩ := ld_exists_values hW hI (n := 1) (P := fun _ c => c 0 = c 0)
    (.of_d0 (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) (c := ![x]) (by simpa using hx)
    (y := ∅) ⟨∅, isUB_empty, InL.ord _ isOrd_empty⟩ rfl
  exact ⟨_, h 0⟩

/-- **Absolute relations are preserved.** -/
theorem IsItp.d1_iff {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D1 P) {c : Fin n → V}
    {c' : Fin n → W} (h : ∀ i, IsItp E (c i) (c' i)) : P ⟨W⟩ c' ↔ P ⟨V⟩ c := by
  have key : ∀ {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop}, D1 P → P ⟨V⟩ c → P ⟨W⟩ c' := fun {P} hP h1 => by
    obtain ⟨c'', y', z, h2, -, -, h3⟩ := ld_exists_values hW hI (P := fun A c => P A (Fin.init c))
      ⟨hP.pos.rename Fin.castSucc, hP.neg.rename Fin.castSucc⟩ (fun i => (h i).left_mem) (y := ∅)
      ⟨∅, isUB_empty, InL.ord _ isOrd_empty⟩ (by rwa [Fin.init_snoc])
    rw [Fin.init_snoc] at h3
    rwa [show c' = c'' from funext fun i => (h i).unique hW hI (h2 i)]
  exact ⟨fun h1 => by_contra fun h2 => key hP.not h2 h1, key hP⟩

/-- **`Σ₁` functions are preserved.** If the `Σ₁` function `g` is defined by one formula in all models, then the
value of `g(c)` is `g` at the values of the `c(i)`. -/
theorem IsItp.s1t {n : ℕ} {g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hg : S1T g) {c : Fin n → V}
    {c' : Fin n → W} (h : ∀ i, IsItp E (c i) (c' i)) : IsItp E (g ⟨V⟩ c) (g ⟨W⟩ c') := by
  have hP : D1 fun (A : ZModel.{u}) (c : Fin (n + 1) → A) => c (Fin.last n) = g A (Fin.init c) :=
    .eq (.var _) hg.comp_init
  obtain ⟨C, T, hC, hT, hcT⟩ := ld_exists_small_tuple hW fun i => (h i).left_mem
  have h1 : InL (opair C (Rl V)) (g ⟨V⟩ c) := by
    have h2 := hg.map_endEmb (InL.emb (opair C (Rl V))) fun i => ⟨c i, hT.mem (hcT i)⟩
    exact h2 ▸ (g ⟨_⟩ fun i => (⟨c i, hT.mem (hcT i)⟩ : classSub (InL (opair C (Rl V))))).property
  obtain ⟨c'', y', z, h2, h3, h4, h5⟩ := ld_exists_values hW hI hP (fun i => (h i).left_mem)
    ⟨C, hC, h1⟩ (by rw [Fin.snoc_last, Fin.init_snoc])
  rw [Fin.snoc_last, Fin.init_snoc] at h4 h5
  rw [show c' = c'' from funext fun i => (h i).unique hW hI (h2 i), ← h4, ← h5]
  exact h3

end Value

end Woodin2019
