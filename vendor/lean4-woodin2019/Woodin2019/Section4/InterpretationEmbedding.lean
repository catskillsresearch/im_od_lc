module

public import Woodin2019.Section4.InterpretationFormulas
public import Woodin2019.Section4.SealingFromTowers

/-!
# The embeddings `π_GH` (Definition 4.6)

Suppose that there is a proper class of Woodin cardinals, and let `V[G] ⊆ V[H]` be generic extensions of `V`.
There is exactly one `Σ₀`-embedding `π` of `L_{Θ_G}(Γ^∞_G, ℝ_G)` in `L_{Θ_H}(Γ^∞_H, ℝ_H)` with `π(A) = A_H` for
all `A ∈ Γ^∞_G`. The notes state this without a proof.

* **Existence.** Every element `x` of `L_{Θ_G}(Γ^∞_G, ℝ_G)` is an element of a transitive set that is coded by
  a universally Baire set `E₀`. The interpretation of `E₀` codes a transitive set in `V[H]`, and the value of
  `x` is the element of it with the code of `x` (`IsItp`, in `InterpretationMaps.lean`). By the axiom of
  collection in `V[G]` the function `A ↦ A_H` is an element of `V[H]` (`ld_exists_interp_graph`), and so the
  function that carries `x` to its value is an element of `V[H]` (`exists_isPiGH`).
* **Uniqueness.** A `Σ₀`-embedding with `π(A) = A_H` fixes the reals. It carries the function that collapses
  `E₀` to the function that collapses the interpretation of `E₀`, and so it carries `x` to the value of `x`
  (`IsPiGH.app_eq`).

* `isTrans_lTh`: the set `L_Θ(Γ^∞, ℝ)` is transitive.
* `IsPiGH.d0_iff`: the embedding `π_GH` preserves the predicates with bounded quantifiers.
* `definition4_6`: the existence and the uniqueness of `π_GH`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-- Truth in the class of the elements of the set `A` is truth in the set `A`. -/
theorem ld_rC_mem_iff {V : Type u} [L.Structure V] {A : V} {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ c : Fin n → V, RC (· ∈ A) φ c ↔ RIn A φ c := by
  induction φ with
  | falsum | equal | rel => exact fun _ => Iff.rfl
  | imp _ _ h1 h2 => exact fun c => imp_congr (h1 c) (h2 c)
  | all _ h => exact fun c => forall₂_congr fun x _ => h _

/-- The set `L_Θ(Γ^∞, ℝ)` is transitive. -/
theorem isTrans_lTh {V : Type u} [L.Structure V] [IsZF V] : IsTrans (LTh V) := fun x hx y hy => by
  obtain ⟨A, hA, hx⟩ := (mem_bigU).1 hx
  exact (mem_bigU).2 ⟨A, hA, isTrans_Lv _ _ x hx y hy⟩

/-- Truth of a formula with bounded quantifiers in a transitive set. -/
theorem ld_rC_delta0 {V : Type u} [L.Structure V] {N : V} (hN : IsTrans N) {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hφ : IsDelta0 φ) {c : Fin n → V} (hc : ∀ i, c i ∈ N) :
    RC (· ∈ N) φ c ↔ φ.Realize Empty.elim c :=
  (ld_rC_mem_iff φ c).trans (rIn_iff_of_delta0 hN hφ hc)

section Map

variable {V W : Type u} [L.Structure V] [L.Structure W] [IsZFC V] [IsZFC W] {E : EndEmb V W}

omit [IsZFC V] [IsZFC W] in
/-- The embedding `π_GH` preserves the predicates with bounded quantifiers. -/
theorem IsPiGH.d0_iff [IsZF V] [IsZF W] {π : W} (hπ : IsPiGH E π) {n : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D0 P) {c : Fin n → V} (hc : ∀ i, c i ∈ LTh V) :
    P ⟨W⟩ (fun i => app π (E (c i))) ↔ P ⟨V⟩ c := by
  have hc' : ∀ i, E (c i) ∈ E (LTh V) := fun i => E.mem_iff.2 (hc i)
  obtain ⟨φ, hφ, h1⟩ := hP
  rw [h1, h1, ← ld_rC_delta0 isTrans_lTh hφ fun i => hπ.1.1.app_mem (hc' i), hπ.1.2 φ hφ _ hc',
    ld_rC_delta0 (E.isTrans_iff.2 isTrans_lTh) hφ hc', E.realize_delta0 hφ]

variable (hW : ManyWoodin V) (hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A))

include hW hI

/-- **Uniqueness of `π_GH`.** The embedding `π_GH` carries `x` to the value of `x`. -/
theorem IsPiGH.app_eq {π : W} (hπ : IsPiGH E π) {x : V} {y : W} (h : IsItp E x y) : app π (E x) = y := by
  obtain ⟨E₀, N, f, N', f', r, hE₀, h₀, h₀', hr, rfl, rfl⟩ := h
  obtain ⟨T, hT, hNT, hN, hf, hET, hR, hω⟩ := h₀.exists_small hE₀.1
  have hTL : ∀ z, z ∈ T → z ∈ LTh V := fun z => hT.mem_lTh hE₀
  refine ld_map_code (σ := fun x => app π (E x)) (fun hP c hc => hπ.d0_iff hP hc) h₀ h₀'
    (fun z hz => hTL z (hNT z hz)) (hTL _ hN) (hTL _ hf) (hTL _ hET) (hTL _ hR) (hTL _ hω) (hπ.2 _ hE₀)
    ((hπ.2 _ ld_isUB_Rl).trans (ld_interp_Rl hW hI)) (fun m hm => ?_) hr
  -- the numbers are fixed
  have hωL : ∀ m, m ∈ (omega : V) → m ∈ LTh V := fun m hm => hTL m (hT.1 _ hω m hm)
  refine omega_induction (P := fun m => app π m = m) (by prove_def) ?_ (fun n hn ih => ?_)
    (show E m ∈ (omega : W) by rw [← E.map_omega]; exact E.mem_iff.2 hm)
  · have h1 := (hπ.d0_iff (P := fun _ c => ∀ x, x ∉ c 0) (.isEmpty ⟨_, fun _ _ => rfl⟩) (c := ![∅])
      (by simpa using hωL _ empty_mem_omega)).2 notMem_empty
    simp only [Matrix.cons_val_zero, E.map_empty] at h1
    exact eq_empty_iff.2 h1
  · rw [← E.map_omega] at hn
    obtain ⟨n, hn', rfl⟩ := E.mem_map.1 hn
    have h1 := (hπ.d0_iff (P := fun _ c => c 0 = succ (c 1)) (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (c := ![succ n, n]) (Fin.forall_fin_two.2 ⟨hωL _ (succ_mem_omega hn'), hωL _ hn'⟩)).2 rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, E.map_succ] at h1
    rw [h1, ih]

/-- Two embeddings `π_GH` are equal. -/
theorem IsPiGH.unique {π π' : W} (h : IsPiGH E π) (h' : IsPiGH E π') : π = π' :=
  h.1.1.ext h'.1.1 fun x hx => by
    obtain ⟨x, hx', rfl⟩ := E.mem_map.1 hx
    obtain ⟨y, hy⟩ := exists_isItp hW hI hx'
    rw [h.app_eq hW hI hy, h'.app_eq hW hI hy]

/-- **Existence of `π_GH`.** If the function `A ↦ A_W` on the universally Baire sets of `V` is given by a set
`J` of `W`, then the function that carries each element of `L_Θ(Γ^∞, ℝ)` to its value is a set of `W`, and it
is the embedding `π_GH`. -/
theorem exists_isPiGH {J : W}
    (hJ : ∀ a B, opair a B ∈ J ↔ ∃ A, IsUB A ∧ a = E A ∧ B = interp E A) : ∃ π, IsPiGH E π := by
  -- the codes of the elements of `L_Θ(Γ^∞, ℝ)` in `V`
  obtain ⟨Q, hQ⟩ : ∃ Q : V, ∀ q, q ∈ Q ↔ ∃ E₀ r x N f, q = opair E₀ (opair r x) ∧ IsUB E₀ ∧ r ∈ Rl V ∧
      x ∈ LTh V ∧ IsTCode E₀ N f ∧ app f r = x := by
    refine ⟨sep (prod (uBs V) (prod (Rl V) (LTh V))) fun q =>
      ∃ N f, IsTCode (pfst q) N f ∧ app f (pfst (psnd q)) = psnd (psnd q), fun q => ?_⟩
    rw [mem_sep]
    constructor
    · rintro ⟨hq, N, f, h1, h2⟩
      obtain ⟨E₀, z, hE₀, hz, rfl⟩ := mem_prod.1 hq
      obtain ⟨r, x, hr, hx, rfl⟩ := mem_prod.1 hz
      simp only [pfst_opair, psnd_opair] at h1 h2
      exact ⟨E₀, r, x, N, f, rfl, mem_uBs.1 hE₀, hr, hx, h1, h2⟩
    · rintro ⟨E₀, r, x, N, f, rfl, hE₀, hr, hx, h1, h2⟩
      exact ⟨by simp [mem_uBs, hE₀, hr, hx], N, f, by simpa using h1, by simpa using h2⟩
  obtain ⟨π, hπ⟩ : ∃ π : W, ∀ p, p ∈ π ↔ ∃ x y, IsItp E x y ∧ p = opair (E x) y := by
    refine ⟨sep (prod (E (LTh V)) (LTh W)) fun p => ∃ q B N f, q ∈ E Q ∧ opair (pfst q) B ∈ J ∧
      IsTCode B N f ∧ psnd (psnd q) = pfst p ∧ app f (pfst (psnd q)) = psnd p, fun p => ?_⟩
    rw [mem_sep]
    constructor
    · rintro ⟨hp, q, B, N', f', hq, hB, h', h1, h2⟩
      obtain ⟨q, hq', rfl⟩ := E.mem_map.1 hq
      obtain ⟨E₀, r, x, N, f, rfl, hE₀, hr, hx, h, h3⟩ := (hQ q).1 hq'
      obtain ⟨x', y, -, -, rfl⟩ := mem_prod.1 hp
      simp only [E.map_opair, pfst_opair, psnd_opair] at hB h1 h2
      obtain ⟨A, -, hA, rfl⟩ := (hJ _ _).1 hB
      obtain rfl := E.inj hA
      exact ⟨x, y, ⟨E₀, N, f, N', f', r, hE₀, h, h', hr, h3, h2⟩, by rw [h1]⟩
    · rintro ⟨x, y, h, rfl⟩
      have hx := h.left_mem
      have hy := h.mem_lTh hI
      obtain ⟨E₀, N, f, N', f', r, hE₀, h, h', hr, h3, h2⟩ := h
      refine ⟨by simp [E.mem_iff, hx, hy], E (opair E₀ (opair r x)), interp E E₀, N', f',
        E.mem_iff.2 ((hQ _).2 ⟨E₀, r, x, N, f, rfl, hE₀, hr, hx, h, h3⟩), ?_, h', ?_, ?_⟩
      · rw [E.map_opair, pfst_opair]; exact (hJ _ _).2 ⟨E₀, hE₀, rfl, rfl⟩
      · simp [E.map_opair]
      · simpa [E.map_opair] using h2
  have hf : IsFunc π (E (LTh V)) (LTh W) := by
    refine ⟨fun p hp => ?_, fun x' hx' => ?_⟩
    · obtain ⟨x, y, h, rfl⟩ := (hπ p).1 hp
      exact opair_mem_prod.2 ⟨E.mem_iff.2 h.left_mem, h.mem_lTh hI⟩
    · obtain ⟨x, hx, rfl⟩ := E.mem_map.1 hx'
      obtain ⟨y, hy⟩ := exists_isItp hW hI hx
      refine ⟨y, (hπ _).2 ⟨x, y, hy, rfl⟩, fun y' hy' => ?_⟩
      obtain ⟨x₁, y₁, h1, h2⟩ := (hπ _).1 hy'
      obtain ⟨h3, rfl⟩ := opair_inj.1 h2
      obtain rfl := E.inj h3
      exact h1.unique hW hI hy
  have happ : ∀ {x y}, IsItp E x y → app π (E x) = y := fun {x y} h =>
    ((hf.opair_mem_iff (E.mem_iff.2 h.left_mem)).1 ((hπ _).2 ⟨x, y, h, rfl⟩)).symm
  refine ⟨π, ⟨hf, fun φ hφ c hc => ?_⟩, fun A hA => happ (isItp_interp hW hI hA)⟩
  -- the function preserves the formulas with bounded quantifiers
  choose d hd hdc using fun i => E.mem_map.1 (hc i)
  obtain rfl : c = fun i => E (d i) := funext hdc
  choose y hy using fun i => exists_isItp hW hI (hd i)
  rw [ld_rC_delta0 isTrans_lTh hφ fun i => hf.app_mem (hc i),
    ld_rC_delta0 (E.isTrans_iff.2 isTrans_lTh) hφ hc, E.realize_delta0 hφ,
    show (fun i => app π (E (d i))) = y from funext fun i => happ (hy i)]
  exact IsItp.d1_iff hW hI (P := fun _ c => φ.Realize Empty.elim c)
    (.of_d0 ⟨φ, hφ, fun _ _ => Iff.rfl⟩) hy

end Map

/-! ### Generic extensions -/

section Generic

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ ℙ' : ForcingNotion V}

/-- **The interpretations form a set of `V[H]`.** Let `V[G] ⊆ V[H]` be generic extensions of `V`. The function
`A ↦ A_H` on the universally Baire sets of `V[G]` is an element of `V[H]`: the axiom of collection in `V[G]`
gives a set that contains, for each `A`, a tree whose projection in `V[H]` is `A_H`. -/
theorem ld_exists_interp_graph (G : Generic ℙ) (H : Generic ℙ') (E : EndEmb G.Ext H.Ext)
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) :
    ∃ J : H.Ext, ∀ a B, opair a B ∈ J ↔ ∃ A, IsUB A ∧ a = E A ∧ B = interp E A := by
  have hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A) := fun _ =>
    ld_exists_interp_ext G H E hE
  obtain ⟨𝕋, K, F, hF⟩ := ld_exists_quotient_equiv G H E hE
  let F' : EndEmb H.Ext K.Ext := EndEmb.mk F (fun _ _ => mem_equiv F) F.injective fun _ u _ =>
    ⟨F.symm u, (F.apply_symm_apply u).symm⟩
  have hF' : ∀ x, F' (E x) = K.chkEmb x := hF
  have hC : ∀ {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → G.Ext) → G.Ext}, DT f₁ → DT f₂ → DT f₃ → DT f₄ →
      DP fun c => SetModel.IsCompl 𝕋 (f₁ c) (f₂ c) (f₃ c) (f₄ c) := fun h₁ h₂ h₃ h₄ =>
    (Seal.DP.isCompl 𝕋).subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption
  have hD : DP fun c : Fin 2 → G.Ext =>
      ∃ S T lam, SetModel.IsCompl 𝕋 (c 0) S T lam ∧ c 1 = opair (c 0) (opair S lam) := by
    refine .ex (.ex (.ex (.and (hC ?_ ?_ ?_ ?_) ?_))) <;> prove_def
  obtain ⟨b, hb⟩ := exists_collection (F := fun A q =>
    ∃ S T lam, SetModel.IsCompl 𝕋 A S T lam ∧ q = opair A (opair S lam)) (uBs G.Ext) (fun A hA => by
      obtain ⟨S, T, lam, h⟩ := (mem_uBs.1 hA).exists_isCompl 𝕋
      exact ⟨_, S, T, lam, h, rfl⟩) hD
  let 𝒬 := sep b fun q => ∃ A, A ∈ uBs G.Ext ∧ ∃ S T lam, SetModel.IsCompl 𝕋 A S T lam ∧
    q = opair A (opair S lam)
  have h𝒬 : ∀ q, q ∈ 𝒬 ↔ q ∈ b ∧ ∃ A, A ∈ uBs G.Ext ∧ ∃ S T lam, SetModel.IsCompl 𝕋 A S T lam ∧
      q = opair A (opair S lam) := fun q => mem_sep (by
    refine .ex (.and (by prove_def) (.ex (.ex (.ex (.and (hC ?_ ?_ ?_ ?_) ?_))))) <;> prove_def)
  -- the trees give the interpretation in `V[H]`
  have key : ∀ {A S T lam : G.Ext}, IsUB A → SetModel.IsCompl 𝕋 A S T lam →
      proj (E S) (E lam) = interp E A := fun {A S T lam} hA h => by
    have h1 := h.generic K
    simp only [← hF'] at h1
    exact IsInterp.unique ⟨lam, S, T, h.isOrd, h.tree₀, h.tree₁, h.proj₀.symm, h.proj₁.symm,
      ubCompl_down E F' h.tree₀ h.tree₁ h1, rfl⟩ (hI A hA).1
  refine ⟨repl (E 𝒬) fun q => opair (pfst q) (proj (pfst (psnd q)) (psnd (psnd q))), fun a B => ?_⟩
  rw [mem_repl]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨q, hq', rfl⟩ := E.mem_map.1 hq
    obtain ⟨-, A, hA, S, T, lam, h1, rfl⟩ := (h𝒬 q).1 hq'
    simp only [E.map_opair, pfst_opair, psnd_opair, opair_inj] at h
    exact ⟨A, mem_uBs.1 hA, h.1, h.2.trans (key (mem_uBs.1 hA) h1)⟩
  · rintro ⟨A, hA, rfl, rfl⟩
    obtain ⟨q, hq, S, T, lam, h1, rfl⟩ := hb A (mem_uBs.2 hA)
    refine ⟨_, E.mem_iff.2 ((h𝒬 _).2 ⟨hq, A, mem_uBs.2 hA, S, T, lam, h1, rfl⟩), ?_⟩
    simp only [E.map_opair, pfst_opair, psnd_opair, key hA h1]

/-- **Definition 4.6** (`def:4.6`), the existence and the uniqueness of `π_GH`. Suppose that there is a
proper class of Woodin cardinals and that `V[G] ⊆ V[H]` are generic extensions of `V`. Then in `V[H]`
there is exactly one `Σ₀`-embedding `π` of `L_{Θ_G}(Γ^∞_G, ℝ_G)` in `L_{Θ_H}(Γ^∞_H, ℝ_H)` with
`π(A) = A_H` for all `A ∈ Γ^∞_G`. -/
theorem definition4_6 (hW : ManyWoodin V) (G : Generic ℙ) (H : Generic ℙ') (E : EndEmb G.Ext H.Ext)
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) : ∃! π, IsPiGH E π := by
  have hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A) := fun _ =>
    ld_exists_interp_ext G H E hE
  have hW' := ld_manyWoodin_ext hW G
  obtain ⟨J, hJ⟩ := ld_exists_interp_graph G H E hE
  obtain ⟨π, hπ⟩ := exists_isPiGH hW' hI hJ
  exact ⟨π, hπ, fun π' hπ' => hπ'.unique hW' hI hπ⟩

end Generic

end Woodin2019
