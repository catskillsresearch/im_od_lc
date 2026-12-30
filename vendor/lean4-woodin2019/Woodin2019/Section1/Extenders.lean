module

public import Woodin2019.Section6.ClassMaps
public import SetModel.SetTheory.Collapse

/-!
# Extenders and their ultrapowers (Section 1.4)

Let `N` and `M` be inner models, let `j : N → M` be an elementary embedding and let `η` be an ordinal.
This file constructs the ultrapower of `N` by the `N`-extender `E = derExt N j η` of length `η` defined
by `j`, as the transitive collapse of the class

`X_E = {j(f)(s) | f : [η̄]^{<ω} → N, f ∈ N, s ∈ [η]^{<ω}}`,

where `η̄` is the least ordinal with `η ≤ j(η̄)`.

## Main definitions

* `clsCol X`: the transitive collapse of the class `X`.
* `seedHull N j η`: the class `X_E`.

## Main results

* `lc_los`: Łoś's theorem for the values `j(g)(s)`.
* `lc_common_uniform`: finitely many values `j(f_i)(t_i)` are values `j(g_i)(s)` at one finite set `s`.
* `lc_tarskiVaught`, `lc_rC_clsCol`: `X_E` is an elementary submodel of `M`.
* `lc_exists_ult`: the collapse of `X_E` is the ultrapower of `N` by `E`.
* `lc_factor_map`: for each ultrapower embedding `j_E : N → M_E` of `E` there is an elementary embedding
  `k : M_E → M` with `j = k ∘ j_E` that is the identity on `η`.
* `IsClassEmb.exists_isUltExt`: the existence of `j_E`, `M_E` and `k`.
* `IsUltExt.unique`: the ultrapower embedding is determined by `N`, `E` and `η`.
* `IsUltExt.isInnerModel`: the ultrapower of an inner model is an inner model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### The transitive collapse of a class -/

section Collapse

variable [IsZF V] {X : V → Prop}

/-- The value at `x` of the transitive collapse of the class `X`. -/
noncomputable def clsCol (X : V → Prop) (x : V) : V := col (sep (tc (upair x x)) X) x

theorem DT.lc_clsCol (hX : DP fun c : Fin 1 → V => X (c 0)) {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => clsCol X (f c) := by
  have hX' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => X (f c) := fun h => DP.comp₁ hX h
  unfold clsCol
  exact DT.col (DT.sep (by prove_def) (hX' (.var _))) hf

/-- The collapse of a class can be computed in every transitive set. -/
theorem lc_col_cls (hX : DP fun c : Fin 1 → V => X (c 0)) {T x : V} (hT : IsTrans T) (hx : x ∈ T)
    (hxX : X x) : col (sep T X) x = clsCol X x := by
  have hm : ∀ T z, z ∈ sep T X ↔ z ∈ T ∧ X z := fun T z => mem_sep hX
  have hxt : x ∈ tc (upair x x) := subset_tc _ _ (mem_upair.2 (.inl rfl))
  have hs : tc (upair x x) ⊆ T := tc_subset hT fun z hz => by
    rcases mem_upair.1 hz with rfl | rfl <;> exact hx
  refine (col_congr (T := tc (upair x x)) (fun y hy _ z hz _ => isTrans_tc _ y hy z hz)
    (fun z hz => ?_) (fun y hy _ z hz _ => isTrans_tc _ y hy z hz) hxt ((hm _ _).2 ⟨hxt, hxX⟩)).symm
  rw [hm, hm]
  exact and_congr_left fun _ => ⟨fun _ => hs z hz, fun _ => hz⟩

theorem lc_mem_clsCol (hX : DP fun c : Fin 1 → V => X (c 0)) {x z : V} (hx : X x) :
    z ∈ clsCol X x ↔ ∃ y, y ∈ x ∧ X y ∧ z = clsCol X y := by
  have hT := isTrans_tc (upair x x)
  have hxt : x ∈ tc (upair x x) := subset_tc _ _ (mem_upair.2 (.inl rfl))
  rw [← lc_col_cls hX hT hxt hx, mem_col]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rw [mem_sep hX]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, h3.trans (lc_col_cls hX hT h1 h2)⟩
  · rintro ⟨h2, h3⟩
    have h1 := hT x hxt y hy
    exact ⟨⟨h1, h2⟩, h3.trans (lc_col_cls hX hT h1 h2).symm⟩

/-- The collapse of a transitive set of elements of the class is the identity. -/
theorem lc_clsCol_eq_self (hX : DP fun c : Fin 1 → V => X (c 0)) {T x : V} (hT : IsTrans T)
    (hTX : ∀ z, z ∈ T → X z) (hx : x ∈ T) : clsCol X x = x := by
  rw [← lc_col_cls hX hT hx (hTX x hx)]
  exact col_eq_self hT (fun z hz => (mem_sep hX).2 ⟨hz, hTX z hz⟩) (hT x hx)

variable (hX : DP fun c : Fin 1 → V => X (c 0))
  (he : ∀ x y, X x → X y → (∀ z, X z → (z ∈ x ↔ z ∈ y)) → x = y)

include hX he

/-- The intersection of an extensional class with a transitive set is extensional. -/
theorem lc_isExt {T : V} (hT : IsTrans T) : IsExt (sep T X) := fun x y hx hy h => by
  obtain ⟨hxT, hxX⟩ := (mem_sep hX).1 hx
  obtain ⟨hyT, hyX⟩ := (mem_sep hX).1 hy
  exact he x y hxX hyX fun z hz => ⟨fun h1 => (h z ((mem_sep hX).2 ⟨hT x hxT z h1, hz⟩)).1 h1,
    fun h1 => (h z ((mem_sep hX).2 ⟨hT y hyT z h1, hz⟩)).2 h1⟩

/-- The collapse of an extensional class is injective and preserves the membership relation. -/
theorem lc_clsCol_iso {x y : V} (hx : X x) (hy : X y) :
    (clsCol X x = clsCol X y ↔ x = y) ∧ (clsCol X x ∈ clsCol X y ↔ x ∈ y) := by
  have hT := isTrans_tc (upair x y)
  have hxt : x ∈ tc (upair x y) := subset_tc _ _ (mem_upair.2 (.inl rfl))
  have hyt : y ∈ tc (upair x y) := subset_tc _ _ (mem_upair.2 (.inr rfl))
  have hE := lc_isExt hX he hT
  have hx' := (mem_sep hX).2 ⟨hxt, hx⟩
  have hy' := (mem_sep hX).2 ⟨hyt, hy⟩
  rw [← lc_col_cls hX hT hxt hx, ← lc_col_cls hX hT hyt hy]
  exact ⟨⟨hE.col_inj hx' hy', fun h => h ▸ rfl⟩, hE.col_mem_iff hx'⟩

end Collapse

/-! ### The values `j(f)(s)` -/

section Seeds

/-- The class `X_E = {j(f)(s) | f : [η̄]^{<ω} → N, f ∈ N, s ∈ [η]^{<ω}}`, where `η̄` is the least `α`
with `η ≤ j(α)`. -/
def seedHull [IsZF V] (N : V → Prop) (j : V → V) (η y : V) : Prop :=
  ∃ f s, N f ∧ IsFn f (fins (lenBase j η)) ∧ s ∈ fins η ∧ y = app (j f) s

variable [IsZFC V] {N M : V → Prop} {j : V → V} {η : V} (h : IsClassEmb j N M)
  (hN : IsInnerModel N) (hM : IsInnerModel M)

include h in
omit [IsZFC V] in
theorem IsClassEmb.lc_dt {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) : DT fun c => j (f c) :=
  h.def_j.subst (t := fun _ => _) fun _ => hf

include h hN in
theorem lc_dp_seedHull : DP fun c : Fin 1 → V => seedHull N j η (c 0) := by
  have hj := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => h.lc_dt hf
  have hN' := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => hN.dp hf
  unfold seedHull
  prove_def

include h hN hM

/-- The least ordinal `η̄` with `η ≤ j(η̄)`. -/
theorem lc_lenBase (hη : IsOrd η) : IsOrd (lenBase j η) ∧ η ⊆ j (lenBase j η) ∧
    ∀ α, α ∈ lenBase j η → ¬ η ⊆ j α := by
  obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun α => η ⊆ j α) hη (h.subset_map hN hM hη)
    (DP.subset (.const _) (h.lc_dt (.var 0)))
  exact ⟨h1, h2, h3⟩

theorem lc_fins_base (hη : IsOrd η) : N (fins (lenBase j η)) ∧
    j (fins (lenBase j η)) = fins (j (lenBase j η)) ∧ fins η ⊆ fins (j (lenBase j η)) := by
  obtain ⟨h1, h2, -⟩ := lc_lenBase h hN hM hη
  exact ⟨hN.fins (hN.ord _ h1), h.map_s1T hN hM (f := fun A (c : Fin 1 → A) => fins (c 0))
    (by prove_s1) ![lenBase j η] fun i => by fin_cases i; exact hN.ord _ h1, fins_mono h2⟩

omit h hN hM in
/-- The set of the `z ∈ d` such that a formula holds in an inner model `K` at the values `g_i(z)`, for
functions `g_i ∈ K`, is the set that the structure `(K, ∈)` defines. -/
theorem lc_sep_rC {K : V → Prop} (hK : IsInnerModel K) (φ : L.BoundedFormula Empty n) (d : classSub K)
    (g : Fin n → classSub K) : haveI := hK.zfc
    ((sep d fun z => φ.Realize Empty.elim fun i => app (g i) z : classSub K) : V) =
      sep (d : V) fun z => RC K φ fun i => app (g i : V) z := by
  have := hK.zfc
  have hR : DP fun c : Fin 1 → V => RC K φ fun i => app (g i : V) (c 0) :=
    DP.rC hK.definable φ fun i => by prove_def
  have hφ : UP fun (A : ZModel.{u}) (c : Fin n → A) => φ.Realize Empty.elim c := ⟨φ, fun _ _ => Iff.rfl⟩
  refine hK.emb.eq_of fun u => ?_
  rw [mem_sep hR]
  have hS : DP fun c : Fin 1 → classSub K => φ.Realize Empty.elim fun i => app (g i) (c 0) :=
    (hφ.dp ⟨classSub K⟩).subst (t := fun i (c : Fin 1 → classSub K) => app (g i) (c 0)) fun i => by
      prove_def
  have hiff : ∀ w : classSub K, RC K φ (fun i => app (g i : V) (w : V)) ↔
      φ.Realize Empty.elim fun i => app (g i) w := fun w => by
    rw [← rC_iff]
    exact iff_of_eq (congrArg _ (funext fun i => (hK.emb.map_app (g i) w).symm))
  constructor
  · rintro ⟨hu, h1⟩
    exact ⟨⟨u, hK.trans _ _ d.property hu⟩, (mem_sep hS).2
      ⟨coe_mem_coe.1 hu, (hiff ⟨u, hK.trans _ _ d.property hu⟩).1 h1⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_sep hS).1 hw
    exact ⟨coe_mem_coe.2 h1, (hiff w).2 h2⟩

/-- **Łoś's theorem** for the values of functions at one element `s` of `j(d)`: a formula holds in `M` at
the values `j(g_i)(s)` if and only if `s ∈ j(B)`, where `B ∈ N` is the set of the `z ∈ d` such that the
formula holds in `N` at the values `g_i(z)`. -/
theorem lc_los (φ : L.BoundedFormula Empty n) {d s : V} (hd : N d) (hs : s ∈ j d) {g : Fin n → V}
    (hg : ∀ i, N (g i)) : N (sep d fun z => RC N φ fun i => app (g i) z) ∧
      (RC M φ (fun i => app (j (g i)) s) ↔ s ∈ j (sep d fun z => RC N φ fun i => app (g i) z)) := by
  have := hN.zfc
  have := hM.zfc
  let T : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A := fun A c =>
    sep (c (Fin.last n)) fun z => φ.Realize Empty.elim fun i => app (c i.castSucc) z
  have hφ : UP fun (A : ZModel.{u}) (c : Fin n → A) => φ.Realize Empty.elim c := ⟨φ, fun _ _ => Iff.rfl⟩
  have hQ : UP fun (A : ZModel.{u}) (c : Fin (n + 2) → A) => φ.Realize Empty.elim fun i =>
      app (c i.castSucc.castSucc) (c (Fin.last (n + 1))) :=
    hφ.subst (t := fun i A c => app (c i.castSucc.castSucc) (c (Fin.last (n + 1)))) fun i => by
      prove_up
  have hT : UT T := UT.sep (.var _) hQ
  have key : ∀ {K : V → Prop} (hK : IsInnerModel K) (d : V) (hd : K d) (g : Fin n → V)
      (hg : ∀ i, K (g i)), (haveI := hK.zfc; ((T ⟨classSub K⟩ (Fin.snoc (fun i => ⟨g i, hg i⟩) ⟨d, hd⟩) :
        classSub K) : V) = sep d fun z => RC K φ fun i => app (g i) z) := by
    intro K hK d hd g hg
    have := hK.zfc
    refine Eq.trans ?_ (lc_sep_rC hK φ ⟨d, hd⟩ fun i => ⟨g i, hg i⟩)
    change (((sep _ fun z => _ : classSub K)) : V) = _
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h1 := key hN d hd g hg
  have h2 := key hM (j d) (h.mem _ hd) (fun i => j (g i)) fun i => h.mem _ (hg i)
  have h3 := congrArg Subtype.val (hT.map_eq (ldEmb h) (Fin.snoc (fun i => ⟨g i, hg i⟩) ⟨d, hd⟩))
  rw [ldEmb_coe, h1] at h3
  have h4 : (fun i => ldEmb h ((Fin.snoc (fun i => ⟨g i, hg i⟩) ⟨d, hd⟩ : Fin (n + 1) → classSub N) i)) =
      Fin.snoc (fun i => ⟨j (g i), h.mem _ (hg i)⟩) ⟨j d, h.mem _ hd⟩ := funext fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> rfl
  rw [h4, h2] at h3
  refine ⟨h1 ▸ Subtype.property _, ?_⟩
  rw [h3, mem_sep (DP.rC hM.definable φ fun i => by prove_def)]
  exact ⟨fun h5 => ⟨hs, h5⟩, fun h5 => h5.2⟩

/-! ### A common support -/

omit h hN hM [IsZFC V] in
theorem _root_.SetModel.S1T.lc_col {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f)
    (hg : S1T g) : S1T fun A c => col (f A c) (g A c) := by
  have hf' := hf.comp_init.comp_init
  unfold SetModel.col; prove_s1

omit h hN hM in
/-- The collapse of a finite set `s` takes its elements to elements of `V_ω`. -/
theorem lc_col_mem_Vs {X s : V} (hs : s ∈ fins X) (a : V) : col s a ∈ Vs (omega : V) := by
  refine mem_induction (P := fun a => col s a ∈ Vs (omega : V)) (by prove_def) (fun a ih => ?_) a
  rw [col_eq]
  exact mem_Vs_omega_of_fins (repl_mem_fins (fins_of_subset hs fun z hz => (mem_inter.1 hz).2)
    (fun x hx => ih x (mem_inter.1 hx).1) (by prove_def))

omit h hN hM in
/-- A subset of a finite set `s` of ordinals is determined by the positions of its elements in `s`,
and the set of these positions is an element of `V_ω`. -/
theorem lc_positions (hη : IsOrd η) {s t : V} (hs : s ∈ fins η) (ht : t ⊆ s) :
    ∃ p, p ∈ Vs (omega : V) ∧ t = sep s fun a => col s a ∈ p := by
  refine ⟨repl t (col s), mem_Vs_omega_of_fins (repl_mem_fins (fins_of_subset hs ht)
    (fun x _ => lc_col_mem_Vs hs x) (by prove_def)), SetModel.ext fun a => ?_⟩
  rw [mem_sep (by prove_def)]
  constructor
  · intro ha
    exact ⟨ht a ha, (mem_repl (by prove_def)).2 ⟨a, ha, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨b, hb, h3⟩ := (mem_repl (by prove_def)).1 h2
    have he : IsExt s := isExt_of_isOrd fun x hx => hη.mem (fins_subset hs x hx)
    exact he.col_inj h1 (ht b hb) h3 ▸ hb

omit h hN hM in
/-- If `t ⊆ s` are finite subsets of `η` then for every `f ∈ N` there is a function `g ∈ N` with
`j(g)(s) = j(f)(t)`: `g(z) = f({a ∈ z | the position of a in z is in p})`, where `p` is the set of the
positions in `s` of the elements of `t`. The function `g` does not depend on the embedding `j`. -/
theorem lc_support_uniform (hN : IsInnerModel N) {l : V} (hl : IsOrd l) (hη : IsOrd η) {s t f : V}
    (hs : s ∈ fins η) (ht : t ⊆ s) (hf : N f) : ∃ g, N g ∧ IsFn g (fins l) ∧
      ∀ {M : V → Prop} {j : V → V}, IsClassEmb j N M → IsInnerModel M → η ⊆ j l →
        app (j g) s = app (j f) t := by
  obtain ⟨p, hp, hpt⟩ := lc_positions hη hs ht
  have hpN : N p := (ld_emb_Vs_omega hN hN (j := id) ⟨.var 0, fun _ => id, fun _ _ _ => Iff.rfl⟩ hp).1
  have hd : N (fins l) := hN.fins (hN.ord _ hl)
  let F : ∀ A : ZModel.{u}, A → A → A → A → A := fun A d f p _ =>
    lam d fun z => app f (sep z fun a => col z a ∈ p)
  have hF : S1T fun A (c : Fin 4 → A) => F A (c 0) (c 1) (c 2) (c 3) := by
    refine .lam (.var _) (.app (.var _) (.sep (.var _) (.mem (.lc_col ?_ ?_) ?_))) <;> prove_s1
  refine ⟨lam (fins l) fun z => app f (sep z fun a => col z a ∈ p),
    hN.s1T_mem₄ hF hd hf hpN hpN, isFn_lam _ (by prove_def), fun {M j} h hM hj => ?_⟩
  have hpj := (ld_emb_Vs_omega hN hM h hp).2
  have hdj : j (fins l) = fins (j l) := h.map_s1T hN hM (f := fun A (c : Fin 1 → A) => fins (c 0))
    (by prove_s1) ![l] fun i => by fin_cases i; exact hN.ord _ hl
  rw [show lam (fins l) (fun z => app f (sep z fun a => col z a ∈ p)) = F ⟨V⟩ (fins l) f p p from rfl,
    h.map_s1T₄ hN hM hF hd hf hpN hpN, hpj]
  rw [show F ⟨V⟩ (j (fins l)) (j f) p p = lam (j (fins l))
    (fun z => app (j f) (sep z fun a => col z a ∈ p)) from rfl,
    app_lam (hdj ▸ fins_mono hj s hs) (by prove_def), ← hpt]

omit h hN hM in
/-- Finitely many values `j(f_i)(t_i)`, with `t_i ⊆ η` finite, are the values `j(g_i)(s)` at one finite
set `s ⊆ η`, for functions `g_i ∈ N` that do not depend on `j`. -/
theorem lc_common_uniform (hN : IsInnerModel N) {l : V} (hl : IsOrd l) (hη : IsOrd η)
    {f t : Fin n → V} (hf : ∀ i, N (f i)) (ht : ∀ i, t i ∈ fins η) :
    ∃ s, s ∈ fins η ∧ ∃ g : Fin n → V, ∀ i, N (g i) ∧ IsFn (g i) (fins l) ∧
      ∀ {M : V → Prop} {j : V → V}, IsClassEmb j N M → IsInnerModel M → η ⊆ j l →
        app (j (g i)) s = app (j (f i)) (t i) := by
  have h5 : ∀ {m : ℕ} (t : Fin m → V), (∀ i, t i ∈ fins η) → ∃ s, s ∈ fins η ∧ ∀ i, t i ⊆ s := by
    intro m
    induction m with
    | zero => exact fun t _ => ⟨∅, empty_mem_fins _, fun i => i.elim0⟩
    | succ m ih =>
      intro t ht
      obtain ⟨s, hs, h6⟩ := ih (Fin.init t) fun i => ht _
      refine ⟨s ∪ t (Fin.last m), union_mem_fins hs (ht _), fun i => ?_⟩
      refine Fin.lastCases (fun z hz => mem_union.2 (.inr hz)) (fun i z hz => ?_) i
      exact mem_union.2 (.inl (h6 i z hz))
  obtain ⟨s, hs, h6⟩ := h5 t ht
  choose g h7 h8 h9 using fun i => lc_support_uniform hN hl hη hs (h6 i) (hf i)
  exact ⟨s, hs, g, fun i => ⟨h7 i, h8 i, fun h hM hj => h9 i h hM hj⟩⟩

theorem lc_seedHull_iff (hη : IsOrd η) {y : V} : seedHull N j η y ↔
    ∃ f s, N f ∧ s ∈ fins η ∧ y = app (j f) s := by
  constructor
  · rintro ⟨f, s, h1, -, h2, h3⟩
    exact ⟨f, s, h1, h2, h3⟩
  · rintro ⟨f, s, h1, h2, h3⟩
    obtain ⟨h7, h8, -⟩ := lc_lenBase h hN hM hη
    obtain ⟨g, h4, h5, h6⟩ := lc_support_uniform hN h7 hη h2 (Subset.refl s) h1
    exact ⟨g, s, h4, h5, h2, h3.trans (h6 h hM h8).symm⟩

/-- Finitely many elements of `X_E` are the values `j(g_i)(s)` at one finite set `s`. -/
theorem lc_common (hη : IsOrd η) {y : Fin n → V} (hy : ∀ i, seedHull N j η (y i)) :
    ∃ s, s ∈ fins η ∧ ∃ g : Fin n → V, ∀ i, N (g i) ∧ IsFn (g i) (fins (lenBase j η)) ∧
      y i = app (j (g i)) s := by
  obtain ⟨h7, h8, -⟩ := lc_lenBase h hN hM hη
  choose f t h1 h2 h3 h4 using hy
  obtain ⟨s, hs, g, hg⟩ := lc_common_uniform hN h7 hη h1 h3
  exact ⟨s, hs, g, fun i => ⟨(hg i).1, (hg i).2.1, (h4 i).trans ((hg i).2.2 h hM h8).symm⟩⟩

/-! ### The class `X_E` is an elementary submodel of `M` -/

omit h hN hM [IsZFC V] in
theorem lc_rC_ex (K : V → Prop) (φ : L.BoundedFormula Empty (n + 1)) (c : Fin n → V) :
    RC K φ.ex c ↔ ∃ x, K x ∧ RC K φ (Fin.snoc c x) := by
  change ((∀ x, K x → (RC K φ (Fin.snoc c x) → False)) → False) ↔ _
  constructor
  · intro h
    by_contra h1
    exact h fun x hx h2 => h1 ⟨x, hx, h2⟩
  · rintro ⟨x, hx, h1⟩ h2
    exact h2 x hx h1

theorem lc_seedHull_sub (hη : IsOrd η) {y : V} (hy : seedHull N j η y) : M y := by
  obtain ⟨f, s, hf, -, hs, rfl⟩ := hy
  obtain ⟨hd, hdj, hsub⟩ := lc_fins_base h hN hM hη
  refine hM.s1T_mem (f := fun A (c : Fin 2 → A) => app (c 0) (c 1)) (by prove_s1) ![j f, s] fun i => ?_
  fin_cases i
  · exact h.mem _ hf
  · exact hM.trans _ s (h.mem _ hd) (hdj ▸ hsub s hs)

/-- The Tarski–Vaught property of `X_E` in `M`, by Łoś's theorem and the axiom of choice in `N`. -/
theorem lc_tarskiVaught (hη : IsOrd η) (φ : L.BoundedFormula Empty (n + 1)) {c : Fin n → V}
    (hc : ∀ i, seedHull N j η (c i)) (hx : ∃ x, M x ∧ RC M φ (Fin.snoc c x)) :
    ∃ x, seedHull N j η x ∧ RC M φ (Fin.snoc c x) := by
  have := hN.zfc
  obtain ⟨hd, hdj, hsub⟩ := lc_fins_base h hN hM hη
  obtain ⟨s, hs, g, hg⟩ := lc_common h hN hM hη hc
  obtain rfl : c = fun i => app (j (g i)) s := funext fun i => (hg i).2.2
  have hsd : s ∈ j (fins (lenBase j η)) := hdj ▸ hsub s hs
  obtain ⟨hB, h1⟩ := lc_los h hN hM φ.ex hd hsd fun i => (hg i).1
  have h2 := h1.1 ((lc_rC_ex M φ _).2 hx)
  have hR : ∀ {K : V → Prop} (hK : IsInnerModel K) (ψ : L.BoundedFormula Empty n),
      DP fun c : Fin 1 → V => RC K ψ fun i => app (g i) (c 0) := fun hK ψ =>
    DP.rC hK.definable ψ fun i => by prove_def
  set B := sep (fins (lenBase j η)) fun z => RC N φ.ex fun i => app (g i) z with hBd
  have hS : DP fun c : Fin 2 → classSub N => φ.Realize Empty.elim
      (Fin.snoc (fun i => app (⟨g i, (hg i).1⟩ : classSub N) (c 0)) (c 1) : Fin (n + 1) → _) := by
    have hφ : UP fun (A : ZModel.{u}) (c : Fin (n + 1) → A) => φ.Realize Empty.elim c :=
      ⟨φ, fun _ _ => Iff.rfl⟩
    refine (hφ.dp ⟨classSub N⟩).subst (t := fun i (c : Fin 2 → classSub N) =>
      (Fin.snoc (fun i => app (⟨g i, (hg i).1⟩ : classSub N) (c 0)) (c 1) : Fin (n + 1) → _) i) ?_
    refine fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; prove_def
    · simp only [Fin.snoc_castSucc]; prove_def
  have hsn : ∀ x y : classSub N, RC N φ (Fin.snoc (fun i => app (g i) (x : V)) (y : V)) ↔
      φ.Realize Empty.elim (Fin.snoc (fun i => app (⟨g i, (hg i).1⟩ : classSub N) x) y :
        Fin (n + 1) → _) := fun x y => by
    rw [← rC_iff]
    refine iff_of_eq (congrArg _ (funext fun i => Fin.lastCases ?_ (fun i => ?_) i))
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]; exact (hN.emb.map_app ⟨g i, (hg i).1⟩ x).symm
  obtain ⟨G, hG1, hG2⟩ := exists_fn (⟨B, hB⟩ : classSub N) (R := fun x y => φ.Realize Empty.elim
    (Fin.snoc (fun i => app (⟨g i, (hg i).1⟩ : classSub N) x) y : Fin (n + 1) → _)) (fun x hx => by
      have h3 : (x : V) ∈ B := coe_mem_coe.2 hx
      replace h3 := ((mem_sep (hR hN _)).1 h3).2
      obtain ⟨y, hy, h4⟩ := (lc_rC_ex N φ _).1 h3
      exact ⟨⟨y, hy⟩, (hsn x ⟨y, hy⟩).1 h4⟩) hS
  have hg' : ∀ i, N ((Fin.snoc g (G : V) : Fin (n + 1) → V) i) := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact G.property
    · simpa only [Fin.snoc_castSucc] using (hg i).1
  have hsnoc : ∀ (F : V → V) (z : V), (fun i => app (F ((Fin.snoc g (G : V) : Fin (n + 1) → V) i)) z) =
      Fin.snoc (fun i => app (F (g i)) z) (app (F (G : V)) z) := fun F z => funext fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  obtain ⟨hB', h3⟩ := lc_los h hN hM φ hd hsd hg'
  refine ⟨app (j G) s, (lc_seedHull_iff h hN hM hη).2 ⟨G, s, G.property, hs, rfl⟩, ?_⟩
  rw [← hsnoc j s, h3]
  refine (h.subset_iff hN hM hB hB').2 (fun z hz => ?_) s h2
  have hzN := hN.trans _ _ hB hz
  refine (mem_sep (DP.rC hN.definable φ fun i => by prove_def)).2 ⟨((mem_sep (hR hN _)).1 hz).1, ?_⟩
  refine (congrArg (RC N φ) (hsnoc id z)).mpr ?_
  have h4 := (hsn ⟨z, hzN⟩ _).2 (hG2 ⟨z, hzN⟩ (coe_mem_coe.1 hz))
  exact (hN.emb.map_app G ⟨z, hzN⟩ : _) ▸ h4

/-- The class `X_E` is extensional. -/
theorem lc_seedHull_ext (hη : IsOrd η) (x y : V) (hx : seedHull N j η x) (hy : seedHull N j η y)
    (hxy : ∀ z, seedHull N j η z → (z ∈ x ↔ z ∈ y)) : x = y := by
  have hxM := lc_seedHull_sub h hN hM hη hx
  have hyM := lc_seedHull_sub h hN hM hη hy
  obtain ⟨φ, hφ⟩ : UP fun (A : ZModel.{u}) (c : Fin 3 → A) => ¬ (c 2 ∈ c 0 ↔ c 2 ∈ c 1) := by
    prove_up
  have := hM.zfc
  have h1 : ∀ z, M z → (RC M φ (Fin.snoc ![x, y] z) ↔ ¬ (z ∈ x ↔ z ∈ y)) := fun z hz => by
    have h2 := (rC_iff (N := M) φ ![⟨x, hxM⟩, ⟨y, hyM⟩, ⟨z, hz⟩]).trans (hφ ⟨classSub M⟩ _).symm
    have h3 : (fun i => ((![⟨x, hxM⟩, ⟨y, hyM⟩, ⟨z, hz⟩] : Fin 3 → classSub M) i : V)) =
        Fin.snoc ![x, y] z := funext fun i => by fin_cases i <;> rfl
    rw [← h3, h2]
    exact not_congr (iff_congr coe_mem_coe.symm coe_mem_coe.symm)
  by_contra hne
  have h2 : ∃ z, M z ∧ RC M φ (Fin.snoc ![x, y] z) := by
    by_contra h3
    refine hne (SetModel.ext fun z => ?_)
    by_contra h4
    have hz : M z := by
      by_cases h5 : z ∈ x
      · exact hM.trans _ _ hxM h5
      · exact hM.trans _ _ hyM (by_contra fun h6 => h4 (iff_of_false h5 h6))
    exact h3 ⟨z, hz, (h1 z hz).2 h4⟩
  obtain ⟨z, hz, h3⟩ := lc_tarskiVaught h hN hM hη φ
    (fun i => by fin_cases i; exacts [hx, hy]) h2
  exact (h1 z (lc_seedHull_sub h hN hM hη hz)).1 h3 (hxy z hz)

/-- The transitive collapse of `X_E` satisfies the same formulas as `M` at the elements of `X_E`: this
expresses that `X_E` is an elementary submodel of `M`. -/
theorem lc_rC_clsCol (hη : IsOrd η) (φ : L.BoundedFormula Empty n) : ∀ {c : Fin n → V},
    (∀ i, seedHull N j η (c i)) → (RC (fun y => ∃ x, seedHull N j η x ∧ y = clsCol (seedHull N j η) x)
      φ (fun i => clsCol (seedHull N j η) (c i)) ↔ RC M φ c) := by
  have hX := lc_dp_seedHull h hN (η := η)
  have he := lc_seedHull_ext h hN hM hη
  set X := seedHull N j η
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → V), ∃ i : Fin n,
      ∀ c : Fin n → V, tv t c = c i := fun t c => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨i, fun _ => rfl⟩
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c hc
    obtain ⟨i, hi⟩ := ht s c
    obtain ⟨k, hk⟩ := ht t c
    change tv s _ = tv t _ ↔ tv s c = tv t c
    rw [hi, hi, hk, hk]
    exact (lc_clsCol_iso hX he (hc i) (hc k)).1
  | rel r ts =>
    cases r
    intro c hc
    obtain ⟨i, hi⟩ := ht (ts 0) c
    obtain ⟨k, hk⟩ := ht (ts 1) c
    change tv (ts 0) _ ∈ tv (ts 1) _ ↔ tv (ts 0) c ∈ tv (ts 1) c
    rw [hi, hi, hk, hk]
    exact (lc_clsCol_iso hX he (hc i) (hc k)).2
  | imp φ ψ ih₁ ih₂ => exact fun {c} hc => imp_congr (ih₁ hc) (ih₂ hc)
  | @all n φ ih =>
    intro c hc
    have hs : ∀ x, (Fin.snoc (fun i => clsCol X (c i)) (clsCol X x) : Fin (n + 1) → V) =
        fun i => clsCol X ((Fin.snoc c x : Fin (n + 1) → V) i) := fun x => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hc' : ∀ x, X x → ∀ i, X ((Fin.snoc c x : Fin (n + 1) → V) i) := fun x hx i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact hc i
    change (∀ y, (∃ x, X x ∧ y = clsCol X x) → RC _ φ (Fin.snoc _ y)) ↔
      ∀ x, M x → RC M φ (Fin.snoc c x)
    constructor
    · intro h1
      by_contra h2
      push Not at h2
      obtain ⟨x, hx, h3⟩ := lc_tarskiVaught h hN hM hη φ.not hc h2
      exact h3 ((ih (hc' x hx)).1 (hs x ▸ h1 _ ⟨x, hx, rfl⟩))
    · rintro h1 _ ⟨x, hx, rfl⟩
      rw [hs x]
      exact (ih (hc' x hx)).2 (h1 x (lc_seedHull_sub h hN hM hη hx))

/-- The image of a constant function in `N` is the constant function. -/
theorem lc_app_const {d s x : V} (hd : N d) (hs : s ∈ j d) (hx : N x) :
    N (lam d fun _ => x) ∧ app (j (lam d fun _ => x)) s = j x := by
  have hF : S1T fun A (c : Fin 2 → A) => lam (c 0) fun _ => c 1 := by prove_s1
  have hc : ∀ i, N (![d, x] i) := fun i => by fin_cases i <;> assumption
  have h3 : j (lam d fun _ => x) = lam (j d) fun _ => j x := h.map_s1T hN hM hF ![d, x] hc
  exact ⟨hN.s1T_mem hF ![d, x] hc, by rw [h3, app_lam hs (by prove_def)]⟩

/-- The class `X_E` contains the range of `j` on `N`. -/
theorem lc_seedHull_map (hη : IsOrd η) {x : V} (hx : N x) : seedHull N j η (j x) := by
  obtain ⟨hd, hdj, hsub⟩ := lc_fins_base h hN hM hη
  obtain ⟨h1, h2⟩ := lc_app_const h hN hM hd (hdj ▸ hsub _ (empty_mem_fins _)) hx
  exact ⟨_, ∅, h1, isFn_lam _ (by prove_def), empty_mem_fins _, h2.symm⟩

omit [IsZFC V] h hN hM in
theorem lc_sUnion_singleton [IsZF V] (x : V) : sUnion (upair x x) = x :=
  SetModel.ext fun z => by simp [mem_sUnion]

/-- The image of the function `z ↦ F(z)` on `[l]^{<ω}`, where the graph of `F` is `Σ₁`, takes the
value `F(s)` at every finite set `s ⊆ η`, if `η ≤ j(l)`. -/
theorem lc_app_lam {F : ∀ A : ZModel.{u}, A → A} (hF : S1T fun A (c : Fin 1 → A) => F A (c 0)) {l s : V}
    (hl : IsOrd l) (hj : η ⊆ j l) (hs : s ∈ fins η) :
    N (lam (fins l) (F ⟨V⟩)) ∧ app (j (lam (fins l) (F ⟨V⟩))) s = F ⟨V⟩ s := by
  have hd : N (fins l) := hN.fins (hN.ord _ hl)
  have hdj : j (fins l) = fins (j l) := h.map_s1T hN hM (f := fun A (c : Fin 1 → A) => fins (c 0))
    (by prove_s1) ![l] fun i => by fin_cases i; exact hN.ord _ hl
  have hG : S1T fun A (c : Fin 1 → A) => lam (c 0) (F A) :=
    .lam (.var _) (hF.rename (m := 2) fun _ => 1)
  have hc : ∀ i, N (![fins l] i) := fun i => by fin_cases i; assumption
  refine ⟨hN.s1T_mem hG ![fins l] hc, ?_⟩
  have h3 : j (lam (fins l) (F ⟨V⟩)) = lam (j (fins l)) (F ⟨V⟩) := h.map_s1T hN hM hG ![fins l] hc
  have hd : DT fun c : Fin 1 → V => F ⟨V⟩ (c 0) := hF.ut.dt ⟨V⟩
  rw [h3, app_lam (hdj ▸ fins_mono hj s hs) hd]

/-- `η ⊆ X_E`. -/
theorem lc_subset_seedHull (hη : IsOrd η) {ξ : V} (hξ : ξ ∈ η) : seedHull N j η ξ := by
  obtain ⟨h1, h2, -⟩ := lc_lenBase h hN hM hη
  obtain ⟨h3, h4⟩ := lc_app_lam h hN hM (F := fun _ => sUnion) (by prove_s1) h1 h2
    (singleton_mem_fins hξ)
  exact ⟨_, _, h3, isFn_lam _ (by prove_def), singleton_mem_fins hξ, by
    rw [h4, lc_sUnion_singleton]⟩

/-- `[η]^{<ω} ⊆ X_E`. -/
theorem lc_fins_subset_seedHull (hη : IsOrd η) {s : V} (hs : s ∈ fins η) : seedHull N j η s := by
  obtain ⟨h1, h2, -⟩ := lc_lenBase h hN hM hη
  obtain ⟨h3, h4⟩ := lc_app_lam h hN hM (F := fun _ x => x) (by prove_s1) h1 h2 hs
  exact ⟨_, _, h3, isFn_lam _ (by prove_def), hs, h4.symm⟩

omit [IsZFC V] h hN hM in
theorem lc_lst_congr [IsZF V] {P Q : V → Prop} (hPQ : ∀ α, IsOrd α → (P α ↔ Q α)) : lst P = lst Q := by
  have h1 : ∀ β, (IsOrd β ∧ P β ∧ ∀ γ, γ ∈ β → ¬ P γ) ↔ (IsOrd β ∧ Q β ∧ ∀ γ, γ ∈ β → ¬ Q γ) := fun β =>
    and_congr_right fun hβ => and_congr (hPQ β hβ)
      (forall₂_congr fun γ hγ => not_congr (hPQ γ (hβ.mem hγ)))
  rw [lst_eq_iff, ← h1]
  simp only [← h1]
  exact lst_eq_iff.1 rfl

omit h hN hM [IsZFC V] in
theorem lc_dt_derExt_body [IsZF V] (h : IsClassEmb j N M) (hN : IsInnerModel N) (X : V) :
    DT fun c : Fin 1 → V => sep X fun Z => N Z ∧ c 0 ∈ j Z :=
  DT.sep (.const _) ((hN.dp (.var _)).and (DP.mem (.var _) (h.def_j.subst (t := fun _ => _)
    fun _ => .var _)))

omit h hN hM [IsZFC V] in
theorem lc_app_derExt [IsZF V] (h : IsClassEmb j N M) (hN : IsInnerModel N) {s : V} (hs : s ∈ fins η)
    {Z : V} : Z ∈ app (derExt N j η) s ↔ Z ⊆ fins (lenBase j η) ∧ N Z ∧ s ∈ j Z := by
  rw [derExt, app_lam hs (lc_dt_derExt_body h hN _), mem_sep ((hN.dp (.var _)).and
    (DP.mem (.const _) (h.def_j.subst (t := fun _ => _) fun _ => .var _))), mem_power]

/-- **The ultrapower exists**: for every elementary embedding `j : N → M` between inner models and every
ordinal `η`, the `N`-extender of length `η` defined by `j` has an ultrapower embedding
`j_E : N → M_E`, where `M_E` is the transitive collapse of `X_E` and `j_E(x)` is the image of `j(x)`. -/
theorem lc_exists_ult (hη : IsOrd η) :
    IsUltExt N (derExt N j η) η (fun x => clsCol (seedHull N j η) (j x))
      fun y => ∃ x, seedHull N j η x ∧ y = clsCol (seedHull N j η) x := by
  have hX := lc_dp_seedHull h hN (η := η)
  have he := lc_seedHull_ext h hN hM hη
  have hmap := fun {x : V} (hx : N x) => lc_seedHull_map h hN hM hη hx
  have hsub := fun {ξ : V} (hξ : ξ ∈ η) => lc_subset_seedHull h hN hM hη hξ
  have hfin := fun {s : V} (hs : s ∈ fins η) => lc_fins_subset_seedHull h hN hM hη hs
  have helem := fun {n : ℕ} (φ : L.BoundedFormula Empty n) {c : Fin n → V} =>
    lc_rC_clsCol h hN hM hη φ (c := c)
  have hXM := fun {y : V} (hy : seedHull N j η y) => lc_seedHull_sub h hN hM hη hy
  have hrep : ∀ {y : V}, seedHull N j η y →
    ∃ f s, N f ∧ IsFn f (fins (lenBase j η)) ∧ s ∈ fins η ∧ y = app (j f) s := fun h => h
  set X := seedHull N j η
  have hξ : ∀ ξ, ξ ∈ η → clsCol X ξ = ξ := fun ξ hξ =>
    lc_clsCol_eq_self hX hη.1 (fun z hz => hsub hz) hξ
  have hs : ∀ s, s ∈ fins η → clsCol X s = s := fun s hs => SetModel.ext fun z => by
    rw [lc_mem_clsCol hX (hfin hs)]
    constructor
    · rintro ⟨y, h1, -, rfl⟩
      rwa [hξ y (fins_subset hs y h1)]
    · intro hz
      exact ⟨z, hz, hsub (fins_subset hs z hz), (hξ z (fins_subset hs z hz)).symm⟩
  have hmem : ∀ {z x}, X z → clsCol X z = z → N x → (z ∈ clsCol X (j x) ↔ z ∈ j x) := fun hz h1 hx => by
    conv_lhs => rw [← h1]
    exact (lc_clsCol_iso hX he hz (hmap hx)).2
  have hle : ∀ α, IsOrd α → (η ⊆ clsCol X (j α) ↔ η ⊆ j α) := fun α hα =>
    forall₂_congr fun ξ h1 => hmem (hsub h1) (hξ ξ h1) (hN.ord _ hα)
  have hl : lenBase (fun x => clsCol X (j x)) η = lenBase j η := lc_lst_congr hle
  have hemb : IsClassEmb (fun x => clsCol X (j x)) N fun y => ∃ x, X x ∧ y = clsCol X x :=
    ⟨DT.lc_clsCol hX (h.lc_dt (.var 0)), fun x hx => ⟨j x, hmap hx, rfl⟩, fun φ c hc =>
      (helem φ (c := fun i => j (c i)) fun i => hmap (hc i)).trans (h.elem φ c hc)⟩
  have hdef : DP fun c : Fin 1 → V => ∃ x, X x ∧ c 0 = clsCol X x :=
    .ex (.and (DP.comp₁ hX (.var _)) (.eq (.var _) (DT.lc_clsCol hX (.var _))))
  have htr : ∀ x y, (∃ x', X x' ∧ x = clsCol X x') → y ∈ x → ∃ x', X x' ∧ y = clsCol X x' := by
    rintro _ y ⟨x, hx, rfl⟩ hy
    obtain ⟨z, -, h1, rfl⟩ := (lc_mem_clsCol hX hx).1 hy
    exact ⟨z, h1, rfl⟩
  refine ⟨hemb, hdef, htr, hη, ⟨η, hη, (hle η hη).2 (h.subset_map hN hM hη)⟩, ?_, ?_⟩
  · refine IsFn.ext (x := fins η) (isFn_lam _ (lc_dt_derExt_body h hN _))
      (isFn_lam _ (lc_dt_derExt_body hemb hN _)) fun s h1 => SetModel.ext fun Z => ?_
    rw [lc_app_derExt h hN h1, lc_app_derExt hemb hN h1, hl]
    exact and_congr_right fun _ => and_congr_right fun h2 => (hmem (hfin h1) (hs s h1) h2).symm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨f, s, h1, h2, h3, rfl⟩ := hrep hx
    refine ⟨f, s, h1, hl ▸ h2, h3, ?_⟩
    have hE := hemb.isInnerModel hN hdef htr
    have := hE.zfc
    have := hM.zfc
    obtain ⟨φ, hφ⟩ : UP fun (A : ZModel.{u}) (c : Fin 3 → A) => c 0 = app (c 1) (c 2) := by prove_up
    have h4 : ∀ i, X (![app (j f) s, j f, s] i) := fun i => by
      fin_cases i; exacts [hx, hmap h1, hfin h3]
    have h5 := helem φ h4
    have h6 := (rC_iff φ fun i => (⟨_, hXM (h4 i)⟩ : classSub M)).trans (hφ ⟨classSub M⟩ _).symm
    have h7 := (rC_iff φ fun i => (⟨_, ⟨_, h4 i, rfl⟩⟩ :
      classSub fun y => ∃ x, X x ∧ y = clsCol X x)).trans (hφ ⟨classSub _⟩ _).symm
    have h8 := h7.1 (h5.2 (h6.2 (Subtype.ext (hM.emb.map_app ⟨_, hXM (h4 1)⟩ ⟨_, hXM (h4 2)⟩).symm)))
    have h9 := (congrArg Subtype.val h8).trans (hE.emb.map_app ⟨_, _, h4 1, rfl⟩ ⟨_, _, h4 2, rfl⟩)
    refine h9.trans ?_
    change app (clsCol X (j f)) (clsCol X s) = _
    rw [hs s h3]

end Seeds

/-! ### The factor map -/

section Factor

variable [IsZFC V] {N M : V → Prop} {j : V → V} {η : V}

theorem lc_exists_dt {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (hu : ∀ y u v, R y u → R y v → u = v) :
    ∃ k : V → V, (DT fun c : Fin 1 → V => k (c 0)) ∧ ∀ y u, R y u → k y = u := by
  classical
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  have h1 : ∀ y (h : ∃ u, R y u), R y h.choose := fun y h => h.choose_spec
  refine ⟨fun y => if h : ∃ u, R y u then h.choose else ∅, DT.of_graph (DP.congr
    (P := fun c : Fin 2 → V => R (c 0) (c 1) ∨ (¬ ∃ u, R (c 0) u) ∧ c 1 = ∅) (by prove_def)
    fun c => ?_), fun y u hy => ?_⟩
  · change c 1 = (if h : ∃ u, R (c 0) u then h.choose else ∅) ↔ _
    by_cases h : ∃ u, R (c 0) u
    · rw [dite_eq_left h]
      exact ⟨fun h2 => .inl (h2 ▸ h1 _ h), fun h2 =>
        h2.elim (fun h3 => hu _ _ _ h3 (h1 _ h)) fun h3 => (h3.1 h).elim⟩
    · rw [dite_eq_right h]
      exact ⟨fun h2 => .inr ⟨h, h2⟩, fun h2 => h2.elim (fun h3 => (h ⟨_, h3⟩).elim) fun h3 => h3.2⟩
  · have h : ∃ u, R y u := ⟨u, hy⟩
    change (if h : ∃ u, R y u then h.choose else ∅) = u
    rw [dite_eq_left h]
    exact hu _ _ _ (h1 _ h) hy

/-- The target model of an ultrapower embedding is an inner model. -/
theorem IsUltExt.isInnerModel {E : V} (hU : IsUltExt N E η j M) (hN : IsInnerModel N) :
    IsInnerModel M := hU.emb.isInnerModel hN hU.def_M hU.trans

variable {jE : V → V} {ME : V → Prop} (h : IsClassEmb j N M)
  (hN : IsInnerModel N) (hM : IsInnerModel M) (hU : IsUltExt N (derExt N j η) η jE ME)

include h hN hM hU

/-- The least `α` with `η ≤ j(α)` is determined by the extender: `[η̄]^{<ω}` is the largest element of
`E_∅`. -/
theorem lc_lenBase_eq : lenBase jE η = lenBase j η := by
  have hE := hU.isInnerModel hN
  have hη := hU.isOrd
  have h1 : ∀ {j' : V → V} {M' : V → Prop}, IsClassEmb j' N M' → IsInnerModel M' →
      sUnion (sUnion (app (derExt N j' η) ∅)) = lenBase j' η := fun {j' M'} h' hM' => by
    obtain ⟨hd, hdj, hsub⟩ := lc_fins_base h' hN hM' hη
    refine SetModel.ext fun z => ?_
    simp only [mem_sUnion]
    constructor
    · rintro ⟨s, ⟨Z, hZ, hs⟩, hz⟩
      exact fins_subset (((lc_app_derExt h' hN (empty_mem_fins _)).1 hZ).1 s hs) z hz
    · intro hz
      exact ⟨upair z z, ⟨_, (lc_app_derExt h' hN (empty_mem_fins _)).2 ⟨Subset.refl _, hd,
        hdj ▸ empty_mem_fins _⟩, singleton_mem_fins hz⟩, by simp⟩
  rw [← h1 h hM, hU.eq, h1 hU.emb hE]

/-- For `s ∈ [η]^{<ω}` and `Z ∈ N` with `Z ⊆ [η̄]^{<ω}`: `s ∈ j(Z)` if and only if `Z ∈ E_s`, if and only
if `s ∈ j_E(Z)`. -/
theorem lc_mem_map_iff {s Z : V} (hs : s ∈ fins η) (hZ : N Z) (hZs : Z ⊆ fins (lenBase j η)) :
    s ∈ jE Z ↔ s ∈ j Z := by
  have h1 := lc_app_derExt h hN hs (Z := Z)
  have h2 := lc_app_derExt hU.emb hN hs (Z := Z)
  rw [← hU.eq, lc_lenBase_eq h hN hM hU, h1] at h2
  exact ⟨fun h3 => (h2.2 ⟨hZs, hZ, h3⟩).2.2, fun h3 => (h2.1 ⟨hZs, hZ, h3⟩).2.2⟩

/-- **The factor map**: if `E` is the `N`-extender of length `η` defined by an elementary embedding
`j : N → M` between inner models and `j_E : N → M_E` is the ultrapower embedding of `E`, then
`j_E(f)(s) ↦ j(f)(s)` defines an elementary embedding `k : M_E → M`. It satisfies `j = k ∘ j_E`, and it
is the identity on `η`. -/
theorem lc_factor_map : ∃ k : V → V, IsClassEmb k ME M ∧ (∀ x, N x → j x = k (jE x)) ∧
    (∀ ξ, ξ ∈ η → k ξ = ξ) ∧ ∀ f s, N f → s ∈ fins η → k (app (jE f) s) = app (j f) s := by
  have hE := hU.isInnerModel hN
  have hη := hU.isOrd
  have hlE := lc_lenBase_eq h hN hM hU
  obtain ⟨hl, hl1, -⟩ := lc_lenBase h hN hM hη
  have hl2 : η ⊆ jE (lenBase j η) := hlE ▸ (lc_lenBase hU.emb hN hE hη).2.1
  obtain ⟨hd, hdj, hsub⟩ := lc_fins_base h hN hM hη
  have hdE : ∀ {s}, s ∈ fins η → s ∈ jE (fins (lenBase j η)) := fun hs =>
    (lc_mem_map_iff h hN hM hU hs hd (Subset.refl _)).2 (hdj ▸ hsub _ hs)
  -- the formulas at the values of functions at one finite set
  have hlos : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) {f t : Fin n → V} (_ : ∀ i, N (f i))
      (_ : ∀ i, t i ∈ fins η), (RC ME φ (fun i => app (jE (f i)) (t i)) ↔
        RC M φ fun i => app (j (f i)) (t i)) := fun {n} φ {f t} hf ht => by
    obtain ⟨s, hs, g, hg⟩ := lc_common_uniform hN hl hη hf ht
    rw [← funext fun i => (hg i).2.2 h hM hl1, ← funext fun i => (hg i).2.2 hU.emb hE hl2]
    obtain ⟨h1, h2⟩ := lc_los hU.emb hN hE φ hd (hdE hs) fun i => (hg i).1
    obtain ⟨-, h3⟩ := lc_los h hN hM φ hd (hdj ▸ hsub _ hs) fun i => (hg i).1
    rw [h2, h3]
    exact lc_mem_map_iff h hN hM hU hs h1 fun z hz => ((mem_sep (DP.rC hN.definable φ fun i => by
      prove_def)).1 hz).1
  have hj := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => h.lc_dt hf
  have hj' := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => hU.emb.lc_dt hf
  have hN' := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => hN.dp hf
  obtain ⟨k, hk1, hk2⟩ := lc_exists_dt (R := fun y u => ∃ f s, N f ∧ s ∈ fins η ∧ y = app (jE f) s ∧
      u = app (j f) s) (by prove_def) (by
    rintro y u v ⟨f, s, hf, hs, rfl, rfl⟩ ⟨f', s', hf', hs', h1, rfl⟩
    have h2 := hlos (.equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormula Empty 2) (f := ![f, f']) (t := ![s, s'])
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    exact h2.1 h1)
  have hk : ∀ f s, N f → s ∈ fins η → k (app (jE f) s) = app (j f) s := fun f s hf hs =>
    hk2 _ _ ⟨f, s, hf, hs, rfl, rfl⟩
  refine ⟨k, ⟨hk1, fun y hy => ?_, fun φ c hc => ?_⟩, fun x hx => ?_, fun ξ hξ => ?_, hk⟩
  · obtain ⟨f, s, hf, -, hs, rfl⟩ := hU.exists_rep y hy
    rw [hk f s hf hs]
    exact lc_seedHull_sub h hN hM hη ((lc_seedHull_iff h hN hM hη).2 ⟨f, s, hf, hs, rfl⟩)
  · choose f s hf _ hs hcs using fun i => hU.exists_rep (c i) (hc i)
    rw [funext hcs]
    simp only [hk _ _ (hf _) (hs _)]
    exact (hlos φ hf hs).symm
  · obtain ⟨h1, h2⟩ := lc_app_const h hN hM hd (hdj ▸ hsub _ (empty_mem_fins _)) hx
    rw [← h2, ← hk _ _ h1 (empty_mem_fins _),
      (lc_app_const hU.emb hN hE hd (hdE (empty_mem_fins _)) hx).2]
  · obtain ⟨h1, h2⟩ := lc_app_lam h hN hM (F := fun _ => sUnion) (by prove_s1) hl hl1
      (singleton_mem_fins hξ)
    obtain ⟨-, h3⟩ := lc_app_lam hU.emb hN hE (F := fun _ => sUnion) (by prove_s1) hl hl2
      (singleton_mem_fins hξ)
    have h4 := hk _ _ h1 (singleton_mem_fins hξ)
    rwa [h2, h3, lc_sUnion_singleton] at h4

omit hU in
/-- For every elementary embedding `j : N → M` between inner models and every ordinal `η`, the
`N`-extender `E` of length `η` defined by `j` has an ultrapower embedding `j_E : N → M_E`. The class
`M_E` is an inner model, and there is an elementary embedding `k : M_E → M` with `j = k ∘ j_E` that is
the identity on `η`. -/
theorem IsClassEmb.exists_isUltExt (hη : IsOrd η) : ∃ (jE : V → V) (ME : V → Prop) (k : V → V),
    IsUltExt N (derExt N j η) η jE ME ∧ IsInnerModel ME ∧ IsClassEmb k ME M ∧
      (∀ x, N x → j x = k (jE x)) ∧ ∀ ξ, ξ ∈ η → k ξ = ξ := by
  have hU := lc_exists_ult h hN hM hη
  obtain ⟨k, h1, h2, h3, -⟩ := lc_factor_map h hN hM hU
  exact ⟨_, _, k, hU, hU.isInnerModel hN, h1, h2, h3⟩

omit h hM hU in
/-- The ultrapower embedding of an `N`-extender is unique. -/
theorem IsUltExt.unique {E : V} (h1 : IsUltExt N E η jE ME) (h2 : IsUltExt N E η j M) :
    (∀ y, ME y ↔ M y) ∧ ∀ x, N x → jE x = j x := by
  have hE := h1.isInnerModel hN
  have hM := h2.isInnerModel hN
  obtain ⟨k, hk, hk1, -, hk2⟩ := lc_factor_map h2.emb hN hM (h2.eq ▸ h1)
  have hsurj : ∀ y, M y → ∃ x, ME x ∧ k x = y := fun y hy => by
    obtain ⟨f, s, hf, -, hs, rfl⟩ := h2.exists_rep y hy
    have hη := h1.isOrd
    exact ⟨_, lc_seedHull_sub h1.emb hN hE hη
      ((lc_seedHull_iff h1.emb hN hE hη).2 ⟨f, s, hf, hs, rfl⟩), hk2 f s hf hs⟩
  have hid : ∀ y, ME y → k y = y := fun y => by
    refine mem_induction (P := fun y => ME y → k y = y) ?_ (fun y ih hy => ?_) y
    · exact (hE.dp (.var 0)).imp (.eq (hk.lc_dt (.var 0)) (.var 0))
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hsurj z (hM.trans _ _ (hk.mem _ hy) hz)
      have h3 := (hk.mem_iff hE hM hw hy).1 hz
      rwa [ih w h3 hw]
    · have h3 := hE.trans _ _ hy hz
      rw [← ih z hz h3]
      exact (hk.mem_iff hE hM h3 hy).2 hz
  refine ⟨fun y => ⟨fun hy => hid y hy ▸ hk.mem _ hy, fun hy => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hsurj y hy
    rwa [hid x hx]
  · rw [hk1 x hx, hid _ (h1.emb.mem _ hx)]

end Factor

end Woodin2019
