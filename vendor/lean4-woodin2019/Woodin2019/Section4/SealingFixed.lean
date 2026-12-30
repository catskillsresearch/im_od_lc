module

public import Woodin2019.Basic.Cardinals
public import Woodin2019.Section4.SealingTruthSmall
public import SetModel.Forcing.SmallForcing
public import SetModel.StationaryTower.ExistsCollapse

/-!
# Fixed points of the generic embeddings (Section 4)

* `Se_Cl μ θ`: the limit ordinal `θ > μ` is not the size of a subset of `V_β` for any `β < θ`, and every
  function from `μ` to `θ` is bounded. The property passes from a model to its transitive submodels
  (`se_cl_down`), and there are arbitrarily large such ordinals that are closed under a given operation
  (`se_exists_cl`).
* `se_j_eq_of_cl`: the generic embedding by the countable tower at an inaccessible cardinal `δ` does not move the
  ordinals `θ` with this property for `μ = δ`.
* `Se_Std μ s`: the set `s` is hereditarily finite, or an ordinal with this property, or a function from a
  hereditarily finite set to the ordinals with this property. The generic embedding does not move these sets
  (`Se_Std.fix`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The limit ordinal `θ > μ` does not inject in `V_β` for any `β < θ`, and every function from `μ` to `θ` is
bounded. -/
def Se_Cl [IsZF V] (μ θ : V) : Prop := IsLim θ ∧ μ ∈ θ ∧ (∀ β, β ∈ θ → ¬ θ ≼ᶜ Vs β) ∧
  ∀ f, IsFunc f μ θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ μ → app f x ∈ β

@[defn] protected theorem DP.se_Cl [IsZF V] {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Se_Cl (f c) (g c) := by unfold Woodin2019.Se_Cl; prove_def

@[defnu] protected theorem UP.se_Cl {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => Se_Cl (f A c) (g A c) := by unfold Woodin2019.Se_Cl; prove_up

/-- The set `s` is hereditarily finite, or an ordinal `θ` with `Se_Cl μ θ`, or a function from a hereditarily finite
set to such ordinals. -/
def Se_Std [IsZF V] (μ s : V) : Prop := s ∈ Vs (omega : V) ∨ Se_Cl μ s ∨
  ∃ k, k ∈ Vs (omega : V) ∧ IsFn s k ∧ ∀ i, i ∈ k → Se_Cl μ (app s i)

@[defn] protected theorem DP.se_Std [IsZF V] {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Se_Std (f c) (g c) := by unfold Woodin2019.Se_Std; prove_def

@[defnu] protected theorem UP.se_Std {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => Se_Std (f A c) (g A c) := by unfold Woodin2019.Se_Std; prove_up

section Down

variable {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (e : EndEmb A B) {μ θ s : A}

/-- The property of an ordinal passes to transitive submodels. -/
theorem se_cl_down (h : Se_Cl (e μ) (e θ)) : Se_Cl μ θ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : IsLim θ := e.isLim_iff.1 h1
  refine ⟨h1', e.mem_iff.1 h2, fun β hβ ⟨f, hf⟩ => ?_, fun f hf => ?_⟩
  · refine h3 _ (e.mem_iff.2 hβ) (LeC.trans ⟨e f, e.isInj_iff.2 hf⟩ (leC_of_subset fun z hz => ?_))
    obtain ⟨z, hz, rfl⟩ := e.mem_map.1 hz
    exact (e.mem_Vs_iff (h1'.1.mem hβ)).2 (e.mem_iff.1 hz)
  · obtain ⟨β, hβ, h5⟩ := h4 (e f) (e.isFunc_iff.2 hf)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun x hx => by rw [← e.mem_iff, e.map_app]; exact h5 _ (e.mem_iff.2 hx)⟩

theorem se_std_down (h : Se_Std (e μ) (e s)) : Se_Std μ s := by
  rcases h with h | h | ⟨k, hk, h1, h2⟩
  · refine .inl ((e.mem_Vs_iff isOrd_omega).1 ?_)
    rwa [e.map_omega]
  · exact .inr (.inl (se_cl_down e h))
  · rw [← e.map_Vs_omega] at hk
    obtain ⟨k, hk', rfl⟩ := e.mem_map.1 hk
    refine .inr (.inr ⟨k, hk', e.isFn_iff.1 h1, fun i hi => se_cl_down e ?_⟩)
    rw [e.map_app]
    exact h2 _ (e.mem_iff.2 hi)

end Down

section Exists

variable [IsZFC V]

/-- There are arbitrarily large ordinals with the property that are closed under a given operation. -/
theorem se_exists_cl {μ α : V} (hμ : IsOrd μ) (hα : IsOrd α) {G : V → V}
    (hG : DT fun c : Fin 1 → V => G (c 0)) (hGo : ∀ α, IsOrd α → IsOrd (G α)) :
    ∃ θ, Se_Cl μ θ ∧ α ∈ θ ∧ ∀ β, β ∈ θ → G β ∈ θ := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  obtain ⟨δ, hδ, hμδ⟩ := exists_isReg_mem μ hμ
  let h : V → V := fun β => lst fun κ => ¬ κ ≼ᶜ Vs β
  have hh : ∀ β, IsOrd (h β) ∧ ¬ h β ≼ᶜ Vs β := fun β => by
    obtain ⟨κ, hκ, h1⟩ := exists_hartogs (Vs β)
    have h2 := lst_spec (P := fun κ => ¬ κ ≼ᶜ Vs β) hκ.1 fun h2 => mem_irrefl κ ((h1 κ).2 ⟨hκ.1, h2⟩)
    exact ⟨h2.1, h2.2.1⟩
  obtain ⟨θ, hθ, h1, h2, h3⟩ := exists_closed_stage hδ (hμ.union hα) (G := fun β => G β ∪ h β)
    (by prove_def) fun β hβ => (hGo β hβ).union (hh β).1
  have ho : ∀ β, β ∈ θ → IsOrd β := fun β hβ => hθ.1.mem hβ
  refine ⟨θ, ⟨hθ, hμ.mem_of_subset_of_mem hθ.1 (fun z hz => mem_union.2 (.inl hz)) h1, fun β hβ h4 => ?_,
    fun f hf => ?_⟩, hα.mem_of_subset_of_mem hθ.1 (fun z hz => mem_union.2 (.inr hz)) h1, fun β hβ =>
      (hGo β (ho β hβ)).mem_of_subset_of_mem hθ.1 (fun z hz => mem_union.2 (.inl hz)) (h2 β hβ)⟩
  · have h5 := (hh β).1.mem_of_subset_of_mem hθ.1 (fun z hz => mem_union.2 (.inr hz)) (h2 β hβ)
    exact (hh β).2 ((leC_of_subset (hθ.1.1 _ h5)).trans h4)
  · have h4 : ∀ z, z ∈ repl μ (app f) → z ∈ θ := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
      exact hf.app_mem hx
    have h5 := h3 (repl μ (app f)) (fun z hz => ord_mem_Vs hθ (h4 z hz)) ⟨μ, hμδ, repl_leC _⟩
    refine ⟨rk (repl μ (app f)), (SetModel.mem_Vs hθ.1).1 h5, fun x hx => ?_⟩
    have h6 := rk_mem (mem_repl_of_mem (F := app f) hx)
    rwa [rk_ord (ho _ (hf.app_mem hx))] at h6

end Exists

/-! ### The generic embedding -/

section Tower

variable [IsZFC V] {δ : V} {ℙ : ForcingNotion V} {hℙ : IsTower δ ℙ} {J : Generic ℙ}
  {π : (J.uf hℙ).Ult → J.Ext}

/-- The generic embedding does not decrease an ordinal. -/
theorem se_chk_subset_j (hπ : J.IsCollapse hℙ π) {α : V} (hα : IsOrd α) :
    J.chkEmb α ⊆ π ((J.uf hℙ).j α) := by
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap (succ α)
  have hO : ∀ {ξ}, IsOrd ξ → IsOrd (π ((J.uf hℙ).j ξ)) := fun h => hπ.emb.isOrd_iff.2
    ((up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (J.uf hℙ) ![_]).2 h)
  by_contra hcon
  obtain ⟨x, hx, h1, hmin⟩ := exists_minimal (x := J.chkEmb (succ α)) (P := fun x => ¬ x ⊆ app c x)
    ⟨J.chkEmb α, J.chkEmb.mem_iff.2 (mem_succ.2 (.inr rfl)), by
      rwa [hc _ (mem_succ.2 (.inr rfl))]⟩
  obtain ⟨ξ, hξ, rfl⟩ := J.chkEmb.mem_map.1 hx
  have hξO := hα.succ.mem hξ
  rw [hc ξ hξ] at h1
  refine h1 fun z hz => ?_
  obtain ⟨η, hη, rfl⟩ := J.chkEmb.mem_map.1 hz
  have hη' := hα.succ.trans hη hξ
  have h2 : J.chkEmb η ⊆ π ((J.uf hℙ).j η) := by
    by_contra h3
    exact hmin _ hz (J.chkEmb.mem_iff.2 hη') (by rwa [hc η hη'])
  exact (J.chkEmb.isOrd_iff.2 (hξO.mem hη)).mem_of_subset_of_mem (hO hξO) h2 (hπ.mem_j.2 hη)

/-- The image of an ordinal `α < θ` is less than `θ`, if `θ` is a strong limit in the sense of `Se_Cl`: it is
the image of a set of functions of the ground model. -/
theorem se_j_mem_of_mem (hπ : J.IsCollapse hℙ π) (hP : ℙ.P ⊆ Vs δ) {θ α : V} (hθ : Se_Cl δ θ)
    (hδ : IsLim δ) (hα : α ∈ θ) : π ((J.uf hℙ).j α) ∈ J.chkEmb θ := by
  obtain ⟨h1, h2, h3, -⟩ := hθ
  have hαO := h1.1.mem hα
  have hO : IsOrd (π ((J.uf hℙ).j α)) := hπ.emb.isOrd_iff.2
    ((up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (J.uf hℙ) ![_]).2 hαO)
  refine (hO.mem_or_subset (J.chkEmb.isOrd_iff.2 h1.1)).resolve_right fun h4 => ?_
  -- the set of the functions that represent the elements of the image
  let N : V := Vs (succ α)
  have hN : N ∈ Vs θ := Vs_mem_Vs h1 (h1.2.2 _ hα)
  have hPθ : ℙ.P ∈ Vs θ := isTrans_mem_Vs h1 hP (Vs_mem_Vs h1 h2)
  let S : V := power (prod (sUnion ℙ.P) N) ∪ δ
  have hS : S ∈ Vs θ := union_mem_Vs h1 (power_mem_Vs h1 (prod_mem_Vs h1 (sUnion_mem_Vs h1 hPθ) hN))
    (ord_mem_Vs h1 h2)
  have hβθ : rk S ∈ θ := (SetModel.mem_Vs h1.1).1 hS
  have hSV : S ⊆ Vs (rk S) := fun z hz => (SetModel.mem_Vs (isOrd_rk S)).2 (rk_mem hz)
  have hδS : δ ⊆ rk S := fun ξ hξ => by
    have h5 := rk_mem (show ξ ∈ S from mem_union.2 (.inr hξ))
    rwa [rk_ord (hδ.1.mem hξ)] at h5
  have hω : (omega : V) ≼ᶜ Vs (rk S) := leC_of_subset fun z hz =>
    hSV z (mem_union.2 (.inr (omega_subset_of_isLim hδ z hz)))
  obtain ⟨h5, h6⟩ := cardSucc_spec hω
  have h7 : crd (Vs (rk S)) ∈ cardSucc (Vs (rk S)) := (h6 _).2 ⟨(isCard_crd _).1, crd_leC _⟩
  have h8 : cardSucc (Vs (rk S)) ⊆ θ := (h1.1.mem_or_subset h5.isOrd).resolve_left fun h =>
    h3 _ hβθ ((h6 _).1 h).2
  have h9 : IsCard (J.chkEmb (cardSucc (Vs (rk S)))) := (J.isReg_chk h5 ⟨_, h7, (leC_of_subset fun z hz =>
    Vs_mono hδ.1 (isOrd_rk S) hδS z (hP z hz)).trans (leC_crd _)⟩).isCard
  refine h9.2 _ (J.chkEmb.mem_iff.2 h7) ?_
  obtain ⟨c, -, hc⟩ := hπ.exists_isColl (N := N) (isTrans_Vs hαO.succ)
    ⟨α, (SetModel.mem_Vs hαO.succ).2 (by rw [rk_ord hαO]; exact mem_succ.2 (.inr rfl))⟩
  have h10 : π ((J.uf hℙ).j α) ⊆ repl (J.chkEmb (Vs (rk S))) (app c) := fun z hz => by
    obtain ⟨a, rfl⟩ := hπ.trans _ _ hz
    obtain ⟨f, rfl⟩ := (J.uf hℙ).cls_surjective a
    have h11 := (hπ.mem_iff _ _).1 hz
    rw [← Generic.cls_cstFnc] at h11
    have h12 : (J.cstFnc hℙ α).val ∈ fnS ℙ.P N := by
      change cstF α ∈ fnS ℙ.P N
      refine mem_fnS.2 ⟨by rw [dom_cstF]; exact J.mem_P (Generic.one_mem_of_isTower hℙ J), ?_, fun x hx => ?_⟩
      · rw [dom_cstF]; exact (isFunc_cstF (N := upair α α) (by simp)).isFn
      · rw [dom_cstF, mem_upair, or_self] at hx
        rw [hx, app_cstF]
        exact (SetModel.mem_Vs hαO.succ).2 (by rw [rk_ord hαO]; exact mem_succ.2 (.inr rfl))
    obtain ⟨f₂, h13, h14⟩ := Generic.exists_fnS_of_mem (isTrans_Vs hαO.succ)
      ⟨α, (SetModel.mem_Vs hαO.succ).2 (by rw [rk_ord hαO]; exact mem_succ.2 (.inr rfl))⟩ h12 h11
    rw [← h14, ← hc f₂ h13]
    exact mem_repl_of_mem (J.chkEmb.mem_iff.2 (hSV _ (mem_union.2 (.inl ((mem_sep).1 h13).1))))
  have h11 : ∀ {x y : V}, x ≼ᶜ y → J.chkEmb x ≼ᶜ J.chkEmb y := fun ⟨f, hf⟩ =>
    ⟨J.chkEmb f, J.chkEmb.isInj_iff.2 hf⟩
  exact (h11 (leC_of_subset h8)).trans ((leC_of_subset (Subset.trans h4 h10)).trans
    ((repl_leC _).trans (h11 (leC_crd _))))

/-- **Fixed points of the generic embeddings.** Let `δ` be inaccessible, and let `θ > δ` be a strong limit of
cofinality greater than `δ`, in the sense of `Se_Cl`. The generic embedding by a stationary tower at `δ` does
not move `θ`: it is continuous at `θ`, and the images of the ordinals `α < θ` are less than `θ`. -/
theorem se_j_eq_of_cl (hπ : J.IsCollapse hℙ π) (hP : ℙ.P ⊆ Vs δ) (hδ : IsInacc δ) {θ : V}
    (hθ : Se_Cl δ θ) : π ((J.uf hℙ).j θ) = J.chkEmb θ := by
  let K := J.uf hℙ
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => se_chk_subset_j hπ hθ.1.1 z hz⟩
  obtain ⟨a, rfl⟩ := hπ.trans _ _ hz
  obtain ⟨f, rfl⟩ := K.cls_surjective a
  obtain ⟨c, hc, hcf, hcd, h1⟩ := TowerUF.cls_mem.1 ((hπ.mem_iff _ _).1 hz)
  have hev : ∀ {n : ℕ} {h : (Fin n → V) → V}, DT h → DT fun c => f.ev (h c) := fun hh => f.ev_def hh
  have h2 : ∀ x, x ∈ c → f.ev x ∈ θ := fun x hx => by
    have := h1 x hx; rwa [K.cst_ev θ hcd hx] at this
  obtain ⟨α, hα, h3⟩ := hδ.sizeLt_of_mem (hP _ (J.mem_P hc))
  obtain ⟨g, hg, h4⟩ := exists_surj (h3.trans (leC_of_subset (hδ.1.1.1.1 α hα)))
    (hℙ.isStat (J.mem_P hc)).nonempty
  obtain ⟨β, hβ, h5⟩ := hθ.2.2.2 (lam δ fun ξ => f.ev (app g ξ))
    ((isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact h2 _ (hg.app_mem hξ))
  have h6 : ∀ x, x ∈ c → f.ev x ∈ β := fun x hx => by
    obtain ⟨ξ, hξ, rfl⟩ := h4 x hx
    have := h5 ξ hξ
    rwa [app_lam hξ] at this
  obtain ⟨d, hd, hdc, hdk⟩ := K.dir _ _ hc (K.cst β).dm_mem
  have h7 : K.cls f ∈ K.j β := TowerUF.cls_mem.2 ⟨d, hd, hdc.trans hcf, hdk, fun x hx => by
    rw [K.cst_ev β hdk hx, ← f.ev_inter hcf]
    exact h6 _ (hdc.2 x hx)⟩
  exact (J.chkEmb.isOrd_iff.2 hθ.1.1).trans ((hπ.mem_iff _ _).2 h7) (se_j_mem_of_mem hπ hP hθ hδ.1.1 hβ)

end Tower

/-- The generic embeddings by the countable tower at `δ` do not move the hereditarily finite sets, the ordinals
with the property `Se_Cl δ`, and the functions from hereditarily finite sets to such ordinals. -/
theorem Se_Std.fix [IsZFC V] {δ s : V} (hδ : IsInacc δ) (hs : Se_Std δ s) : Se_Fix δ s := by
  intro hl J π hπ
  have hcl : ∀ {θ}, Se_Cl δ θ → π ((J.uf (.countable hl)).j θ) = J.chkEmb θ := fun h =>
    se_j_eq_of_cl hπ (fun p hp => (mem_condQ.1 hp).1) hδ h
  rcases hs with h | h | ⟨k, hk, h1, h2⟩
  · exact hπ.j_Vs_omega h
  · exact hcl h
  · have h3 : IsFn (π ((J.uf (.countable hl)).j s)) (J.chkEmb k) := by
      rw [← hπ.j_Vs_omega hk]
      exact hπ.emb.isFn_iff.2 ((up_j_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) (J.uf _) ![s, k]).2 h1)
    refine h3.ext (J.chkEmb.isFn_iff.2 h1) fun i' hi' => ?_
    obtain ⟨i, hi, rfl⟩ := J.chkEmb.mem_map.1 hi'
    have h4 : opair (π ((J.uf (.countable hl)).j i)) (π ((J.uf (.countable hl)).j (app s i))) ∈
        π ((J.uf (.countable hl)).j s) :=
      (hπ.d0_iff (P := fun _ c => opair (c 0) (c 1) ∈ c 2) (by prove_d0) ![i, app s i, s]).2
        (h1.opair_app_mem hi)
    rw [hπ.j_Vs_omega (isTrans_Vs isOrd_omega k hk i hi), hcl (h2 i hi)] at h4
    rw [← (h3.opair_mem_iff hi').1 h4, ← J.chkEmb.map_app]

end Woodin2019
