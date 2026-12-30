module

public import Woodin2019.Section1.InftyBorelExtensions
public import SetModel.Determinacy.CofinalEmbeddings
public import SetModel.Forcing.GenericExtension
public import SetModel.Forcing.Iteration

/-!
# Automorphisms of forcing notions and names (Section 1.6)

Let `π` be an automorphism of the forcing notion `(P, R)`.

* `actN_chk`, `actN_nm`, `actN_actN`: the action of `π` on names.
* `ev_actN`: the value of the name `π(τ)` for the filter `π[g]` is the value of `τ` for `g`.
* `IsHSym.chk`, `IsHSym.of_NE`, `IsHSym.intro`, `IsHSym.actN`: hereditarily symmetric names.
* `forces_actN`: if `p` forces `φ(τ)`, then `π(p)` forces `φ(π(τ))`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {P R Γ F π σ t g g' x : V}

/-! ### The action on names -/

theorem actN_eq (π t : V) : actN π t = actStep π t (lam (tc t) (actN π)) := by
  rw [actN, recT_eq]; rfl

@[simp] theorem actN_chk (π x : V) : actN π (chk x) = chk x := by
  rw [actN_eq, actStep, ite_eq_right]
  exact chk_ne_nm _ _

/-- The pairs that define the image of the name with the pairs `t`. -/
noncomputable def actP (π t : V) : V :=
  repl (sep t fun z => ∃ c s, z = opair c s ∧ s ∈ dom π) fun z =>
    opair (actN π (pfst z)) (app π (psnd z))

@[defn] protected theorem DT.actP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => actP (f c) (g c) := by unfold Woodin2019.actP; prove_def

theorem mem_actP {z : V} :
    z ∈ actP π t ↔ ∃ c s, opair c s ∈ t ∧ s ∈ dom π ∧ z = opair (actN π c) (app π s) := by
  rw [actP, mem_repl]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, c, s, rfl, hs⟩ := (mem_sep).1 hw
    exact ⟨c, s, h1, hs, by rw [pfst_opair, psnd_opair]⟩
  · rintro ⟨c, s, h, hs, rfl⟩
    exact ⟨opair c s, (mem_sep).2 ⟨h, c, s, rfl, hs⟩, by rw [pfst_opair, psnd_opair]⟩

theorem ib_mem_tc_nm {c s t : V} (h : opair c s ∈ t) : c ∈ tc (nm t) := by
  have h4 : t ∈ tc (nm t) :=
    isTrans_tc _ (upair (succ ∅) t) (subset_tc _ _ (by simp [nm, opair])) _ (by simp)
  exact isTrans_tc _ _ (isTrans_tc _ _ (isTrans_tc _ _ h4 _ h) (upair c c) (by simp [opair]))
    _ (by simp)

theorem actN_nm (π t : V) : actN π (nm t) = nm (actP π t) := by
  have h1 : psnd (nm t) = t := by simp [nm]
  rw [actN_eq, actStep, h1, ite_eq_left rfl]
  congr 1
  refine SetModel.ext fun w => ?_
  rw [actP, mem_repl, mem_repl]
  refine exists_congr fun z => and_congr_right fun hz => ?_
  obtain ⟨h2, c, s, rfl, -⟩ := (mem_sep).1 hz
  rw [pfst_opair, app_lam (ib_mem_tc_nm h2)]

theorem actN_of_ne (h : ∀ x, t ≠ nm x) : actN π t = t := by
  rw [actN_eq, actStep, ite_eq_right (h _)]

/-- The composition of the actions of `π` and `σ` is the action of `π ∘ σ`. -/
theorem actN_actN (h : ∀ s, s ∈ dom σ → app σ s ∈ dom π) (t : V) :
    actN π (actN σ t) = actN (cmp π σ) t := by
  refine tc_induction (P := fun t => actN π (actN σ t) = actN (cmp π σ) t) (fun t ih => ?_) t
  by_cases h1 : ∃ x, t = nm x
  swap
  · have h1 : ∀ x, t ≠ nm x := fun x h2 => h1 ⟨x, h2⟩
    rw [actN_of_ne h1, actN_of_ne h1, actN_of_ne h1]
  obtain ⟨x, rfl⟩ := h1
  have hd : dom (cmp π σ) = dom σ := (isFn_lam _).dom_eq
  rw [actN_nm, actN_nm, actN_nm]
  congr 1
  refine SetModel.ext fun z => ?_
  rw [mem_actP, mem_actP]
  constructor
  · rintro ⟨c, s, h1, h2, rfl⟩
    obtain ⟨c', s', h3, h4, h5⟩ := mem_actP.1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
    exact ⟨c', s', h3, hd ▸ h4, by rw [ih c' (ib_mem_tc_nm h3), SetModel.cmp, app_lam h4]⟩
  · rintro ⟨c, s, h1, h2, rfl⟩
    rw [hd] at h2
    exact ⟨_, _, mem_actP.2 ⟨c, s, h1, h2, rfl⟩, h s h2, by
      rw [ih c (ib_mem_tc_nm h1), SetModel.cmp, app_lam h2]⟩

/-- The value of the name `π(t)` for the image of `g` is the value of `t` for `g`. -/
theorem ev_actN (hg : ∀ s, s ∈ g → s ∈ dom π) (h : ∀ s, s ∈ dom π → (app π s ∈ g' ↔ s ∈ g))
    (t : V) : ev g' (actN π t) = ev g t := by
  refine tc_induction (P := fun t => ev g' (actN π t) = ev g t) (fun t ih => ?_) t
  by_cases h1 : ∃ x, t = nm x
  swap
  · have h1 : ∀ x, t ≠ nm x := fun x h2 => h1 ⟨x, h2⟩
    rw [actN_of_ne h1]
    by_cases h2 : ∃ x, t = chk x
    · obtain ⟨x, rfl⟩ := h2; rw [ev_chk, ev_chk]
    · have h2 : ∀ x, t ≠ chk x := fun x h3 => h2 ⟨x, h3⟩
      rw [ev_of_ne h2 h1, ev_of_ne h2 h1]
  obtain ⟨x, rfl⟩ := h1
  rw [actN_nm]
  refine SetModel.ext fun z => ?_
  rw [mem_ev_nm, mem_ev_nm]
  constructor
  · rintro ⟨c, s, h1, h2, rfl⟩
    obtain ⟨c', s', h3, h4, h5⟩ := mem_actP.1 h2
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
    exact ⟨c', s', (h s' h4).1 h1, h3, ih c' (ib_mem_tc_nm h3)⟩
  · rintro ⟨c, s, h1, h2, rfl⟩
    exact ⟨_, _, (h s (hg s h1)).2 h1, mem_actP.2 ⟨c, s, h2, hg s h1, rfl⟩,
      (ih c (ib_mem_tc_nm h2)).symm⟩

open Classical in
theorem map_actN {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (π t : W) : e (actN π t) = actN (e π) (e t) := by
  refine e.map_recT (fun x g => ?_) t
  have h1 : e (psnd x) = psnd (e x) := by simp
  unfold actStep
  rw [apply_ite e]
  refine if_congr (by rw [← h1, ← e.map_nm, e.eq_iff]) ?_ rfl
  rw [e.map_nm, e.map_repl (F' := fun z => opair (app (e g) (pfst z)) (app (e π) (psnd z)))
    fun w _ => by simp, e.map_sep (P' := fun z => ∃ c s, z = opair c s ∧ s ∈ dom (e π))
      fun w _ => ?_, h1]
  constructor
  · rintro ⟨c, s, h2, h3⟩
    obtain ⟨c, s, h4, rfl, rfl⟩ := e.opair_eq h2
    rw [← e.map_dom, e.mem_iff] at h3
    exact ⟨c, s, h4, h3⟩
  · rintro ⟨c, s, rfl, h3⟩
    exact ⟨e c, e s, e.map_opair _ _, by rw [← e.map_dom, e.mem_iff]; exact h3⟩

/-! ### Automorphisms -/

theorem IsAutP.dom_eq (h : IsAutP P R π) : dom π = P := h.1.1.dom_eq

theorem IsAutP.app_mem (h : IsAutP P R π) {p : V} (hp : p ∈ P) : app π p ∈ P := h.1.1.app_mem hp

theorem actN_cmp (hπ : IsAutP P R π) (hσ : IsAutP P R σ) (t : V) :
    actN (SetModel.cmp π σ) t = actN π (actN σ t) :=
  (actN_actN (fun s hs => by
    rw [hπ.dom_eq]; exact hσ.app_mem (hσ.dom_eq ▸ hs)) t).symm

theorem isAutP_idF (P R : V) : IsAutP P R (idF P) := by
  have h : ∀ {p}, p ∈ P → app (idF P) p = p := fun hp => app_lam (F := fun p => p) hp
  refine ⟨⟨(isFn_lam _).isFunc fun p hp => (h hp).symm ▸ hp, fun a b ha hb h1 => ?_⟩,
    fun q hq => ⟨q, hq, h hq⟩, fun p q hp hq => by rw [h hp, h hq]⟩
  rwa [h ha, h hb] at h1

theorem ib_cmp_idF (h : IsAutP P R π) : SetModel.cmp (idF P) π = π := by
  refine (isFunc_cmp_of h.1.1 (isAutP_idF P R).1.1).isFn.ext h.1.1.isFn fun p hp => ?_
  rw [app_cmp_of_isFunc h.1.1 hp]
  exact app_lam (F := fun p => p) (h.app_mem hp)

/-- The image of a name is fixed by the identity. -/
theorem actN_idF_actN (h : IsAutP P R π) (t : V) : actN (idF P) (actN π t) = actN π t := by
  rw [← actN_cmp (isAutP_idF P R) h, ib_cmp_idF h]

theorem ib_NE_actN (h : IsAutP P R π) {b c s : V} (hc : NE P (actN π b) c s) :
    ∃ c' s', NE P b c' s' ∧ c = actN π c' := by
  by_cases h1 : ∃ x, b = nm x
  · obtain ⟨x, rfl⟩ := h1
    rw [actN_nm, NE_nm] at hc
    obtain ⟨c', s', h2, h3, h4⟩ := mem_actP.1 hc.2
    exact ⟨c', s', NE_nm.2 ⟨h.dom_eq ▸ h3, h2⟩, (opair_inj.1 h4).1⟩
  · rw [actN_of_ne fun x h2 => h1 ⟨x, h2⟩] at hc
    refine ⟨c, s, hc, ?_⟩
    obtain ⟨-, ⟨τ, h2, -⟩ | ⟨x, y, -, rfl, -⟩⟩ := hc
    · exact (h1 ⟨τ, h2⟩).elim
    · rw [actN_chk]

/-- The group of the automorphisms that fix the name `b`. -/
noncomputable def symG (Γ b : V) : V := sep Γ fun π => actN π b = b

@[defn] protected theorem DT.symG {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => symG (f c) (g c) := by unfold Woodin2019.symG; prove_def

theorem mem_symG {b : V} : π ∈ symG Γ b ↔ π ∈ Γ ∧ actN π b = b := mem_sep

theorem isAutGrp_symG (hΓ : IsAutGrp P R Γ) {b : V} (hb : actN (idF P) b = b) :
    IsAutGrp P R (symG Γ b) := by
  refine ⟨fun π h => hΓ.1 π (mem_symG.1 h).1, mem_symG.2 ⟨hΓ.2.1, hb⟩, fun π σ h1 h2 => ?_,
    fun π h => ?_⟩
  · obtain ⟨h1, h1'⟩ := mem_symG.1 h1
    obtain ⟨h2, h2'⟩ := mem_symG.1 h2
    exact mem_symG.2 ⟨hΓ.2.2.1 π σ h1 h2, by rw [actN_cmp (hΓ.1 π h1) (hΓ.1 σ h2), h2', h1']⟩
  · obtain ⟨h1, h1'⟩ := mem_symG.1 h
    obtain ⟨σ, h2, h3, h4⟩ := hΓ.2.2.2 π h1
    refine ⟨σ, mem_symG.2 ⟨h2, ?_⟩, h3, h4⟩
    have h5 := actN_cmp (hΓ.1 σ h2) (hΓ.1 π h1) b
    rwa [h4, hb, h1', eq_comm] at h5

/-! ### Hereditarily symmetric names -/

theorem isHSym_iff {τ : V} : IsHSym P Γ F τ ↔
    ∃ T, τ ∈ T ∧ NClosed P T ∧ ∀ b, b ∈ T → symG Γ b ∈ F := Iff.rfl

theorem IsHSym.symG_mem {τ : V} (h : IsHSym P Γ F τ) : symG Γ τ ∈ F :=
  let ⟨_, h1, _, h2⟩ := h; h2 τ h1

theorem IsHSym.of_NE {τ c s : V} (h : IsHSym P Γ F τ) (hc : NE P τ c s) : IsHSym P Γ F c :=
  let ⟨T, h1, h2, h3⟩ := h; ⟨T, h2 τ h1 c s hc, h2, h3⟩

theorem IsHSym.chk (hΓ : Γ ∈ F) (x : V) : IsHSym P Γ F (chk x) := by
  refine ⟨repl (tc (upair x x)) SetModel.chk, mem_repl_of_mem (subset_tc _ _ (by simp)),
    fun b hb c s hc => ?_, fun b hb => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hb
    obtain ⟨-, z, hz, rfl⟩ := NE_chk.1 hc
    exact mem_repl_of_mem (isTrans_tc _ y hy z hz)
  · obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hb
    have h1 : (sep Γ fun π => actN π (SetModel.chk y) = SetModel.chk y) = Γ :=
      SetModel.ext fun π => by rw [mem_sep]; simp
    rw [h1]; exact hΓ

theorem IsHSym.intro {τ : V} (h : symG Γ τ ∈ F) (h' : ∀ c s, NE P τ c s → IsHSym P Γ F c) :
    IsHSym P Γ F τ := by
  obtain ⟨T, h1, h2⟩ := exists_nclosed P τ
  refine ⟨sep T fun b => b = τ ∨ IsHSym P Γ F b, (mem_sep).2 ⟨h1, .inl rfl⟩,
    fun b hb c s hc => ?_, fun b hb => ?_⟩
  · obtain ⟨h3, h4⟩ := (mem_sep).1 hb
    refine (mem_sep).2 ⟨h2 b h3 c s hc, .inr ?_⟩
    rcases h4 with rfl | h4
    · exact h' c s hc
    · exact h4.of_NE hc
  · rcases ((mem_sep).1 hb).2 with rfl | h4
    · exact h
    · exact h4.symG_mem

/-- The image of a hereditarily symmetric name under an element of the group is hereditarily
symmetric. -/
theorem IsHSym.actN (hS : IsSymSys P R Γ F) {τ : V} (h : IsHSym P Γ F τ) (hπ : π ∈ Γ) :
    IsHSym P Γ F (actN π τ) := by
  obtain ⟨T, h1, h2, h3⟩ := h
  have hΓ := hS.2.1
  have hπ' := hΓ.1 π hπ
  refine ⟨repl T (Woodin2019.actN π), mem_repl_of_mem h1, fun b hb c s hc => ?_, fun b hb => ?_⟩
  · obtain ⟨b, hbT, rfl⟩ := (mem_repl).1 hb
    obtain ⟨c', s', h4, rfl⟩ := ib_NE_actN hπ' hc
    exact mem_repl_of_mem (h2 b hbT c' s' h4)
  · obtain ⟨b, hbT, rfl⟩ := (mem_repl).1 hb
    have h4 : symG Γ b ∈ F := h3 b hbT
    refine hS.2.2.2.2.1 _ _ (hS.2.2.2.2.2.2 _ π h4 hπ) (fun σ hσ => ?_) (fun σ hσ => ?_)
      (isAutGrp_symG hΓ (actN_idF_actN hπ' b))
    · obtain ⟨h5, k, hk, h6⟩ := (mem_sep).1 hσ
      obtain ⟨hk, hk'⟩ := mem_symG.1 hk
      refine mem_symG.2 ⟨h5, ?_⟩
      rw [← actN_cmp (hΓ.1 σ h5) hπ', h6, actN_cmp hπ' (hΓ.1 k hk), hk']
    · exact (mem_symG.1 hσ).1

/-! ### Automorphisms and forcing -/

section Forcing

variable [Countable V] {ℙ : ForcingNotion V}

/-- The inverse image of a generic filter under an automorphism. -/
def autGen (G : Generic ℙ) (h : IsAutP ℙ.P ℙ.R π) : Generic ℙ where
  carrier := {p | p ∈ ℙ.P ∧ app π p ∈ G}
  mem_P := fun hp => hp.1
  up := fun hp hpq => ⟨hpq.2.1, G.up hp.2 ((h.2.2 _ _ hpq.1 hpq.2.1).1 hpq)⟩
  dir := fun {p q} hp hq => by
    obtain ⟨r, hr, h1, h2⟩ := G.dir hp.2 hq.2
    obtain ⟨r, hrP, rfl⟩ := h.2.1 r (G.mem_P hr)
    exact ⟨r, ⟨hrP, hr⟩, (h.2.2 _ _ hrP hp.1).2 h1, (h.2.2 _ _ hrP hq.1).2 h2⟩
  meets := fun D hD => by
    obtain ⟨d, hd, hdG⟩ := G.meets (repl (D ∩ ℙ.P) (app π)) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := h.2.1 q hq
      obtain ⟨d, hd, hdp⟩ := hD p hp
      exact ⟨_, mem_repl_of_mem (mem_inter.2 ⟨hd, hdp.1⟩), (h.2.2 _ _ hdp.1 hp).1 hdp⟩
    obtain ⟨d, hdD, rfl⟩ := (mem_repl).1 hd
    exact ⟨d, (mem_inter.1 hdD).1, (mem_inter.1 hdD).2, hdG⟩

/-- **Invariance of forcing.** If `p` forces `φ(τ)`, then `π(p)` forces `φ(π(τ))`, for an
automorphism `π` of the forcing notion. -/
theorem forces_actN (h : IsAutP ℙ.P ℙ.R π) {φ : L.BoundedFormula Empty n} {p : V} {v : Fin n → V}
    (hp : Forces ℙ.P ℙ.R φ p v) : Forces ℙ.P ℙ.R φ (app π p) fun i => actN π (v i) := by
  have hpP := hp.mem
  refine forces_iff.2 ⟨h.app_mem hpP, fun G hG => ?_⟩
  let H := autGen G h
  have h1 := (forces_iff.1 hp).2 H ⟨hpP, hG⟩
  -- the filter `H`, as an element of the extension by `G`
  let g : G.Ext := sep (G.chkEmb ℙ.P) fun q => app (G.chkEmb π) q ∈ G.gen
  have hg : ∀ q, G.chkEmb q ∈ g ↔ q ∈ H := fun q => by
    rw [show G.chkEmb q ∈ g ↔ _ from mem_sep, G.chkEmb.mem_iff, ← G.chkEmb.map_app,
      G.chkEmb_apply (app π q), G.chk_mem_gen]
    exact Iff.rfl
  have hdom : dom (G.chkEmb π) = G.chkEmb ℙ.P := by rw [← G.chkEmb.map_dom, h.dom_eq]
  have hg₁ : ∀ s, s ∈ g → s ∈ dom (G.chkEmb π) := fun s hs => hdom ▸ ((mem_sep).1 hs).1
  have hg₂ : ∀ s, s ∈ dom (G.chkEmb π) → (app (G.chkEmb π) s ∈ G.gen ↔ s ∈ g) := fun s hs => by
    rw [show s ∈ g ↔ _ from mem_sep, and_iff_right (hdom ▸ hs)]
  let E : EndEmb H.Ext G.Ext := Generic.evEmb G.chkEmb hg
  have hE : ∀ a, E (H.val a) = G.val (actN π a) := fun a => by
    rw [← G.ev_gen, map_actN, ev_actN hg₁ hg₂]; rfl
  have hsurj : Function.Surjective E := fun y => by
    obtain ⟨b, rfl⟩ := G.val_surjective y
    -- the inverse of `π`
    let ρ : V := sep (prod ℙ.P ℙ.P) fun z => opair (psnd z) (pfst z) ∈ π
    have hρ : ∀ a b, opair a b ∈ ρ ↔ b ∈ ℙ.P ∧ a = app π b := fun a b => by
      rw [show opair a b ∈ ρ ↔ _ from mem_sep, psnd_opair, pfst_opair, opair_mem_prod]
      constructor
      · rintro ⟨h2, h3⟩; exact ⟨h2.2, (h.1.1.opair_mem_iff h2.2).1 h3⟩
      · rintro ⟨h2, rfl⟩; exact ⟨⟨h.app_mem h2, h2⟩, (h.1.1.opair_mem_iff h2).2 rfl⟩
    have hρf : IsFunc ρ ℙ.P ℙ.P := by
      refine ⟨fun z hz => ((mem_sep).1 hz).1, fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := h.2.1 a ha
      exact ⟨b, (hρ _ _).2 ⟨hb, rfl⟩, fun b' h2 =>
        h.1.2 b' b ((hρ _ _).1 h2).1 hb ((hρ _ _).1 h2).2.symm⟩
    have hρa : ∀ a, a ∈ ℙ.P → app ρ a ∈ ℙ.P ∧ app π (app ρ a) = a := fun a ha => by
      have h2 := (hρ a _).1 ((hρf.opair_mem_iff ha).2 rfl)
      exact ⟨h2.1, h2.2.symm⟩
    refine ⟨H.val (actN ρ b), ?_⟩
    rw [hE, actN_actN (fun s hs => by rw [h.dom_eq]; exact (hρa s (hρf.dom_eq ▸ hs)).1),
      ← G.ev_gen, map_actN, ← G.ev_gen]
    have h3 : IsFunc (SetModel.cmp π ρ) ℙ.P ℙ.P := isFunc_cmp_of hρf h.1.1
    have h4 : SetModel.cmp π ρ = idF ℙ.P :=
      h3.isFn.ext (isFn_lam _) fun a ha => by
        rw [app_cmp_of_isFunc hρf ha, (hρa a ha).2]; exact (app_lam (F := fun p => p) ha).symm
    rw [h4]
    have h5 : dom (G.chkEmb (idF ℙ.P)) = G.chkEmb ℙ.P := by
      rw [← G.chkEmb.map_dom, (isAutP_idF ℙ.P ℙ.R).dom_eq]
    refine ev_actN (fun s hs => ?_) (fun s hs => ?_) _
    · obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hs
      rw [h5]; exact G.chkEmb.mem_iff.2 (G.mem_P hp)
    · rw [h5] at hs
      obtain ⟨p, hp, rfl⟩ := G.chkEmb.mem_map.1 hs
      rw [← G.chkEmb.map_app, show app (idF ℙ.P) p = p from app_lam (F := fun p => p) hp]
  let f : H.Ext ≃[L] G.Ext := equivOfMem (.ofBijective E ⟨E.inj, hsurj⟩) fun x y => E.mem_iff
  have h2 := (StrongHomClass.realize_boundedFormula f φ).2 h1
  refine (iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (funext fun i => ?_))).1 h2
  exact hE (v i)

end Forcing

end Woodin2019
