module

public import SetModel.Forcing.Iteration
public import SetModel.UniversallyBaire.OfTrees
public import Woodin2019.Section6.CorrectnessCollapse

/-!
# Universally Baire sets in extensions without new `ω`-sequences

Let `M` be a countable model of ZF, let `A` be universally Baire in `M`, and let `H` be an `M`-generic filter such that
`M[H]` satisfies the axiom of choice and has no new `ω`-sequences of elements of `M`. Then `A` is universally Baire in
`M[H]` (`cr_isUB_chk`).

Let `ℙ` be a forcing notion of `M[H]`, and let `τ` be a name for a real. In `M` the iteration has the conditions
`(q, s)`, where `q` forces that `s` belongs to `ℙ`, and `τ` gives a name `crT` for a real over the iteration. The
preimage of `A` in the space of the filters on the iteration has the property of Baire in `M`, with an open set `U₀`
and nowhere dense sets `N₀(k)`. A filter `h` on `ℙ` that belongs to `M[H]` and that meets countably many dense sets
contains the second components of a descending sequence of conditions `(q, s)` with `q ∈ H`. This sequence belongs to
`M`, and it generates in `M` a filter that avoids the sets `N₀(k)` and that gives the same real.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

open Iteration NameSpace

variable {M : Type u} [L.Structure M] [IsZF M] [Countable M] {ℙ₀ : ForcingNotion M} {n : ℕ}

/-- The condition `q` forces `(s, w) ∈ T` for the names `s`, `T` and the set `w`. -/
def CrFT (ℙ₀ : ForcingNotion M) (T q s w : M) : Prop :=
  q ∈ ℙ₀.P ∧ ∀ H : Generic ℙ₀, q ∈ H → opair (H.val s) (H.chkEmb w) ∈ H.val T

@[defn] protected theorem DP.crFT {T : M} {f g h : (Fin n → M) → M} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => CrFT ℙ₀ T (f c) (g c) (h c) :=
  have h1 : UP.{u} fun _ (c : Fin 3 → _) => opair (c 0) (c 1) ∈ c 2 := by prove_up
  (h1.forced ℙ₀).subst (t := ![f, g, fun c => chk (h c), fun _ => T]) fun i => by
    fin_cases i <;> first | assumption | exact .const _ | exact DT.chk hh

/-- The name over the iteration that is given by a name `T` over the second forcing notion. -/
noncomputable def crT (ℙ₀ : ForcingNotion M) (q₀ N P T : M) : M :=
  sep (prod (itP ℙ₀ q₀ N P) (prod omega omega)) fun z => CrFT ℙ₀ T (pfst (pfst z)) (psnd (pfst z)) (psnd z)

variable {q₀ N P R T : M}

theorem mem_crT {q s w : M} : opair (opair q s) w ∈ crT ℙ₀ q₀ N P T ↔
    (opair q s ∈ itP ℙ₀ q₀ N P ∧ w ∈ prod (omega : M) omega) ∧ CrFT ℙ₀ T q s w := by
  rw [crT, mem_sep, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]

theorem crT_coh (h1 : ∀ H : Generic ℙ₀, q₀ ∈ H → Coh (H.val P) (H.val R) (H.val T)) :
    Coh (itP ℙ₀ q₀ N P) (itR ℙ₀ q₀ N P R) (crT ℙ₀ q₀ N P T) := by
  refine ⟨fun z hz => ((mem_sep).1 hz).1, fun r q q' k m m' hr hr' h2 h3 => ?_⟩
  obtain ⟨r, t, rfl⟩ := exists_of_mem_itP hr.1
  obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hr.2.1
  obtain ⟨q', s', rfl⟩ := exists_of_mem_itP hr'.2.1
  obtain ⟨h4, -, h5, h6⟩ := le_it.1 hr
  obtain ⟨-, -, h7, h8⟩ := le_it.1 hr'
  obtain ⟨H, hH⟩ := exists_generic ℙ₀ h5.1
  obtain ⟨-, -, h9⟩ := mem_crT.1 h2
  obtain ⟨-, -, h10⟩ := mem_crT.1 h3
  have h11 := h9 H (H.up hH h5)
  have h12 := h10 H (H.up hH h7)
  rw [H.chkEmb.map_opair] at h11 h12
  exact H.chkEmb.eq_iff.1 ((h1 H (H.up hH (mem_itP.1 h4).2.1)).2 _ _ _ _ _ _ (h6.2 H hH) (h8.2 H hH) h11 h12)

variable (H : Generic ℙ₀)

/-- The conditions `(q, s)` with `q ∈ H` such that the value of `s` belongs to a given filter are directed. -/
theorem cr_it_dir (hN : ∀ c s, NE ℙ₀.P P c s → c ∈ N) (hq₀ : q₀ ∈ H) {h : H.Ext}
    (hh : IsFilt (H.val P) (H.val R) h) {q s q' s' : M} (h1 : opair q s ∈ itP ℙ₀ q₀ N P) (h2 : q ∈ H)
    (h3 : H.val s ∈ h) (h4 : opair q' s' ∈ itP ℙ₀ q₀ N P) (h5 : q' ∈ H) (h6 : H.val s' ∈ h) :
    ∃ r t, opair r t ∈ itP ℙ₀ q₀ N P ∧ r ∈ H ∧ H.val t ∈ h ∧
      Le (itP ℙ₀ q₀ N P) (itR ℙ₀ q₀ N P R) (opair r t) (opair q s) ∧
        Le (itP ℙ₀ q₀ N P) (itR ℙ₀ q₀ N P R) (opair r t) (opair q' s') := by
  obtain ⟨r, hr, h7, h8⟩ := hh.2.2.2 _ _ h3 h6
  obtain ⟨q₁, hq₁, h9, h10⟩ := H.dir h2 h5
  obtain ⟨c, rfl⟩ := H.val_surjective r
  have hU : UP.{u} fun _ (c : Fin 5 → _) =>
      Le (c 0) (c 1) (c 2) (c 3) ∧ Le (c 0) (c 1) (c 2) (c 4) := by prove_up
  obtain ⟨q₂, s₂, h11, hq₂, h12, h13⟩ := exists_mem_itP hN H hq₀ (hh.1 _ hr) hq₁
  rw [h13] at h7 h8 hr
  obtain ⟨q₃, hq₃, h14⟩ := hU.exists_forced H ![P, R, s₂, s, s'] ⟨h7, h8⟩
  obtain ⟨q₄, hq₄, h15, h16⟩ := H.dir hq₂ hq₃
  have hT := ℙ₀.isPoset
  obtain ⟨h17, h18, h19⟩ := mem_itP.1 h11
  have h20 : opair q₄ s₂ ∈ itP ℙ₀ q₀ N P :=
    mem_itP.2 ⟨h17, hT.trans h15 h18, h15.1, fun K hK => h19.2 K (K.up hK h15)⟩
  have h21 := hT.trans h15 h12
  exact ⟨q₄, s₂, h20, hq₄, hr,
    le_it.2 ⟨h20, h1, hT.trans h21 h9, h15.1, fun K hK => (h14 K (K.up hK h16)).1⟩,
    le_it.2 ⟨h20, h4, hT.trans h21 h10, h15.1, fun K hK => (h14 K (K.up hK h16)).2⟩⟩

/-- A dense set of conditions of the iteration gives a dense set of values. -/
theorem cr_it_dense (hN : ∀ c s, NE ℙ₀.P P c s → c ∈ N) (hq₀ : q₀ ∈ H) {D : M}
    (hD : ∀ z, z ∈ itP ℙ₀ q₀ N P → ∃ d, d ∈ D ∧ Le (itP ℙ₀ q₀ N P) (itR ℙ₀ q₀ N P R) d z) {p : H.Ext}
    (hp : p ∈ H.val P) : ∃ q s, (opair q s ∈ D ∧ opair q s ∈ itP ℙ₀ q₀ N P) ∧ q ∈ H ∧
      Le (H.val P) (H.val R) (H.val s) p := by
  obtain ⟨q, s, h1, h2, -, rfl⟩ := exists_mem_itP hN H hq₀ hp hq₀
  obtain ⟨q', h3, -, s', h4, h5⟩ :=
    H.meets_below (D := fun q' =>
      ∃ s', (opair q' s' ∈ D ∧ opair q' s' ∈ itP ℙ₀ q₀ N P) ∧ FR ℙ₀ P R q' s' s) (by prove_def) h2
    fun r hr => by
      obtain ⟨h6, h7, h8⟩ := mem_itP.1 h1
      obtain ⟨d, hd, h9⟩ :=
        hD (opair r s) (mem_itP.2 ⟨h6, ℙ₀.isPoset.trans hr h7,
          hr.1, fun K hK => h8.2 K (K.up hK hr)⟩)
      obtain ⟨a, b, rfl⟩ := exists_of_mem_itP h9.1
      obtain ⟨-, -, h10, h11⟩ := le_it.1 h9
      exact ⟨a, h10, b, ⟨hd, h9.1⟩, h11⟩
  exact ⟨q', s', h4, h3, h5.2 H h3⟩

/-- The conditions `(q, s)` with `q ∈ H` such that the value of `s` belongs to `h`. -/
noncomputable def crFl (q₀ N P : M) (h : H.Ext) : H.Ext :=
  sep (H.chkEmb (itP ℙ₀ q₀ N P)) fun z => pfst z ∈ H.gen ∧ ev H.gen (psnd z) ∈ h

omit [Countable M] in
variable {H} in
theorem mem_crFl {h : H.Ext} {q s : M} : H.chkEmb (opair q s) ∈ crFl H q₀ N P h ↔
    opair q s ∈ itP ℙ₀ q₀ N P ∧ q ∈ H ∧ H.val s ∈ h := by
  rw [crFl, mem_sep, H.chkEmb.mem_iff, ← H.chkEmb.map_pfst, ← H.chkEmb.map_psnd, pfst_opair, psnd_opair,
    H.ev_gen, show H.chkEmb q ∈ H.gen ↔ q ∈ H from H.chk_mem_gen]

variable {H} in
theorem exists_of_mem_crFl {h z : H.Ext} (hz : z ∈ crFl H q₀ N P h) : ∃ q s, z = H.chkEmb (opair q s) := by
  obtain ⟨w, hw, rfl⟩ := H.chkEmb.mem_map.1 ((mem_sep).1 hz).1
  obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hw
  exact ⟨q, s, rfl⟩

/-- **A filter in the ground model.** Let `h` be a filter of `M[H]` in the space of the name with the value `T`, and let
`D` be a sequence of sets of conditions of the iteration such that for each `k` a condition `(q, s) ∈ D(k)` with `q ∈ H`
has its second component in `h`. Then there is a filter `g ∈ M` in the space of the name `crT` that gives the same real
and that contains such conditions. -/
theorem cr_exists_ground_filter [IsZFC H.Ext] (hcl : CrClosed H.chkEmb) (hN : ∀ c s, NE ℙ₀.P P c s → c ∈ N)
    (hq₀ : q₀ ∈ H) (hp : IsPoset (itP ℙ₀ q₀ N P) (itR ℙ₀ q₀ N P R))
    (h1 : ∀ H : Generic ℙ₀, q₀ ∈ H → Coh (H.val P) (H.val R) (H.val T)) {h : H.Ext}
    (hh : h ∈ spc (H.val P) (H.val R) (H.val T)) {D : M}
    (hD : ∀ k, k ∈ (omega : M) → ∃ z, z ∈ app D k ∧ H.chkEmb z ∈ crFl H q₀ N P h) {z₀ : M}
    (hz₀ : H.chkEmb z₀ ∈ crFl H q₀ N P h) :
    ∃ g, g ∈ spc (itP ℙ₀ q₀ N P) (itR ℙ₀ q₀ N P R) (crT ℙ₀ q₀ N P T) ∧
      H.chkEmb (rdn (crT ℙ₀ q₀ N P T) g) = rdn (H.val T) h ∧ z₀ ∈ g ∧
        ∀ k, k ∈ (omega : M) → ∃ z, z ∈ app D k ∧ z ∈ g ∧ H.chkEmb z ∈ crFl H q₀ N P h := by
  obtain ⟨hhf, hhr⟩ := mem_spc.1 hh
  let i := H.chkEmb
  let Q := itP ℙ₀ q₀ N P
  let S := itR ℙ₀ q₀ N P R
  let σ := crT ℙ₀ q₀ N P T
  let F := crFl H q₀ N P h
  obtain ⟨x₀, hx₀⟩ := hcl.real hhr
  have hx₀' : IsFunc x₀ omega omega := H.chkEmb.isReal_iff.1 (hx₀ ▸ hhr)
  -- the conditions are directed
  have hdir : ∀ z w, i z ∈ F → i w ∈ F → ∃ v, i v ∈ F ∧ Le Q S v z ∧ Le Q S v w := fun z w hz hw => by
    obtain ⟨q, s, h2⟩ := exists_of_mem_crFl hz
    obtain ⟨q', s', h3⟩ := exists_of_mem_crFl hw
    obtain rfl := i.eq_iff.1 h2
    obtain rfl := i.eq_iff.1 h3
    obtain ⟨h4, h5, h6⟩ := mem_crFl.1 hz
    obtain ⟨h7, h8, h9⟩ := mem_crFl.1 hw
    obtain ⟨r, t, h10, h11, h12, h13, h14⟩ := cr_it_dir (R := R) H hN hq₀ hhf h4 h5 h6 h7 h8 h9
    exact ⟨_, mem_crFl.2 ⟨h10, h11, h12⟩, h13, h14⟩
  -- a condition that gives a value of the real
  have hval : ∀ k, k ∈ (omega : M) → ∃ z, i z ∈ F ∧ opair z (opair k (app x₀ k)) ∈ σ := fun k hk => by
    have hk' : i k ∈ (omega : H.Ext) := i.mem_omega_iff.2 hk
    have h2 := hhr.opair_app_mem hk'
    rw [hx₀, ← i.map_app, ← hx₀] at h2
    obtain ⟨-, t, ht, h3⟩ := opair_mem_rdn.1 h2
    rw [← i.map_opair] at h3
    obtain ⟨q₂, t₀, h4, hq₂, -, rfl⟩ := exists_mem_itP hN H hq₀ (hhf.1 _ ht) hq₀
    have hU : UP.{u} fun _ (c : Fin 3 → _) => opair (c 0) (c 1) ∈ c 2 := by prove_up
    obtain ⟨q₃, hq₃, h5⟩ := hU.exists_forced H ![t₀, chk (opair k (app x₀ k)), T] h3
    obtain ⟨q₄, hq₄, h6, h7⟩ := H.dir hq₂ hq₃
    obtain ⟨h8, h9, h10⟩ := mem_itP.1 h4
    have h11 : opair q₄ t₀ ∈ itP ℙ₀ q₀ N P :=
      mem_itP.2 ⟨h8, ℙ₀.isPoset.trans h6 h9, h6.1, fun K hK => h10.2 K (K.up hK h6)⟩
    exact ⟨_, mem_crFl.2 ⟨h11, hq₄, ht⟩, mem_crT.2 ⟨⟨h11, opair_mem_prod.2 ⟨hk, hx₀'.app_mem hk⟩⟩, h6.1,
      fun K hK => h5 K (K.up hK h7)⟩⟩
  -- the descending sequence
  have hle : ∀ {z w}, Le (i Q) (i S) (i z) (i w) ↔ Le Q S z w := fun {z w} => by
    rw [Le, Le, i.mem_iff, i.mem_iff, ← i.map_opair, i.mem_iff]
  obtain ⟨f, hf, hf0, hf1⟩ := exists_dc (S := F) (R := fun k z z' => Le (i Q) (i S) z' z ∧
      (∃ d, d ∈ app (i D) k ∧ d ∈ F ∧ Le (i Q) (i S) z' d) ∧
        ∃ w, Le (i Q) (i S) z' w ∧ opair w (opair k (app (i x₀) k)) ∈ i σ) (by prove_def) hz₀
    fun k hk z hz => by
      obtain ⟨k, hk', rfl⟩ := i.exists_omega hk
      obtain ⟨q, s, rfl⟩ := exists_of_mem_crFl hz
      obtain ⟨d, hd, hdF⟩ := hD k hk'
      obtain ⟨w, hwF, hw⟩ := hval k hk'
      obtain ⟨v, hv, h2, h3⟩ := hdir _ _ hz hdF
      obtain ⟨v', hv', h4, h5⟩ := hdir _ _ hv hwF
      refine ⟨i v', hv', hle.2 (hp.trans h4 h2), ⟨i d, ?_, hdF, hle.2 (hp.trans h4 h3)⟩, i w, hle.2 h5, ?_⟩
      · rw [← i.map_app]; exact i.mem_iff.2 hd
      · rw [← i.map_app, ← i.map_opair, ← i.map_opair]; exact i.mem_iff.2 hw
  obtain ⟨f₀, rfl⟩ := hcl f hf.isFn fun k hk => by
    obtain ⟨q, s, h2⟩ := exists_of_mem_crFl (hf.app_mem hk); exact ⟨_, h2⟩
  have hf0' : app f₀ ∅ = z₀ := i.eq_iff.1 (by rw [i.map_app, i.map_empty]; exact hf0)
  have hf2 : ∀ k, k ∈ (omega : M) → Le Q S (app f₀ (succ k)) (app f₀ k) ∧
      (∃ d, d ∈ app D k ∧ i d ∈ F ∧ Le Q S (app f₀ (succ k)) d) ∧
        ∃ w, Le Q S (app f₀ (succ k)) w ∧ opair w (opair k (app x₀ k)) ∈ σ := fun k hk => by
    obtain ⟨h2, ⟨d, h3, h4, h5⟩, w, h6, h7⟩ := hf1 _ (i.mem_omega_iff.2 hk)
    rw [← i.map_succ, ← i.map_app] at h2 h5 h6
    rw [← i.map_app] at h2 h3 h7
    obtain ⟨d, hd, rfl⟩ := i.mem_map.1 h3
    obtain ⟨w, -, rfl⟩ := i.mem_map.1 h6.2.1
    rw [← i.map_opair, ← i.map_opair, i.mem_iff] at h7
    exact ⟨hle.1 h2, ⟨d, hd, h4, hle.1 h5⟩, w, hle.1 h6, h7⟩
  let y : M := lam omega fun k => app f₀ (succ k)
  have hy : ∀ k, k ∈ (omega : M) → app y k = app f₀ (succ k) := fun k hk => app_lam hk
  obtain ⟨g, hg, hgx, hyg⟩ := exists_filter (τ := σ) (q := y) hp (crT_coh h1) hx₀'
    (fun k hk => by rw [hy k hk, hy _ (succ_mem_omega hk)]; exact (hf2 _ (succ_mem_omega hk)).1)
      fun k hk => by rw [hy k hk]; exact (hf2 k hk).2.2
  have hup := (mem_spc.1 hg).1.2.2.1
  refine ⟨g, hg, by rw [hgx]; exact hx₀.symm, ?_, fun k hk => ?_⟩
  · have h2 := hyg ∅ empty_mem_omega
    rw [hy _ empty_mem_omega] at h2
    exact hup _ _ h2 (hf0' ▸ (hf2 ∅ empty_mem_omega).1)
  · obtain ⟨-, ⟨d, hd, hdF, h3⟩, -⟩ := hf2 k hk
    exact ⟨d, hd, hup _ _ (hy k hk ▸ hyg k hk) h3, hdF⟩

/-- **Universally Baire sets in extensions without new `ω`-sequences.** Let `A` be universally Baire in the countable
model `M` of ZF. If the generic extension `M[H]` satisfies the axiom of choice, and `M` contains the `ω`-sequences of
its elements that belong to `M[H]`, then `A` is universally Baire in `M[H]`. -/
theorem cr_isUB_chk [IsZFC H.Ext] (hcl : CrClosed H.chkEmb) {A : M} (hA : IsUB A) : IsUB (H.chkEmb A) := by
  have hAR : H.chkEmb A ⊆ Rl H.Ext := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := H.chkEmb.mem_map.1 hx
    exact H.chkEmb.mem_Rl_iff.2 (hA.1 y hy)
  refine isUB_of_isCompl hAR fun ℙ => exists_isCompl_of_witBP hAR fun τ hτ => ?_
  let i := H.chkEmb
  -- the iteration
  obtain ⟨P, hP⟩ := H.val_surjective ℙ.P
  obtain ⟨R, hR⟩ := H.val_surjective ℙ.R
  obtain ⟨T, rfl⟩ := H.val_surjective τ
  obtain ⟨N, hPN, hN'⟩ := exists_nclosed ℙ₀.P P
  have hN := hN' P hPN
  have hU : UP.{u} fun _ (c : Fin 3 → _) => IsPoset (c 0) (c 1) ∧ Coh (c 0) (c 1) (c 2) := by
    unfold Coh; prove_up
  obtain ⟨q₀, hq₀, h0⟩ := hU.exists_forced H ![P, R, T] (by
    change IsPoset (H.val P) (H.val R) ∧ Coh (H.val P) (H.val R) (H.val T)
    rw [hP, hR]; exact ⟨ℙ.isPoset, mem_nms.1 hτ⟩)
  have hp : IsPoset (itP ℙ₀ q₀ N P) (itR ℙ₀ q₀ N P R) :=
    (itF (H.mem_P hq₀) hN fun K hK => (h0 K hK).1).isPoset
  have h1 : ∀ K : Generic ℙ₀, q₀ ∈ K → Coh (K.val P) (K.val R) (K.val T) := fun K hK => (h0 K hK).2
  let Q := itP ℙ₀ q₀ N P
  let S := itR ℙ₀ q₀ N P R
  let σ := crT ℙ₀ q₀ N P T
  -- the witnesses in `M`
  obtain ⟨U₀, N₀, hU₀, hN₀, hdec⟩ := hA.exists_witBP hp σ
  let In : M → Prop := fun z => ∀ g, g ∈ spc Q S σ → z ∈ g → g ∈ U₀
  let D : M := lam omega fun k => sep Q fun z =>
    Avoid Q S σ (app N₀ k) z ∧ (In z ∨ ∀ g, g ∈ spc Q S σ → z ∈ g → g ∉ U₀)
  have hD : ∀ k, k ∈ (omega : M) → ∀ z, z ∈ app D k ↔ z ∈ Q ∧ Avoid Q S σ (app N₀ k) z ∧
      (In z ∨ ∀ g, g ∈ spc Q S σ → z ∈ g → g ∉ U₀) := fun k hk z => by
    simp only [D, In]
    rw [app_lam hk, mem_sep]
  have hDd : ∀ k, k ∈ (omega : M) → ∀ z, z ∈ Q → ∃ d, d ∈ app D k ∧ Le Q S d z := fun k hk z hz => by
    obtain ⟨r, hr, h2⟩ := hN₀ k hk z hz
    obtain ⟨r', hr', h3⟩ := exists_decide hp hU₀ hr.1
    have h4 : ∀ {g}, g ∈ spc Q S σ → r' ∈ g → r ∈ g := fun hg h => (mem_spc.1 hg).1.2.2.1 _ _ h hr'
    exact ⟨r', (hD k hk r').2 ⟨hr'.1, fun g hg hgr => h2 g hg (h4 hg hgr), h3⟩, hp.trans hr' hr⟩
  -- the witnesses in `M[H]`
  let I : M := sep Q In
  have hI : ∀ z, z ∈ I ↔ z ∈ Q ∧ In z := fun z => mem_sep (by simp only [In]; prove_def)
  let X := spc (H.val P) (H.val R) (H.val T)
  let U : H.Ext := sep X fun h => ∃ z, z ∈ i I ∧ z ∈ crFl H q₀ N P h
  let N₁ : H.Ext := lam omega fun k => sep X fun h => ∀ z, z ∈ app (i D) k → z ∉ crFl H q₀ N P h
  have hFl : ∀ {n : ℕ} {f : (Fin n → H.Ext) → H.Ext}, DT f → DT fun c => crFl H q₀ N P (f c) :=
    fun hf => by unfold crFl; prove_def
  have hU1 : ∀ h, h ∈ U ↔ h ∈ X ∧ ∃ z, z ∈ i I ∧ z ∈ crFl H q₀ N P h := fun h => mem_sep
  have hN1 : ∀ k, k ∈ (omega : H.Ext) → ∀ h, h ∈ app N₁ k ↔
      h ∈ X ∧ ∀ z, z ∈ app (i D) k → z ∉ crFl H q₀ N P h := fun k hk h => by
    simp only [N₁]
    rw [app_lam hk, mem_sep]
  rw [← hP, ← hR]
  refine ⟨U, N₁, mem_opn.2 ⟨fun h hh => ((hU1 h).1 hh).1, fun h hh => ?_⟩, fun k hk p hp' => ?_,
    fun h hh hhN => ?_⟩
  · obtain ⟨-, z, hz, hzF⟩ := (hU1 h).1 hh
    obtain ⟨q, s, rfl⟩ := exists_of_mem_crFl hzF
    obtain ⟨h2, h3, h4⟩ := mem_crFl.1 hzF
    exact ⟨_, h4, fun h' hh' h5 => (hU1 h').2 ⟨hh', _, hz, mem_crFl.2 ⟨h2, h3, h5⟩⟩⟩
  · obtain ⟨k, hk', rfl⟩ := i.exists_omega hk
    obtain ⟨q, s, ⟨h2, h3⟩, h4, h5⟩ := cr_it_dense H hN hq₀ (hDd k hk') hp'
    refine ⟨_, h5, fun h hh hsh hhN => ((hN1 _ hk h).1 hhN).2 (i (opair q s)) ?_ (mem_crFl.2 ⟨h3, h4, hsh⟩)⟩
    rw [← i.map_app]; exact i.mem_iff.2 h2
  · have h2 : ∀ k, k ∈ (omega : M) → ∃ z, z ∈ app D k ∧ i z ∈ crFl H q₀ N P h := fun k hk => by
      by_contra h3
      refine hhN _ (i.mem_omega_iff.2 hk) ((hN1 _ (i.mem_omega_iff.2 hk) h).2 ⟨hh, fun z hz hzF => ?_⟩)
      rw [← i.map_app] at hz
      obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hz
      exact h3 ⟨z, hz', hzF⟩
    have h3 : ∀ {g}, g ∈ spc Q S σ → (∀ k, k ∈ (omega : M) → ∃ z, z ∈ app D k ∧ z ∈ g ∧
        i z ∈ crFl H q₀ N P h) → (rdn σ g ∈ A ↔ g ∈ U₀) := fun {g} hg h4 => hdec g hg fun k hk => by
      obtain ⟨z, hz, hzg, -⟩ := h4 k hk
      exact ((hD k hk z).1 hz).2.1 g hg hzg
    constructor
    · intro h4
      obtain ⟨z₀, -, hz₀⟩ := h2 ∅ empty_mem_omega
      obtain ⟨g, hg, hgx, -, h5⟩ := cr_exists_ground_filter H hcl hN hq₀ hp h1 hh h2 hz₀
      rw [← hgx, i.mem_iff, h3 hg h5] at h4
      obtain ⟨z, hz, hzg, hzF⟩ := h5 ∅ empty_mem_omega
      obtain ⟨h6, -, h7⟩ := (hD _ empty_mem_omega z).1 hz
      exact (hU1 h).2 ⟨hh, i z, i.mem_iff.2 ((hI z).2 ⟨h6, h7.resolve_right fun h7 => h7 g hg hzg h4⟩), hzF⟩
    · intro h4
      obtain ⟨-, z, hz, hzF⟩ := (hU1 h).1 h4
      obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hz
      obtain ⟨g, hg, hgx, hzg, h5⟩ := cr_exists_ground_filter H hcl hN hq₀ hp h1 hh h2 hzF
      rw [← hgx, i.mem_iff, h3 hg h5]
      exact ((hI z).1 hz').2 g hg hzg

end Woodin2019
