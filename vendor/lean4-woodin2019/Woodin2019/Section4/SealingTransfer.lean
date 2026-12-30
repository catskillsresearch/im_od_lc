module

public import SetModel.UniversallyBaire.MartinSolovay
public import SetModel.UniversallyBaire.Agreement
public import SetModel.StationaryTower.HullPair
public import Woodin2019.Section4.SealingUniform

/-!
# Elementary embeddings and countably complete sequences of measures (Section 4)

Let `e : A → B` be an elementary embedding of models of ZFC, let `A[G]` and `B[K]` be generic
extensions, and suppose that both are contained in a model `W` in which `e` is given on each set of `A`
by a function, that `A[G]` contains the functions of `W` from `ω` to a set of `A`, and `B[K]` those to a
set of `B` (`Se_Lift`). The embedding `e` need not extend to `A[G]`.

Let `ν ∈ A[G]` be a sequence of ultrafilters of `A` on `V_κ` that are closed under intersections of
families that are indexed by elements of `V_κ`, where the forcing notion of `G` is in `V_κ`, and that of
`K` is in `e(T)` for some `T ∈ V_κ`. Then `ν` is countably complete in `A[G]` if and only if `e ∘ ν` is
countably complete in `B[K]` (`Se_Lift.cc_iff`). In one direction the rank functions of a sequence of
sets without a thread agree on large sets with functions of `A`. In the other direction the sets of
`se_exists_goodAll` detect in both extensions that a sequence is not countably complete.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {A B W : Type u} [L.Structure A] [L.Structure B] [L.Structure W]

section Cover

variable [IsZFC A] {κ : A} {ℙ : ForcingNotion A}

/-- A sequence of `A[G]` of elements of a set of `A` is the composition of a function of `A` on a set
`I ∈ V_κ` and a sequence of elements of `I`. -/
theorem _root_.SetModel.Generic.se_exists_cover (G : Generic ℙ) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hP : ℙ.P ∈ Vs κ) {C : A} {ν : G.Ext} (hν : IsFunc ν omega (G.chkEmb C)) :
    ∃ I S x, I ∈ Vs κ ∧ (∀ i, i ∈ I → app S i ∈ C) ∧ IsFunc x omega (G.chkEmb I) ∧
      ∀ n, n ∈ (omega : G.Ext) → app ν n = app (G.chkEmb S) (app x n) := by
  let i := G.chkEmb
  obtain ⟨Q, hQ, hQ1, -⟩ := G.exists_decides ν
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → A) → A},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨U₀, hU₀, -⟩ := i.mem_map.1 (hν.app_mem empty_mem_omega)
  obtain ⟨S, -, hS⟩ := exists_fn (R := fun w U => U ∈ C ∧
      ((∃ U, U ∈ C ∧ Q (psnd w) (pfst w) U) → Q (psnd w) (pfst w) U)) (prod omega ℙ.P) fun w _ => by
    by_cases h : ∃ U, U ∈ C ∧ Q (psnd w) (pfst w) U
    · obtain ⟨U, h1, h2⟩ := h; exact ⟨U, h1, fun _ => h2⟩
    · exact ⟨U₀, hU₀, fun h' => (h h').elim⟩
  obtain ⟨x, hx, hx'⟩ := exists_fn (R := fun n w => w ∈ i (prod omega ℙ.P) ∧ app ν n = app (i S) w)
      (omega : G.Ext) fun n hn => by
    obtain ⟨m, hm, rfl⟩ := i.exists_omega hn
    obtain ⟨U, hU, h1⟩ := i.mem_map.1 (hν.app_mem hn)
    obtain ⟨p, hp, h2⟩ := (hQ1 m U).2 h1
    have hw : opair m p ∈ prod omega ℙ.P := opair_mem_prod.2 ⟨hm, G.mem_P hp⟩
    have h3 := (hS _ hw).2 (by rw [pfst_opair, psnd_opair]; exact ⟨U, hU, h2⟩)
    rw [pfst_opair, psnd_opair] at h3
    exact ⟨i (opair m p), i.mem_iff.2 hw, by rw [(hQ1 m _).1 ⟨p, hp, h3⟩, i.map_app]⟩
  exact ⟨_, S, x, prod_mem_Vs hκ (ord_mem_Vs hκ hω) hP, fun w hw => (hS w hw).1,
    hx.isFunc fun n hn => (hx' n hn).1, fun n hn => (hx' n hn).2⟩

/-- **Ranks for a sequence without a thread.** If `ν` is not countably complete in `A[G]`, then there
are `Z(n) ∈ ν(n)` and functions `φ(n)` of `A` on `Z(n)` with ordinal values such that
`φ(n + 1)(u) ∈ φ(n)(u ↾ n)`. -/
theorem _root_.SetModel.Generic.se_exists_ranks (G : Generic ℙ) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hP : ℙ.P ∈ Vs κ) {ν : G.Ext} (hν : IsFunc ν omega (G.chkEmb (cms κ (Vs κ)))) (hcc : ¬ CC ν) :
    ∃ (C : A) (z : G.Ext), IsFunc z omega (G.chkEmb C) ∧ ∀ n, n ∈ (omega : A) →
      ∃ φ Z φ' Z', opair φ Z ∈ C ∧ app z (G.chkEmb n) = G.chkEmb (opair φ Z) ∧ opair φ' Z' ∈ C ∧
        app z (G.chkEmb (succ n)) = G.chkEmb (opair φ' Z') ∧
        G.chkEmb Z ∈ app ν (G.chkEmb n) ∧
        ∀ u, u ∈ Z' → IsFn u (succ n) → rst u n ∈ Z → app φ' u ∈ app φ (rst u n) := by
  let i := G.chkEmb
  have hYt := isTrans_Vs hκ.1
  obtain ⟨μ, hμc, hμm⟩ := exists_hartogs (Vs κ)
  have hμ : SmallCard μ :=
      smallCard_hartogs (A := Vs κ) (leC_of_subset fun n hn => ord_mem_Vs hκ (hκ.1.trans hn hω))
        (leC_of_subset fun z hz => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz; exact opair_mem_Vs hκ ha hb) hμc.1 hμm
  have hκμ : SizeLt (Vs κ) μ := by
    obtain ⟨β, hβ, h1, h2⟩ := exists_card (Vs κ)
    exact ⟨β, (hμm β).2 ⟨hβ.1, h2⟩, h1⟩
  have hPμ : SizeLt ℙ.P μ := SmallCard.subset (hYt _ hP) hκμ
  have hcc' := hcc
  unfold CC at hcc'
  push Not at hcc'
  obtain ⟨b, hb, hb'⟩ := hcc'
  have hself : ∀ k, k ∈ (omega : G.Ext) → i (Vs κ) ∈ app ν k := fun k hk => by
    obtain ⟨U, hU, h1⟩ := i.mem_map.1 (hν.app_mem hk)
    rw [h1]
    exact i.mem_iff.2 ((mem_cms.1 hU).self_mem (ord_mem_Vs hκ (hκ.1.trans empty_mem_omega hω)))
  -- the only admitted sequence is the identity
  let x : G.Ext := lam omega fun n => n
  have hx : IsFunc x omega omega := (isFn_lam _).isFunc fun n hn => by
    rw [show app x n = _ from app_lam hn]; exact hn
  have hx1 : ∀ n, n ∈ (omega : G.Ext) → app x n = n := fun n hn => app_lam hn
  let E : G.Ext := repl omega fun n => opair n (rst x n)
  have hE : ∀ w, w ∈ E ↔ ∃ n, n ∈ (omega : G.Ext) ∧ w = opair n (rst x n) := fun w => mem_repl
  have hsn : ∀ n, n ∈ (omega : G.Ext) → IsFunc (rst x (succ n)) (succ n) omega := fun n hn =>
    hx.rst (mem_omega_subset (succ_mem_omega hn))
  have hsa : ∀ n k, n ∈ (omega : G.Ext) → k ∈ succ n → app (rst x (succ n)) k = k :=
    fun n k hn hk => by
      rw [hx.app_rst (mem_omega_subset (succ_mem_omega hn)) hk,
        hx1 k (mem_omega_subset (succ_mem_omega hn) k hk)]
  have hself' : ∀ n : G.Ext, n ∈ succ n := fun n => mem_succ.2 (.inr rfl)
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun s Z => ∀ n, n ∈ (omega : G.Ext) → IsFunc s (succ n) omega →
      (app s n = n → Z = app b n) ∧ (app s n ≠ n → Z = i (Vs κ))) (fins (prod omega omega))
      fun s _ => by
    by_cases h : ∃ n, n ∈ (omega : G.Ext) ∧ IsFunc s (succ n) omega
    · obtain ⟨n, hn, hs⟩ := h
      have huniq : ∀ n', IsFunc s (succ n') omega → n' = n := fun n' hs' =>
        succ_inj (hs'.dom_eq.symm.trans hs.dom_eq)
      by_cases h1 : app s n = n
      · exact ⟨app b n, fun n' _ hs' => by
          rw [huniq n' hs']; exact ⟨fun _ => rfl, fun h => (h h1).elim⟩⟩
      · exact ⟨i (Vs κ), fun n' _ hs' => by
          rw [huniq n' hs']; exact ⟨fun h => (h1 h).elim, fun _ => rfl⟩⟩
    · exact ⟨∅, fun n hn hs => (h ⟨n, hn, hs⟩).elim⟩
  have hB1 : ∀ n s, n ∈ (omega : G.Ext) → IsFunc s (succ n) omega → app B s ∈ app ν (app s n) :=
      fun n s hn hs => by
    obtain ⟨h1, h2⟩ := hB s (hs.mem_fins_omega hn) n hn hs
    by_cases h : app s n = n
    · rw [h1 h, h]; exact hb n hn
    · rw [h2 h]; exact hself _ (hs.app_mem (hself' n))
  have hB2 : ∀ n, n ∈ (omega : G.Ext) → app B (rst x (succ n)) = app b n := fun n hn =>
    (hB _ ((hsn n hn).mem_fins_omega hn) n hn (hsn n hn)).1 (hsa n n hn (hself' n))
  obtain ⟨c, hc⟩ := exists_ranks_stepR (E := E) (x := x) (B := B) (i.isTrans_iff.2 hYt)
      fun e he heE ht => by
    refine hb' (ht.congr fun n hn => ?_)
    have h1 : rst e (succ n) = rst x (succ n) :=
      (he.rst (mem_omega_subset (succ_mem_omega hn))).isFn.ext (hsn n hn).isFn fun k hk => by
        have hk' := mem_omega_subset (succ_mem_omega hn) k hk
        obtain ⟨m, hm, h2⟩ := (hE _).1 (heE k hk')
        obtain ⟨h3, h4⟩ := opair_inj.1 h2
        have h5 : k = m := (hx.rst (mem_omega_subset hk')).dom_eq.symm.trans
          ((congrArg dom h4).trans (hx.rst (mem_omega_subset hm)).dom_eq)
        rw [he.app_rst (mem_omega_subset (succ_mem_omega hn)) hk, hsa n k hn hk, h3, h5]
    rw [app_lam hn, h1, hB2 n hn]
    exact Subset.refl _
  -- the functions of the ground model
  obtain ⟨z, hz, hz'⟩ := exists_fn (R := fun n w => w ∈ i (prod (funcs (Vs κ) (succ μ)) (power (Vs κ))) ∧
      (∀ u, u ∈ psnd w → app (pfst w) u = rk (app c (opair (rst x (succ n)) u))) ∧
      psnd w ∈ app ν n ∧ psnd w ⊆ app b n) (omega : G.Ext) fun n hn => by
    obtain ⟨φ, Z, h1, h2, -, h4, -, h6⟩ :=
      G.exists_rank_functions hκ hω hP hμ hκμ hPμ hν hB1 hc ((hsn n hn).mem_fins_omega hn)
    obtain ⟨h7, h8⟩ := h6 n hn (hsn n hn)
    rw [hsa n n hn (hself' n)] at h7
    rw [hB2 n hn] at h8
    refine ⟨i (opair φ Z), i.mem_iff.2 (opair_mem_prod.2 ⟨h1, mem_power.2 h2⟩), ?_⟩
    rw [i.map_opair, pfst_opair, psnd_opair]
    refine ⟨i.forall_mem.2 fun u hu => ?_, h7, h8⟩
    rw [← i.map_app]; exact h4 u hu
  refine ⟨_, z, hz.isFunc fun n hn => (hz' n hn).1, fun n hn => ?_⟩
  have hn' := i.mem_omega_iff.2 hn
  have hsn' := i.mem_omega_iff.2 (succ_mem_omega hn)
  obtain ⟨h1, h2, h3, h4⟩ := hz' _ hn'
  obtain ⟨h5, h6, -, h8⟩ := hz' _ hsn'
  obtain ⟨w, hw, hwz⟩ := i.mem_map.1 h1
  obtain ⟨w', hw', hwz'⟩ := i.mem_map.1 h5
  obtain ⟨φ, Z, hφ, hZ, rfl⟩ := mem_prod.1 hw
  obtain ⟨φ', Z', hφ', hZ', rfl⟩ := mem_prod.1 hw'
  rw [hwz, i.map_opair, psnd_opair] at h2 h3 h4
  rw [pfst_opair] at h2
  rw [hwz', i.map_opair, psnd_opair] at h6 h8
  rw [pfst_opair] at h6
  refine ⟨φ, Z, φ', Z', hw, hwz, hw', hwz', h3, fun u hu huf hur => ?_⟩
  have h9 := h6 _ (i.mem_iff.2 hu)
  have h10 := h2 _ (i.mem_iff.2 hur)
  rw [← i.map_app] at h9 h10
  rw [← i.mem_iff, h9, h10]
  have huf' : IsFn (i u) (succ (i n)) := by rw [← i.map_succ]; exact i.isFn_iff.2 huf
  have hs1 := hsn _ hn'
  have hs2 := hsn _ hsn'
  rw [i.map_succ] at hs2 h8 ⊢
  refine rk_mem ((hc _ (opair_mem_prod.2 ⟨hs1.mem_fins_omega hn',
    i.mem_iff.2 (mem_power.1 hZ _ hur)⟩) _).2 ⟨_, opair_mem_prod.2
      ⟨hs2.mem_fins_omega (succ_mem_omega hn'), i.mem_iff.2 (mem_power.1 hZ' _ hu)⟩, ?_, rfl⟩)
  unfold StepR
  rw [pfst_opair, pfst_opair, psnd_opair, psnd_opair]
  have h11 : i (rst u n) = rst (i u) (i n) := i.map_rst _ _
  refine ⟨i n, hn', hs1, hs2, (rst_rst fun k hk => mem_succ.2 (.inl hk)).symm, fun l hl => ?_, ?_, huf',
    h11, ?_, ?_⟩
  · have hsn'' := succ_mem_omega hn'
    rw [hsa _ l hsn'' hl]
    exact (hE _).2 ⟨l, mem_omega_subset (succ_mem_omega hsn'') l hl, rfl⟩
  · rw [h11]; exact huf'.rst fun k hk => mem_succ.2 (.inl hk)
  · rw [hB2 _ hn']; exact h4 _ (i.mem_iff.2 hur)
  · rw [hB2 _ (succ_mem_omega hn')]; exact h8 _ (i.mem_iff.2 hu)

end Cover

section Elementary

variable [IsZF A] [IsZF B] (e : A ↪ₑ[L] B)

theorem se_mem {x y : A} : e x ∈ e y ↔ x ∈ y :=
  UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) e ![x, y]

theorem se_omega : e omega = omega :=
  UT.map_eq (f := fun _ _ => omega) (by prove_up) e ![]

theorem se_succ (x : A) : e (succ x) = succ (e x) :=
  UT.map_eq (f := fun _ c => succ (c 0)) (by prove_up) e ![x]

theorem se_opair (x y : A) : e (opair x y) = opair (e x) (e y) :=
  UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) e ![x, y]

theorem se_app (x y : A) : e (app x y) = app (e x) (e y) :=
  UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) e ![x, y]

theorem se_Vs (x : A) : e (Vs x) = Vs (e x) :=
  UT.map_eq (f := fun _ c => Vs (c 0)) (by prove_up) e ![x]

theorem se_isFn {x y : A} : IsFn (e x) (e y) ↔ IsFn x y :=
  UP.map_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) e ![x, y]

end Elementary

section Lift

variable [IsZFC A] [IsZFC B] [IsZF W] {ℙ : ForcingNotion A} {𝕎 : ForcingNotion B}

/-- The extensions `A[G]` and `B[K]` are contained in `W` by `d` and `f`; the functions of `W` from `ω`
to a set of `A` belong to `A[G]`, those to a set of `B` belong to `B[K]`; the embedding `e` is the
identity on `ω`, and on each set of `A` it is given by a function of `W`. -/
structure Se_Lift (e : A ↪ₑ[L] B) (G : Generic ℙ) (K : Generic 𝕎) (d : EndEmb G.Ext W)
    (f : EndEmb K.Ext W) : Prop where
  seqL : ∀ (a : A) (u : W), IsFunc u omega (d (G.chkEmb a)) → ∃ x, u = d x
  seqR : ∀ (b : B) (u : W), IsFunc u omega (f (K.chkEmb b)) → ∃ y, u = f y
  nat : ∀ n, n ∈ (omega : A) → f (K.chkEmb (e n)) = d (G.chkEmb n)
  fn : ∀ a : A, ∃ D : W, ∀ z, z ∈ a → app D (d (G.chkEmb z)) = f (K.chkEmb (e z))

namespace Se_Lift

variable {e : A ↪ₑ[L] B} {G : Generic ℙ} {K : Generic 𝕎} {d : EndEmb G.Ext W} {f : EndEmb K.Ext W}
  (h : Se_Lift e G K d f)

include h

theorem exists_nat {k : K.Ext} (hk : k ∈ (omega : K.Ext)) :
    ∃ n, n ∈ (omega : A) ∧ k = K.chkEmb (e n) := by
  obtain ⟨m, hm, h1⟩ := d.exists_omega (f.mem_omega_iff.2 hk)
  obtain ⟨n, hn, rfl⟩ := G.chkEmb.exists_omega hm
  exact ⟨n, hn, f.inj (h1.trans (h.nat n hn).symm)⟩

/-- The image of a sequence of `A[G]` of elements of a set of `A`. -/
theorem exists_image {a : A} {x : G.Ext} (hx : IsFunc x omega (G.chkEmb a)) :
    ∃ x' : K.Ext, IsFunc x' omega (K.chkEmb (e a)) ∧ ∀ n z, n ∈ (omega : A) → z ∈ a →
      app x (G.chkEmb n) = G.chkEmb z → app x' (K.chkEmb (e n)) = K.chkEmb (e z) := by
  obtain ⟨D, hD⟩ := h.fn a
  let u : W := lam omega fun n => app D (app (d x) n)
  have hu : ∀ n z, n ∈ (omega : A) → z ∈ a → app x (G.chkEmb n) = G.chkEmb z →
      app u (d (G.chkEmb n)) = f (K.chkEmb (e z)) := fun n z hn hz h1 => by
    rw [show app u _ = _ from app_lam (d.mem_omega_iff.2 (G.chkEmb.mem_omega_iff.2 hn)), ← d.map_app,
      h1, hD z hz]
  have hu' : IsFunc u omega (f (K.chkEmb (e a))) := (isFn_lam _).isFunc fun k hk => by
    obtain ⟨m, hm, rfl⟩ := d.exists_omega hk
    obtain ⟨n, hn, rfl⟩ := G.chkEmb.exists_omega hm
    obtain ⟨z, hz, h1⟩ := G.chkEmb.mem_map.1 (hx.app_mem hm)
    exact (hu n z hn hz h1) ▸ f.mem_iff.2 (K.chkEmb.mem_iff.2 ((se_mem e).2 hz))
  obtain ⟨x', hx'⟩ := h.seqR _ u hu'
  refine ⟨x', f.isFunc_iff.1 (by rw [f.map_omega, ← hx']; exact hu'), fun n z hn hz h1 => f.inj ?_⟩
  rw [f.map_app, ← hx', h.nat n hn, hu n z hn hz h1]

theorem not_cc {κ : A} (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) {ν : G.Ext} {ν' : K.Ext}
    (hν : IsFunc ν omega (G.chkEmb (cms κ (Vs κ))))
    (hν' : ∀ n U, n ∈ (omega : A) → U ∈ cms κ (Vs κ) → app ν (G.chkEmb n) = G.chkEmb U →
      app ν' (K.chkEmb (e n)) = K.chkEmb (e U)) (hcc : ¬ CC ν) : ¬ CC ν' := fun hcc' => by
  obtain ⟨C, z, hz, hzr⟩ := G.se_exists_ranks hκ hω hP hν hcc
  obtain ⟨z', -, hz'⟩ := h.exists_image hz
  have key : ∀ n, n ∈ (omega : A) → ∃ φ Z φ' Z',
      app z' (K.chkEmb (e n)) = opair (K.chkEmb (e φ)) (K.chkEmb (e Z)) ∧
      app z' (succ (K.chkEmb (e n))) = opair (K.chkEmb (e φ')) (K.chkEmb (e Z')) ∧
      K.chkEmb (e Z) ∈ app ν' (K.chkEmb (e n)) ∧
      ∀ u, u ∈ e Z' → IsFn u (succ (e n)) → rst u (e n) ∈ e Z →
        app (e φ') u ∈ app (e φ) (rst u (e n)) := fun n hn => by
    obtain ⟨φ, Z, φ', Z', h1, h2, h3, h4, h5, h6⟩ := hzr n hn
    refine ⟨φ, Z, φ', Z', ?_, ?_, ?_, ?_⟩
    · rw [hz' n _ hn h1 h2, se_opair, K.chkEmb.map_opair]
    · have h7 := hz' _ _ (succ_mem_omega hn) h3 h4
      rwa [se_opair, K.chkEmb.map_opair, se_succ, K.chkEmb.map_succ] at h7
    · obtain ⟨U, hU, h7⟩ := G.chkEmb.mem_map.1 (hν.app_mem (G.chkEmb.mem_omega_iff.2 hn))
      rw [hν' n U hn hU h7]
      rw [h7, G.chkEmb.mem_iff] at h5
      exact K.chkEmb.mem_iff.2 ((se_mem e).2 h5)
    · exact (UP.map_iff (P := fun _ c => ∀ u, u ∈ c 3 → IsFn u (succ (c 4)) → rst u (c 4) ∈ c 1 →
        app (c 2) u ∈ app (c 0) (rst u (c 4))) (by prove_up) e ![φ, Z, φ', Z', n]).2 h6
  obtain ⟨t, ht, m, hm, h1⟩ := hcc' (lam omega fun n => psnd (app z' n)) fun k hk => by
    obtain ⟨n, hn, rfl⟩ := h.exists_nat hk
    obtain ⟨φ, Z, φ', Z', h1, -, h3, -⟩ := key n hn
    rw [app_lam hk, h1, psnd_opair]; exact h3
  refine not_descending_from (F := fun n => app (pfst (app z' n)) (rst t n)) (by prove_def) hm
    fun k hk hmk => ?_
  have hsk := succ_mem_omega hk
  have h2 := h1 k hk hmk
  have h3 := h1 _ hsk fun y hy => mem_succ.2 (.inl (hmk y hy))
  rw [app_lam hk] at h2
  rw [app_lam hsk] at h3
  obtain ⟨n, hn, rfl⟩ := h.exists_nat hk
  obtain ⟨φ, Z, φ', Z', h4, h5, -, h6⟩ := key n hn
  rw [h4, psnd_opair] at h2
  rw [h5, psnd_opair] at h3
  obtain ⟨v, hv, hv'⟩ := K.chkEmb.mem_map.1 h2
  obtain ⟨u, hu, hu'⟩ := K.chkEmb.mem_map.1 h3
  have h7 : rst u (e n) = v := K.chkEmb.inj (by
    rw [K.chkEmb.map_rst, ← hu', ← hv', rst_rst fun y hy => mem_succ.2 (.inl hy)])
  have h8 : IsFn u (succ (e n)) := K.chkEmb.isFn_iff.1 (by
    rw [← hu', K.chkEmb.map_succ]; exact ht.rst (mem_omega_subset hsk))
  change app (pfst (app z' (succ _))) (rst t (succ _)) ∈ app (pfst (app z' _)) (rst t _)
  rw [h4, h5, pfst_opair, pfst_opair, hu', hv', ← K.chkEmb.map_app, ← K.chkEmb.map_app,
    K.chkEmb.mem_iff, ← h7]
  exact h6 u hu h8 (h7 ▸ hv)

/-- **Countable completeness and elementary embeddings.** -/
theorem cc_iff [Countable A] {κ T : A} (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ)
    (hT : T ∈ Vs κ) (hQ : opair 𝕎.P 𝕎.R ∈ e T) {ν : G.Ext} {ν' : K.Ext}
    (hν : IsFunc ν omega (G.chkEmb (cms κ (Vs κ))))
    (hν' : ∀ n U, n ∈ (omega : A) → U ∈ cms κ (Vs κ) → app ν (G.chkEmb n) = G.chkEmb U →
      app ν' (K.chkEmb (e n)) = K.chkEmb (e U)) : CC ν' ↔ CC ν := by
  refine ⟨fun h1 => by_contra fun h2 => h.not_cc hκ hω hP hν hν' h2 h1, fun hcc => ?_⟩
  by_contra hcc'
  obtain ⟨I, S, x, hI, hS, hx, hxν⟩ := G.se_exists_cover hκ hω hP hν
  obtain ⟨β, hβ, hβ'⟩ := se_exists_goodAll hκ hω hT hI hS
  -- the image of the sequence of indices
  obtain ⟨x', hx', hxx'⟩ := h.exists_image hx
  have hdat : ∀ n, n ∈ (omega : A) → ∃ a, a ∈ I ∧ app x' (K.chkEmb (e n)) = K.chkEmb (e a) ∧
      app ν (G.chkEmb n) = G.chkEmb (app S a) ∧
      app ν' (K.chkEmb (e n)) = K.chkEmb (app (e S) (e a)) := fun n hn => by
    have hn' := G.chkEmb.mem_omega_iff.2 hn
    obtain ⟨a, ha, h1⟩ := G.chkEmb.mem_map.1 (hx.app_mem hn')
    have h2 := hxν _ hn'
    rw [h1, ← G.chkEmb.map_app] at h2
    exact ⟨a, ha, hxx' n a hn ha h1, h2, by rw [hν' n _ hn (hS a ha) h2, se_app]⟩
  -- the property of the uniform sets in the second extension
  have hgood : Se_Good (K.chkEmb (e β)) (K.chkEmb (e S)) (K.chkEmb (e I)) := by
    have h1 := (se_uP_goodAll.map_iff e ![T, S, I, β]).2 hβ'
    obtain ⟨p, hp⟩ := K.exists_mem
    exact K.se_good_iff.2 ⟨p, hp, h1 𝕎.P 𝕎.R hQ 𝕎.isPoset p (K.mem_P hp)⟩
  refine hgood x' hx' (fun h1 => hcc' (h1.congr fun k hk => ?_)) ?_
  · obtain ⟨n, hn, rfl⟩ := h.exists_nat hk
    obtain ⟨a, -, h2, -, h3⟩ := hdat n hn
    rw [app_lam hk, h2, h3, K.chkEmb.map_app]
  -- a thread in the first extension gives a thread in the second one
  obtain ⟨t, ht, m, hm, h1⟩ := hcc (lam omega fun n => app (G.chkEmb β) (opair (app ν n) n))
      fun k hk => by
    obtain ⟨n, hn, rfl⟩ := G.chkEmb.exists_omega hk
    obtain ⟨a, ha, -, h2, -⟩ := hdat n hn
    rw [app_lam hk, h2, ← G.chkEmb.map_opair, ← G.chkEmb.map_app, G.chkEmb.mem_iff]
    exact hβ _ n (hS a ha) hn
  have hrst : ∀ n, n ∈ (omega : A) → m ⊆ G.chkEmb n → ∃ s, s ∈ Vs κ ∧ rst t (G.chkEmb n) = G.chkEmb s ∧
      ∀ a, app ν (G.chkEmb n) = G.chkEmb (app S a) → s ∈ app β (opair (app S a) n) := fun n hn hmn => by
    have hk := G.chkEmb.mem_omega_iff.2 hn
    have h2 := h1 _ hk hmn
    obtain ⟨a, ha, -, h3, -⟩ := hdat n hn
    rw [app_lam hk, h3, ← G.chkEmb.map_opair, ← G.chkEmb.map_app] at h2
    obtain ⟨s, hs, h4⟩ := G.chkEmb.mem_map.1 h2
    refine ⟨s, (mem_cms.1 (hS a ha)).sub _ (hβ _ n (hS a ha) hn) s hs, h4, fun a' h5 => ?_⟩
    rw [← G.chkEmb.inj (h3.symm.trans h5)]; exact hs
  have hVt := isTrans_Vs hκ.1
  have htf : IsFunc t omega (G.chkEmb (Vs κ)) := ht.isFunc fun k hk => by
    -- a large enough natural number
    obtain ⟨n, hn, hmn, hkn⟩ : ∃ n, n ∈ (omega : A) ∧ m ⊆ G.chkEmb n ∧ k ∈ G.chkEmb n := by
      have hm' := isOrd_of_mem_omega hm
      have hk' := isOrd_of_mem_omega hk
      rcases hm'.mem_or_subset hk' with h2 | h2
      · obtain ⟨n, hn, h3⟩ := G.chkEmb.exists_omega (succ_mem_omega hk)
        exact ⟨n, hn, h3 ▸ fun y hy => mem_succ.2 (.inl (hk'.trans hy h2)), h3 ▸ mem_succ.2 (.inr rfl)⟩
      · obtain ⟨n, hn, h3⟩ := G.chkEmb.exists_omega (succ_mem_omega hm)
        refine ⟨n, hn, h3 ▸ fun y hy => mem_succ.2 (.inl hy), h3 ▸ ?_⟩
        rcases (hk'.subset_iff hm').1 h2 with h4 | h4
        · exact mem_succ.2 (.inl h4)
        · exact mem_succ.2 (.inr h4)
    obtain ⟨s, hs, h2, -⟩ := hrst n hn hmn
    have hnω := mem_omega_subset (G.chkEmb.mem_omega_iff.2 hn)
    have h3 := (ht.rst hnω).opair_app_mem hkn
    rw [h2] at h3
    obtain ⟨w, hw, h4⟩ := G.chkEmb.mem_map.1 h3
    have h5 : opair k (app t k) ∈ G.chkEmb (Vs κ) := by
      rw [← ht.app_rst hnω hkn, h2, h4]
      exact G.chkEmb.mem_iff.2 (hVt _ hs _ hw)
    exact (G.chkEmb.isTrans_iff.2 hVt).snd_mem h5
  obtain ⟨t', ht', htt'⟩ := h.exists_image htf
  obtain ⟨m₀, hm₀, rfl⟩ := G.chkEmb.exists_omega hm
  refine ⟨t', ht'.isFn, K.chkEmb (e m₀), ?_, fun k hk hmk => ?_⟩
  · rw [← K.chkEmb.map_omega, K.chkEmb.mem_iff, ← se_omega e]; exact (se_mem e).2 hm₀
  obtain ⟨n, hn, rfl⟩ := h.exists_nat hk
  obtain ⟨a, ha, h2, h3, -⟩ := hdat n hn
  have hn' := G.chkEmb.mem_omega_iff.2 hn
  have hmn : G.chkEmb m₀ ⊆ G.chkEmb n := G.chkEmb.subset_iff.2
    ((UP.map_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) e ![m₀, n]).1 (K.chkEmb.subset_iff.1 hmk))
  obtain ⟨s, hs, h4, h5⟩ := hrst n hn hmn
  have hsf : IsFn s n := G.chkEmb.isFn_iff.1 (h4 ▸ ht.rst (mem_omega_subset hn'))
  have h6 : rst t' (K.chkEmb (e n)) = K.chkEmb (e s) :=
    (ht'.isFn.rst (mem_omega_subset hk)).ext (K.chkEmb.isFn_iff.2 ((se_isFn e).2 hsf)) fun l hl => by
      have hlω := mem_omega_subset hk l hl
      obtain ⟨l, hl', rfl⟩ := h.exists_nat hlω
      have hln : l ∈ n := (se_mem e).1 (K.chkEmb.mem_iff.1 hl)
      rw [ht'.isFn.app_rst (mem_omega_subset hk) hl, ← K.chkEmb.map_app, ← se_app]
      have h7 : app t (G.chkEmb l) = G.chkEmb (app s l) := by
        rw [G.chkEmb.map_app, ← h4, ht.app_rst (mem_omega_subset hn') (G.chkEmb.mem_iff.2 hln)]
      refine htt' l _ hl' ?_ h7
      have h8 := htf.app_mem (G.chkEmb.mem_omega_iff.2 hl')
      rwa [h7, G.chkEmb.mem_iff] at h8
  rw [app_lam hk, h2, h6, ← K.chkEmb.map_app, ← K.chkEmb.map_opair, ← K.chkEmb.map_app, ← se_app,
    ← se_opair, ← se_app, K.chkEmb.mem_iff, se_mem]
  exact h5 a h3

end Se_Lift

end Lift

end Woodin2019
