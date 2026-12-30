module

public import Woodin2019.Section6.BukovskyModelsSat

/-!
# The absoluteness of the existence of a countable model

Let `e : W → U` be the inclusion of a transitive model `W` in a model `U` of ZFC. Let `γ` be a countable ordinal of `W`
and `T` a set of sentences of `W` whose transitive closure is countable in `W`. If `T` has a countable model in `U`,
then `T` has a model in `W` (`EndEmb.bkMod_of_countable`). This is the absoluteness of `Σ¹₁` statements that the proof
of Theorem 6.5 uses: a node of the tree of attempts to build a model of `T` is a finite part of a function that
describes a model with a universe `D ⊆ ω`, and a branch in `U` gives a branch in `W`.

* `EndEmb.bk_exists_fn`: the argument with the tree, for functions `f : I → K` on a countable set `I` such that a
  relation `B` holds for all quadruples of elements of `f`.
* `bkIx k x v`: the pair `((k, x), v)`. The function that describes a model has the following values: at `(0, n)`,
  whether `n ∈ D`; at `(1, α)`, the element of `D` that interprets `c_α`; at `(2, (i, (x, y)))`, whether the relation
  with the symbol `i` holds for `x` and `y`; at `(3, (φ, s))`, whether `s` satisfies `φ`; at `(4, (φ, s))`, a false
  element of the false conjunction `φ`, or an element of `D` that witnesses the true formula `φ = ∃ χ`. The value `∅`
  means "yes".
* `BkCl γ T R`: the elements of the function, given by the predicate `R`, satisfy the clauses that define a model of
  `T`. Every clause concerns at most four elements (`bkCl_iff`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

/-! ### The tree of attempts -/

section Tree

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U]

theorem bk_exists_bound [IsZF W] {i j : W} (hi : i ∈ (omega : W)) (hj : j ∈ (omega : W)) :
    ∃ m, m ∈ (omega : W) ∧ i ⊆ m ∧ j ⊆ m := by
  rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hj) with h | h
  · exact ⟨j, hj, (isOrd_of_mem_omega hj).1 _ h, fun _ h => h⟩
  · exact ⟨i, hi, fun _ h => h, h⟩

variable [IsZFC W] [IsZF U] (e : EndEmb W U)

/-- **The tree of attempts.** Let `I` be a countable set of `W` and let `B` be a relation of `W`. If `U` has a function
`f : I → K` such that `B` holds for all quadruples of elements of `f`, then `W` has such a function. The nodes of the
tree are the finite sequences in `K` that describe a part of such a function along an enumeration of `I`. -/
theorem _root_.SetModel.EndEmb.bk_exists_fn {I K : W} (hI : I ≼ᶜ omega) (hIne : ∃ i, i ∈ I)
    {B : W → W → W → W → Prop} (hB : DP fun c : Fin 4 → W => B (c 0) (c 1) (c 2) (c 3)) {f : U}
    (hf : IsFunc f (e I) (e K)) (h : ∀ a b c d, e a ∈ f → e b ∈ f → e c ∈ f → e d ∈ f → B a b c d) :
    ∃ f', IsFunc f' I K ∧ ∀ a b c d, a ∈ f' → b ∈ f' → c ∈ f' → d ∈ f' → B a b c d := by
  have hB' : ∀ {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → W) → W}, DT f₁ → DT f₂ → DT f₃ → DT f₄ →
      DP fun c => B (f₁ c) (f₂ c) (f₃ c) (f₄ c) := fun h1 h2 h3 h4 =>
    hB.subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨g, hg, hgs⟩ := exists_surj hI hIne
  let Nd : W → Prop := fun u =>
    (∀ i j, i ∈ dom u → j ∈ dom u → app g i = app g j → app u i = app u j) ∧
    ∀ i j k l, i ∈ dom u → j ∈ dom u → k ∈ dom u → l ∈ dom u →
      B (opair (app g i) (app u i)) (opair (app g j) (app u j)) (opair (app g k) (app u k))
        (opair (app g l) (app u l))
  let Q : W → Prop := fun z => Nd (pfst z) ∧ dom (pfst z) = succ (dom (psnd z)) ∧
    psnd z = rst (pfst z) (dom (psnd z))
  have hQ : DP fun c : Fin 1 → W => Q (c 0) := by prove_def
  let r := sep (prod (FinSeq K) (FinSeq K)) Q
  have hr : ∀ {u' u : W}, opair u' u ∈ r ↔ (u' ∈ FinSeq K ∧ u ∈ FinSeq K) ∧ Nd u' ∧ dom u' = succ (dom u) ∧
      u = rst u' (dom u) := fun {u' u} => by
    rw [mem_sep (P := Q) hQ, opair_mem_prod]
    simp only [Q, pfst_opair, psnd_opair]
  -- the branch in `U`
  have hgU : ∀ {i}, i ∈ (omega : W) → app g i ∈ I := fun hi => hg.app_mem hi
  let x := lam omega fun n => app f (app (e g) n)
  have hxd : DT fun c : Fin 1 → U => app f (app (e g) (c 0)) := by prove_def
  have hxa : ∀ {i}, i ∈ (omega : W) → app x (e i) = app f (e (app g i)) := fun hi => by
    rw [app_lam (by rw [← e.map_omega]; exact e.mem_iff.2 hi) hxd, e.map_app]
  have hx : IsFunc x omega (e K) := (isFn_lam _ hxd).isFunc fun i hi => by
    obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
    rw [hxa hi']
    exact hf.app_mem (e.mem_iff.2 (hgU hi'))
  have hnode : ∀ n, n ∈ (omega : W) → ∃ u, u ∈ FinSeq K ∧ rst x (e n) = e u ∧ dom u = n ∧
      ∀ i, i ∈ n → e (app u i) = app f (e (app g i)) := fun n hn => by
    have hn' : e n ∈ (omega : U) := by rw [← e.map_omega]; exact e.mem_iff.2 hn
    have h1 := hx.rst (mem_omega_subset hn')
    have h2 : rst x (e n) ∈ e (FinSeq K) := by rw [e.map_FinSeq]; exact mem_FinSeq.2 ⟨_, hn', h1⟩
    obtain ⟨u, hu, h3⟩ := e.mem_map.1 h2
    refine ⟨u, hu, h3, e.inj (by rw [e.map_dom, ← h3, h1.dom_eq]), fun i hi => ?_⟩
    rw [e.map_app, ← h3, hx.app_rst (mem_omega_subset hn') (e.mem_iff.2 hi), hxa (mem_omega_subset hn i hi)]
  have hdesc : Desc (e r) := by
    refine ⟨lam omega (rst x), isFn_lam _, fun n hn' => ?_⟩
    obtain ⟨n, hn, rfl⟩ := e.exists_omega hn'
    rw [app_lam hn', app_lam (succ_mem_omega hn'), ← e.map_succ]
    obtain ⟨u, hu, h1, h2, h3⟩ := hnode n hn
    obtain ⟨u', hu', h1', h2', h3'⟩ := hnode _ (succ_mem_omega hn)
    rw [h1, h1', ← e.map_opair, e.mem_iff, hr, h2, h2']
    have h4 : ∀ {i}, i ∈ dom u' → e (opair (app g i) (app u' i)) ∈ f := fun {i} hi => by
      rw [h2'] at hi
      rw [e.map_opair, h3' i hi]
      exact hf.opair_app_mem (e.mem_iff.2 (hgU (mem_omega_subset (succ_mem_omega hn) i hi)))
    refine ⟨⟨hu', hu⟩, ⟨fun i j hi hj hij => e.inj ?_, fun i j k l hi hj hk hl => h _ _ _ _ (h4 hi) (h4 hj) (h4 hk)
      (h4 hl)⟩, rfl, e.inj ?_⟩
    · rw [h2'] at hi hj
      rw [h3' i hi, h3' j hj, hij]
    · rw [e.map_rst, ← h1, ← h1', rst_rst (e.subset_iff.2 fun z hz => mem_succ.2 (.inl hz))]
  -- the branch in `W`
  obtain ⟨c, hc, h1⟩ := e.desc_iff.1 hdesc
  have h2 : ∀ i, i ∈ (omega : W) → dom (app c i) ∈ (omega : W) ∧ IsFunc (app c i) (dom (app c i)) K ∧
      dom (app c (succ i)) = succ (dom (app c i)) ∧ app c i = rst (app c (succ i)) (dom (app c i)) := fun i hi => by
    obtain ⟨⟨h3, h4⟩, -, h5, h6⟩ := hr.1 (h1 i hi)
    exact ⟨(mem_FinSeq_dom h4).1, (mem_FinSeq_dom h4).2, h5, h6⟩
  obtain ⟨y, hy, hyr, hyd⟩ := exists_glue h2
  have hNd : ∀ m, m ∈ (omega : W) → ∃ u, Nd u ∧ m ⊆ dom u ∧ ∀ i, i ∈ m → app u i = app y i := fun m hm => by
    have hm' := succ_mem_omega hm
    refine ⟨app c (succ m), (hr.1 (h1 m hm)).2.1, fun z hz => hyd _ hm' z (mem_succ.2 (.inl hz)), fun i hi => ?_⟩
    rw [hyr _ hm']
    exact hy.app_rst (mem_omega_subset (h2 _ hm').1) (hyd _ hm' _ (mem_succ.2 (.inl hi)))
  have hyf : ∀ i j, i ∈ (omega : W) → j ∈ (omega : W) → app g i = app g j → app y i = app y j :=
    fun i j hi hj hij => by
    obtain ⟨m, hm, h3, h4⟩ := bk_exists_bound (succ_mem_omega hi) (succ_mem_omega hj)
    obtain ⟨u, h5, h6, h7⟩ := hNd m hm
    have hi' := h3 i (mem_succ.2 (.inr rfl))
    have hj' := h4 j (mem_succ.2 (.inr rfl))
    rw [← h7 i hi', ← h7 j hj']
    exact h5.1 i j (h6 _ hi') (h6 _ hj') hij
  let F : W → W := fun i => opair (app g i) (app y i)
  have hF : DT fun c : Fin 1 → W => F (c 0) := by prove_def
  have hmem : ∀ {z}, z ∈ repl omega F ↔ ∃ i, i ∈ (omega : W) ∧ z = opair (app g i) (app y i) := mem_repl hF
  refine ⟨repl omega F, ⟨fun z hz => ?_, fun a ha => ?_⟩, fun a b c d ha hb hc hd => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hmem.1 hz
    exact opair_mem_prod.2 ⟨hgU hi, hy.app_mem hi⟩
  · obtain ⟨i, hi, rfl⟩ := hgs a ha
    refine ⟨app y i, hmem.2 ⟨i, hi, rfl⟩, fun b hb => ?_⟩
    obtain ⟨j, hj, h3⟩ := hmem.1 hb
    obtain ⟨h4, rfl⟩ := opair_inj.1 h3
    exact hyf j i hj hi h4.symm
  · obtain ⟨i, hi, rfl⟩ := hmem.1 ha
    obtain ⟨j, hj, rfl⟩ := hmem.1 hb
    obtain ⟨k, hk, rfl⟩ := hmem.1 hc
    obtain ⟨l, hl, rfl⟩ := hmem.1 hd
    obtain ⟨m₁, hm₁, h3, h4⟩ := bk_exists_bound (succ_mem_omega hi) (succ_mem_omega hj)
    obtain ⟨m₂, hm₂, h5, h6⟩ := bk_exists_bound (succ_mem_omega hk) (succ_mem_omega hl)
    obtain ⟨m, hm, h7, h8⟩ := bk_exists_bound hm₁ hm₂
    obtain ⟨u, hu, hu1, hu2⟩ := hNd m hm
    have hs : ∀ z : W, z ∈ succ z := fun z => mem_succ.2 (.inr rfl)
    have hi' := h7 _ (h3 i (hs i))
    have hj' := h7 _ (h4 j (hs j))
    have hk' := h8 _ (h5 k (hs k))
    have hl' := h8 _ (h6 l (hs l))
    have := hu.2 i j k l (hu1 _ hi') (hu1 _ hj') (hu1 _ hk') (hu1 _ hl')
    rwa [hu2 i hi', hu2 j hj', hu2 k hk', hu2 l hl'] at this

end Tree

/-! ### The clauses -/

section Clauses

variable {V : Type u} [L.Structure V] {n : ℕ} [IsZF V]

/-- The pair of the index `(k, x)` and the value `v`. -/
noncomputable def bkIx (k : ℕ) (x v : V) : V := opair (opair (num k) x) v

@[defn] protected theorem DT.bkIx {k : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => bkIx k (f c) (g c) := by unfold bkIx; prove_def

/-- The set of the indices `(k, x)`. -/
noncomputable def bkIn (γ T : V) : V :=
  prod omega (((omega ∪ γ) ∪ prod omega (prod omega omega)) ∪ prod (tc T) (FinSeq omega))

/-- The number `x` is the value of the term `t` for the assignment `s` and the values of the constants in `R`. -/
def BkValR (γ : V) (R : V → Prop) (s t x : V) : Prop :=
  (∃ α, α ∈ γ ∧ t = bkCst α ∧ R (bkIx 1 α x)) ∨ ∃ k, t = bkVar k ∧ opair k x ∈ s

/-- The elements of a function that are given by the predicate `R` satisfy the clauses that define a model of `T` with a
universe `D ⊆ ω`. -/
@[mk_iff bkCl_conj]
structure BkCl (γ T : V) (R : V → Prop) : Prop where
  thy : ∀ φ v, φ ∈ T → R (bkIx 3 (opair φ ∅) v) → v = ∅
  cst : ∀ α x, α ∈ γ → R (bkIx 1 α x) → x ∈ (omega : V)
  cst_mem : ∀ α x v, α ∈ γ → R (bkIx 1 α x) → R (bkIx 0 x v) → v = ∅
  eq : ∀ x y v, R (bkIx 0 x ∅) → R (bkIx 0 y ∅) → R (bkIx 2 (opair (num 2) (opair x y)) v) → (v = ∅ ↔ x = y)
  atom : ∀ φ i t u s x y v w, BkAtom φ i t u → s ∈ FinSeq (omega : V) → x ∈ (omega : V) → y ∈ (omega : V) →
    BkValR γ R s t x → BkValR γ R s u y → R (bkIx 2 (opair i (opair x y)) v) → R (bkIx 3 (opair φ s) w) →
    (w = ∅ ↔ v = ∅)
  neg : ∀ φ s v w, s ∈ FinSeq (omega : V) → R (bkIx 3 (opair (fNeg φ) s) v) → R (bkIx 3 (opair φ s) w) →
    (v = ∅ ↔ w ≠ ∅)
  conj : ∀ Φ φ s w, s ∈ FinSeq (omega : V) → φ ∈ Φ → R (bkIx 3 (opair (fConj Φ) s) ∅) →
    R (bkIx 3 (opair φ s) w) → w = ∅
  conj_wit : ∀ Φ s v χ, s ∈ FinSeq (omega : V) → fConj Φ ∈ tc T → R (bkIx 3 (opair (fConj Φ) s) v) → v ≠ ∅ →
    R (bkIx 4 (opair (fConj Φ) s) χ) → χ ∈ Φ
  conj_false : ∀ Φ s v χ w, s ∈ FinSeq (omega : V) → fConj Φ ∈ tc T → R (bkIx 3 (opair (fConj Φ) s) v) → v ≠ ∅ →
    R (bkIx 4 (opair (fConj Φ) s) χ) → R (bkIx 3 (opair χ s) w) → w ≠ ∅
  ex : ∀ φ s x v w, s ∈ FinSeq (omega : V) → R (bkIx 3 (opair (fEx φ) s) v) → v ≠ ∅ → R (bkIx 0 x ∅) →
    R (bkIx 3 (opair φ (snoc s x)) w) → w ≠ ∅
  ex_wit : ∀ φ s x, s ∈ FinSeq (omega : V) → fEx φ ∈ tc T → R (bkIx 3 (opair (fEx φ) s) ∅) →
    R (bkIx 4 (opair (fEx φ) s) x) → x ∈ (omega : V)
  ex_mem : ∀ φ s x v, s ∈ FinSeq (omega : V) → fEx φ ∈ tc T → R (bkIx 3 (opair (fEx φ) s) ∅) →
    R (bkIx 4 (opair (fEx φ) s) x) → R (bkIx 0 x v) → v = ∅
  ex_true : ∀ φ s x w, s ∈ FinSeq (omega : V) → fEx φ ∈ tc T → R (bkIx 3 (opair (fEx φ) s) ∅) →
    R (bkIx 4 (opair (fEx φ) s) x) → R (bkIx 3 (opair φ (snoc s x)) w) → w = ∅

variable {γ T : V} {R R' : V → Prop}

theorem BkValR.mono {s t x : V} (h : BkValR γ R s t x) (hR : ∀ z, R z → R' z) : BkValR γ R' s t x :=
  h.imp_left fun ⟨α, h1, h2, h3⟩ => ⟨α, h1, h2, hR _ h3⟩

theorem BkCl.anti (h : BkCl γ T R) (hR : ∀ z, R' z → R z) : BkCl γ T R' where
  thy φ v h1 h2 := h.thy φ v h1 (hR _ h2)
  cst α x h1 h2 := h.cst α x h1 (hR _ h2)
  cst_mem α x v h1 h2 h3 := h.cst_mem α x v h1 (hR _ h2) (hR _ h3)
  eq x y v h1 h2 h3 := h.eq x y v (hR _ h1) (hR _ h2) (hR _ h3)
  atom φ i t u s x y v w h1 h2 h3 h4 h5 h6 h7 h8 :=
    h.atom φ i t u s x y v w h1 h2 h3 h4 (h5.mono hR) (h6.mono hR) (hR _ h7) (hR _ h8)
  neg φ s v w h1 h2 h3 := h.neg φ s v w h1 (hR _ h2) (hR _ h3)
  conj Φ φ s w h1 h2 h3 h4 := h.conj Φ φ s w h1 h2 (hR _ h3) (hR _ h4)
  conj_wit Φ s v χ h1 h2 h3 h4 h5 := h.conj_wit Φ s v χ h1 h2 (hR _ h3) h4 (hR _ h5)
  conj_false Φ s v χ w h1 h2 h3 h4 h5 h6 := h.conj_false Φ s v χ w h1 h2 (hR _ h3) h4 (hR _ h5) (hR _ h6)
  ex φ s x v w h1 h2 h3 h4 h5 := h.ex φ s x v w h1 (hR _ h2) h3 (hR _ h4) (hR _ h5)
  ex_wit φ s x h1 h2 h3 h4 := h.ex_wit φ s x h1 h2 (hR _ h3) (hR _ h4)
  ex_mem φ s x v h1 h2 h3 h4 h5 := h.ex_mem φ s x v h1 h2 (hR _ h3) (hR _ h4) (hR _ h5)
  ex_true φ s x w h1 h2 h3 h4 h5 := h.ex_true φ s x w h1 h2 (hR _ h3) (hR _ h4) (hR _ h5)

/-- The predicate of the elements of `{a, b, c, d}`. -/
def BkOf (a b c d z : V) : Prop := z = a ∨ z = b ∨ z = c ∨ z = d

omit [IsZF V] in
@[defn] protected theorem DP.bkOf {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) : DP fun c => BkOf (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold BkOf; prove_def

/-- Every clause concerns at most four elements. -/
theorem bkCl_iff : BkCl γ T R ↔ ∀ a b c d, R a → R b → R c → R d → BkCl γ T (BkOf a b c d) := by
  refine ⟨fun h a b c d ha hb hc hd => h.anti fun z hz => ?_, fun h => ?_⟩
  · rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have k1 : ∀ a b c d : V, BkOf a b c d a := fun _ _ _ _ => .inl rfl
  have k2 : ∀ a b c d : V, BkOf a b c d b := fun _ _ _ _ => .inr (.inl rfl)
  have k3 : ∀ a b c d : V, BkOf a b c d c := fun _ _ _ _ => .inr (.inr (.inl rfl))
  have k4 : ∀ a b c d : V, BkOf a b c d d := fun _ _ _ _ => .inr (.inr (.inr rfl))
  have hval : ∀ {s t x d : V}, R d → BkValR γ R s t x → ∃ a, R a ∧
      ∀ R' : V → Prop, R' a → BkValR γ R' s t x := fun hd ht => by
    rcases ht with ⟨α, h1, h2, h3⟩ | ht
    · exact ⟨_, h3, fun R' h => .inl ⟨α, h1, h2, h⟩⟩
    · exact ⟨_, hd, fun R' _ => .inr ht⟩
  exact {
    thy := fun φ v h1 h2 => (h _ _ _ _ h2 h2 h2 h2).thy φ v h1 (k1 _ _ _ _)
    cst := fun α x h1 h2 => (h _ _ _ _ h2 h2 h2 h2).cst α x h1 (k1 _ _ _ _)
    cst_mem := fun α x v h1 h2 h3 => (h _ _ _ _ h2 h3 h2 h2).cst_mem α x v h1 (k1 _ _ _ _) (k2 _ _ _ _)
    eq := fun x y v h1 h2 h3 => (h _ _ _ _ h1 h2 h3 h1).eq x y v (k1 _ _ _ _) (k2 _ _ _ _) (k3 _ _ _ _)
    atom := fun φ i t u s x y v w h1 h2 h3 h4 h5 h6 h7 h8 => by
      obtain ⟨a, ha, ha'⟩ := hval h7 h5
      obtain ⟨b, hb, hb'⟩ := hval h7 h6
      exact (h _ _ _ _ ha hb h7 h8).atom φ i t u s x y v w h1 h2 h3 h4 (ha' _ (k1 _ _ _ _)) (hb' _ (k2 _ _ _ _))
        (k3 _ _ _ _) (k4 _ _ _ _)
    neg := fun φ s v w h1 h2 h3 => (h _ _ _ _ h2 h3 h2 h2).neg φ s v w h1 (k1 _ _ _ _) (k2 _ _ _ _)
    conj := fun Φ φ s w h1 h2 h3 h4 => (h _ _ _ _ h3 h4 h3 h3).conj Φ φ s w h1 h2 (k1 _ _ _ _) (k2 _ _ _ _)
    conj_wit := fun Φ s v χ h1 h2 h3 h4 h5 =>
      (h _ _ _ _ h3 h5 h3 h3).conj_wit Φ s v χ h1 h2 (k1 _ _ _ _) h4 (k2 _ _ _ _)
    conj_false := fun Φ s v χ w h1 h2 h3 h4 h5 h6 =>
      (h _ _ _ _ h3 h5 h6 h3).conj_false Φ s v χ w h1 h2 (k1 _ _ _ _) h4 (k2 _ _ _ _) (k3 _ _ _ _)
    ex := fun φ s x v w h1 h2 h3 h4 h5 =>
      (h _ _ _ _ h2 h4 h5 h2).ex φ s x v w h1 (k1 _ _ _ _) h3 (k2 _ _ _ _) (k3 _ _ _ _)
    ex_wit := fun φ s x h1 h2 h3 h4 => (h _ _ _ _ h3 h4 h3 h3).ex_wit φ s x h1 h2 (k1 _ _ _ _) (k2 _ _ _ _)
    ex_mem := fun φ s x v h1 h2 h3 h4 h5 =>
      (h _ _ _ _ h3 h4 h5 h3).ex_mem φ s x v h1 h2 (k1 _ _ _ _) (k2 _ _ _ _) (k3 _ _ _ _)
    ex_true := fun φ s x w h1 h2 h3 h4 h5 =>
      (h _ _ _ _ h3 h4 h5 h3).ex_true φ s x w h1 h2 (k1 _ _ _ _) (k2 _ _ _ _) (k3 _ _ _ _) }

theorem bkCl_definable (γ T : V) : DP fun c : Fin 4 → V => BkCl γ T (BkOf (c 0) (c 1) (c 2) (c 3)) := by
  simp only [bkCl_conj, BkValR]
  prove_def

/-! ### From the clauses to a model -/

theorem bkVal_unique {c s t x y M : V} (hc : IsFunc c γ M) (hs : s ∈ FinSeq M) (h : BkVal c s t x)
    (h' : BkVal c s t y) : x = y := by
  have key : ∀ {f a M : V}, IsFunc f a M → ∀ {i}, opair i x ∈ f → opair i y ∈ f → x = y :=
      fun {_ _ _} hf {_} h1 h2 => by
    have hi := (opair_mem_prod.1 (hf.1 _ h1)).1
    rw [(hf.opair_mem_iff hi).1 h1, (hf.opair_mem_iff hi).1 h2]
  rcases h with ⟨α, rfl, h⟩ | ⟨k, rfl, h⟩ <;> rcases h' with ⟨β, e, h'⟩ | ⟨l, e, h'⟩
  · obtain rfl := bkCst_inj.1 e; exact key hc h h'
  · exact (bkCst_ne_bkVar _ _ e).elim
  · exact (bkVar_ne_bkCst _ _ e).elim
  · obtain rfl := bkVar_inj.1 e; exact key (mem_FinSeq_dom hs).2 h h'

theorem BkStepForm.cases {X m φ : V} (h : BkStepForm γ X m φ) :
    (∃ i t u, BkTerm γ m t ∧ BkTerm γ m u ∧ BkAtom φ i t u) ∨ (∃ χ, opair m χ ∈ X ∧ φ = fNeg χ) ∨
    (∃ Φ, (Φ ≼ᶜ γ ∧ ∀ χ, χ ∈ Φ → opair m χ ∈ X) ∧ φ = fConj Φ) ∨ ∃ χ, opair (succ m) χ ∈ X ∧ φ = fEx χ := by
  rcases h with ⟨t, ht, e⟩ | ⟨t, u, ht, e⟩ | ⟨t, u, ht, e⟩ | h
  · exact .inl ⟨_, t, t, ht, ht, .inl ⟨rfl, e, rfl⟩⟩
  · exact .inl ⟨_, t, u, ht.1, ht.2, .inr (.inl ⟨rfl, e⟩)⟩
  · exact .inl ⟨_, t, u, ht.1, ht.2, .inr (.inr ⟨rfl, e⟩)⟩
  · exact .inr h

theorem BkAtom.mem_omega {φ i t u : V} (h : BkAtom φ i t u) : i ∈ (omega : V) := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact empty_mem_omega
  · exact succ_mem_omega empty_mem_omega
  · exact succ_mem_omega (succ_mem_omega empty_mem_omega)

/-- A function that satisfies the clauses describes a model of `T`. -/
theorem BkCl.bkMod {f K : V} (hγ : ∃ α, α ∈ γ) (hT : ∀ φ, φ ∈ T → BkForm γ ∅ φ) (hf : IsFunc f (bkIn γ T) K)
    (h : BkCl γ T fun z => z ∈ f) : BkMod γ T := by
  let J := ((omega ∪ γ) ∪ prod omega (prod omega omega)) ∪ prod (tc T) (FinSeq omega)
  have hJ0 : ∀ {x}, x ∈ (omega : V) → x ∈ J := fun h => mem_union.2 (.inl (mem_union.2 (.inl (mem_union.2 (.inl h)))))
  have hJ1 : ∀ {x}, x ∈ γ → x ∈ J := fun h => mem_union.2 (.inl (mem_union.2 (.inl (mem_union.2 (.inr h)))))
  have hJ2 : ∀ {i x y : V}, i ∈ (omega : V) → x ∈ (omega : V) → y ∈ (omega : V) → opair i (opair x y) ∈ J :=
    fun hi hx hy => mem_union.2 (.inl (mem_union.2 (.inr (opair_mem_prod.2 ⟨hi, opair_mem_prod.2 ⟨hx, hy⟩⟩))))
  have hJ3 : ∀ {φ s : V}, φ ∈ tc T → s ∈ FinSeq (omega : V) → opair φ s ∈ J := fun h1 h2 =>
    mem_union.2 (.inr (opair_mem_prod.2 ⟨h1, h2⟩))
  let F : ℕ → V → V := fun k x => app f (opair (num k) x)
  have hF : ∀ (k : ℕ) {x : V}, x ∈ J → bkIx k x (F k x) ∈ f := fun k x hx =>
    hf.opair_app_mem (opair_mem_prod.2 ⟨num_mem_omega k, hx⟩)
  have hFd : ∀ (k : ℕ) {n : ℕ} {g : (Fin n → V) → V}, DT g → DT fun c => F k (g c) := fun k _ _ hg => by
    prove_def
  let D := sep omega fun x => F 0 x = ∅
  have hD : ∀ {x}, x ∈ D ↔ x ∈ (omega : V) ∧ F 0 x = ∅ := fun {x} => mem_sep (P := fun x => F 0 x = ∅)
  have hDω : D ⊆ omega := fun x hx => (hD.1 hx).1
  have hDs : ∀ {s}, s ∈ FinSeq D → s ∈ FinSeq (omega : V) := fun hs => by
    obtain ⟨k, hk, h1⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨k, hk, h1.isFn.isFunc fun a ha => hDω _ (h1.app_mem ha)⟩
  let c := lam γ (F 1)
  have hc1 : ∀ {α}, α ∈ γ → F 1 α ∈ D := fun {α} hα => by
    have h1 := h.cst α _ hα (hF 1 (hJ1 hα))
    exact hD.2 ⟨h1, h.cst_mem α _ _ hα (hF 1 (hJ1 hα)) (hF 0 (hJ0 h1))⟩
  have hca : ∀ {α}, α ∈ γ → app c α = F 1 α := fun hα => app_lam hα (by prove_def)
  have hc : IsFunc c γ D := (isFn_lam _ (by prove_def)).isFunc fun α hα => by rw [hca hα]; exact hc1 hα
  let P := sep D fun x => F 2 (opair ∅ (opair x x)) = ∅
  let E := sep (prod D D) fun z => F 2 (opair (succ ∅) z) = ∅
  have hP : ∀ {x}, x ∈ P ↔ x ∈ D ∧ F 2 (opair ∅ (opair x x)) = ∅ := fun {x} =>
    mem_sep (P := fun x => F 2 (opair ∅ (opair x x)) = ∅)
  have hE : ∀ {z}, z ∈ E ↔ z ∈ prod D D ∧ F 2 (opair (succ ∅) z) = ∅ := fun {z} =>
    mem_sep (P := fun z => F 2 (opair (succ ∅) z) = ∅)
  have hstr : BkStr γ D c P E :=
    ⟨let ⟨α, hα⟩ := hγ; ⟨_, hc1 hα⟩, hc, fun x hx => (hP.1 hx).1, fun x hx => (hE.1 hx).1⟩
  have hterm : ∀ {s t}, s ∈ FinSeq D → BkTerm γ (dom s) t →
      ∃ x, x ∈ D ∧ BkVal c s t x ∧ BkValR γ (fun z => z ∈ f) s t x := fun {s t} hs ht => by
    rcases ht with ⟨α, hα, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨_, hc1 hα, .inl ⟨α, rfl, (hc.opair_mem_iff hα).2 (hca hα).symm⟩, .inl ⟨α, hα, rfl, hF 1 (hJ1 hα)⟩⟩
    · have h1 := (mem_FinSeq_dom hs).2
      have h2 := h1.opair_app_mem hk
      exact ⟨_, h1.app_mem hk, .inr ⟨k, rfl, h2⟩, .inr ⟨k, rfl, h2⟩⟩
  have hholds : ∀ {φ i t u s x y}, s ∈ FinSeq D → BkAtom φ i t u → BkVal c s t x → BkVal c s u y → x ∈ D → y ∈ D →
      (BkHolds P E i x y ↔ F 2 (opair i (opair x y)) = ∅) := fun {φ i t u s x y} hs ha hx hy hxD hyD => by
    rcases ha with ⟨rfl, -, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain rfl := bkVal_unique hc hs hx hy
      constructor
      · rintro (⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
        · exact (hP.1 h1).2
        all_goals exact (bk_succ_ne _ h1).elim
      · exact fun h1 => .inl ⟨rfl, hP.2 ⟨hxD, h1⟩⟩
    · constructor
      · rintro (⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩)
        · exact (succ_ne_empty _ h1).elim
        · exact (hE.1 h1).2
        · exact (bk_succ_ne _ (succ_inj h1)).elim
      · exact fun h1 => .inr (.inl ⟨rfl, hE.2 ⟨opair_mem_prod.2 ⟨hxD, hyD⟩, h1⟩⟩)
    · have h2 := h.eq x y _ (by rw [← (hD.1 hxD).2]; exact hF 0 (hJ0 (hDω _ hxD)))
        (by rw [← (hD.1 hyD).2]; exact hF 0 (hJ0 (hDω _ hyD)))
        (hF 2 (hJ2 (num_mem_omega 2) (hDω _ hxD) (hDω _ hyD)))
      refine Iff.trans ?_ h2.symm
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩)
        · exact (succ_ne_empty _ h1).elim
        · exact (succ_ne_empty _ (succ_inj h1)).elim
        · exact h1
      · exact fun h1 => .inr (.inr ⟨rfl, h1⟩)
  -- the function gives the truth in the model
  have key : ∀ φ, φ ∈ tc T → ∀ s, s ∈ FinSeq D → BkForm γ (dom s) φ →
      (F 3 (opair φ s) = ∅ ↔ s ∈ bkSat D c P E φ) := by
    refine tc_induction (P := fun φ => φ ∈ tc T → ∀ s, s ∈ FinSeq D → BkForm γ (dom s) φ →
      (F 3 (opair φ s) = ∅ ↔ s ∈ bkSat D c P E φ)) (fun φ ih hφ s hs hform => ?_)
    have hsω := hDs hs
    have hφ' := hF 3 (hJ3 hφ hsω)
    have hsub : ∀ {χ}, χ ∈ tc φ → χ ∈ tc T := fun h1 => tc_mono hφ _ h1
    obtain ⟨X, hX, hstep⟩ := hform.step
    clear hform
    rcases hstep.cases with ⟨i, t, u, ht, hu, ha⟩ | ⟨χ, hχ, rfl⟩ | ⟨Φ, hΦ, rfl⟩ | ⟨χ, hχ, rfl⟩
    · obtain ⟨x, hx, hx1, hx2⟩ := hterm hs ht
      obtain ⟨y, hy, hy1, hy2⟩ := hterm hs hu
      rw [h.atom φ i t u s x y _ _ ha hsω (hDω _ hx) (hDω _ hy) hx2 hy2
        (hF 2 (hJ2 ha.mem_omega (hDω _ hx) (hDω _ hy))) hφ', ← hholds hs ha hx1 hy1 hx hy, mem_bkSat_atom hs ha]
      constructor
      · exact fun h1 => ⟨x, y, hx1, hy1, h1⟩
      · rintro ⟨x', y', h1, h2, h3⟩
        rwa [bkVal_unique hc hs hx1 h1, bkVal_unique hc hs hy1 h2]
    · have h1 : χ ∈ tc (fNeg χ) := opair_mem_tc
      rw [h.neg χ s _ _ hsω hφ' (hF 3 (hJ3 (hsub h1) hsω)), mem_bkSat_neg hs]
      exact not_congr (ih χ h1 (hsub h1) s hs (hX _ _ hχ))
    · have h1 : ∀ χ, χ ∈ Φ → χ ∈ tc (fConj Φ) := fun χ hχ => tc_mono opair_mem_tc _ (subset_tc _ _ hχ)
      rw [mem_bkSat_conj hs]
      constructor
      · intro h2 χ hχ
        rw [h2] at hφ'
        exact (ih χ (h1 χ hχ) (hsub (h1 χ hχ)) s hs (hX _ _ (hΦ.2 χ hχ))).1
          (h.conj Φ χ s _ hsω hχ hφ' (hF 3 (hJ3 (hsub (h1 χ hχ)) hsω)))
      · intro h2
        by_contra hne
        have h3 := hF 4 (hJ3 hφ hsω)
        have h4 := h.conj_wit Φ s _ _ hsω hφ hφ' hne h3
        have h5 := h1 _ h4
        exact h.conj_false Φ s _ _ _ hsω hφ hφ' hne h3 (hF 3 (hJ3 (hsub h5) hsω))
          ((ih _ h5 (hsub h5) s hs (hX _ _ (hΦ.2 _ h4))).2 (h2 _ h4))
    · have h1 : χ ∈ tc (fEx χ) := opair_mem_tc
      have h2 : ∀ x, x ∈ D → (F 3 (opair χ (snoc s x)) = ∅ ↔ snoc s x ∈ bkSat D c P E χ) := fun x hx =>
        ih χ h1 (hsub h1) _ (snoc_mem_FinSeq hs hx) (by rw [dom_snoc hs hx]; exact hX _ _ hχ)
      have h2' : ∀ x, x ∈ D → bkIx 3 (opair χ (snoc s x)) (F 3 (opair χ (snoc s x))) ∈ f := fun x hx =>
        hF 3 (hJ3 (hsub h1) (hDs (snoc_mem_FinSeq hs hx)))
      rw [mem_bkSat_ex hs]
      constructor
      · intro h3
        rw [h3] at hφ'
        have h4 := hF 4 (hJ3 hφ hsω)
        have h5 := h.ex_wit χ s _ hsω hφ hφ' h4
        have h6 := hD.2 ⟨h5, h.ex_mem χ s _ _ hsω hφ hφ' h4 (hF 0 (hJ0 h5))⟩
        exact ⟨_, h6, (h2 _ h6).1 (h.ex_true χ s _ _ hsω hφ hφ' h4 (h2' _ h6))⟩
      · rintro ⟨x, hx, h3⟩
        by_contra hne
        refine h.ex χ s x _ _ hsω hφ' hne ?_ (h2' x hx) ((h2 x hx).2 h3)
        rw [← (hD.1 hx).2]; exact hF 0 (hJ0 (hDω _ hx))
  refine ⟨D, c, P, E, hstr, fun φ hφ => ?_⟩
  have h0 := empty_mem_FinSeq D
  have h1 := subset_tc _ _ hφ
  have h2 : dom (∅ : V) = ∅ := (eq_empty_iff.2 fun x hx => by
    obtain ⟨y, hy⟩ := mem_dom.1 hx; exact notMem_empty _ hy)
  exact (key φ h1 ∅ h0 (by rw [h2]; exact hT φ hφ)).1 (h.thy φ _ hφ (hF 3 (hJ3 h1 (hDs h0))))

end Clauses

/-! ### From a countable model to the clauses -/

section Models

variable {V : Type u} [L.Structure V] [IsZFC V] {γ T M c P E : V}

/-- A countable model of `T` is described by a function that satisfies the clauses. -/
theorem bk_exists_cl (hs : BkStr γ M c P E) (hM : M ≼ᶜ omega) (hT : ∀ φ, φ ∈ T → ∅ ∈ bkSat M c P E φ) :
    ∃ f, IsFunc f (bkIn γ T) (omega ∪ tc T) ∧ BkCl γ T fun z => z ∈ f := by
  obtain ⟨⟨x₀, hx₀⟩, hc, -, -⟩ := hs
  obtain ⟨i, hi, hinj⟩ := hM
  -- a left inverse of the injection of `M` in `ω`
  obtain ⟨j, -, hj⟩ := exists_fn (R := fun n x => x ∈ M ∧ ∀ y, y ∈ M → app i y = n → x = y) (omega : V) fun n _ => by
    by_cases h : ∃ y, y ∈ M ∧ app i y = n
    · obtain ⟨y, hy, rfl⟩ := h
      exact ⟨y, hy, fun z hz h => hinj y z hy hz h.symm⟩
    · exact ⟨x₀, hx₀, fun y hy h' => (h ⟨y, hy, h'⟩).elim⟩
  have hjM : ∀ {n}, n ∈ (omega : V) → app j n ∈ M := fun hn => (hj _ hn).1
  have hiω : ∀ {x}, x ∈ M → app i x ∈ (omega : V) := fun hx => hi.app_mem hx
  have hji : ∀ {x}, x ∈ M → app j (app i x) = x := fun hx => (hj _ (hiω hx)).2 _ hx rfl
  let D := sep omega fun n => app i (app j n) = n
  have hD : ∀ {n}, n ∈ D ↔ n ∈ (omega : V) ∧ app i (app j n) = n := fun {n} =>
    mem_sep (P := fun n => app i (app j n) = n)
  have hiD : ∀ {x}, x ∈ M → app i x ∈ D := fun hx => hD.2 ⟨hiω hx, by rw [hji hx]⟩
  -- the assignment in `M` for an assignment in `ω`
  let J : V → V := fun s => lam (dom s) fun k => app j (app s k)
  have hJd : ∀ {n : ℕ} {g : (Fin n → V) → V}, DT g → DT fun c => J (g c) := fun hg => by prove_def
  have hJa : ∀ {s k}, k ∈ dom s → app (J s) k = app j (app s k) := fun hk => app_lam hk (by prove_def)
  have hJf : ∀ {s}, s ∈ FinSeq (omega : V) → IsFunc (J s) (dom s) M := fun {s} hs =>
    (isFn_lam _ (by prove_def)).isFunc fun k hk => by
      rw [hJa hk]; exact hjM ((mem_FinSeq_dom hs).2.app_mem hk)
  have hJs : ∀ {s}, s ∈ FinSeq (omega : V) → J s ∈ FinSeq M := fun hs =>
    mem_FinSeq.2 ⟨_, (mem_FinSeq_dom hs).1, hJf hs⟩
  have hJ0 : J ∅ = ∅ := eq_empty_iff.2 fun z hz => by
    obtain ⟨k, hk, -⟩ := (mem_lam (F := fun k => app j (app ∅ k)) (by prove_def)).1 hz
    obtain ⟨y, hy⟩ := mem_dom.1 hk
    exact notMem_empty _ hy
  have hJsnoc : ∀ {s x}, s ∈ FinSeq (omega : V) → x ∈ (omega : V) → J (snoc s x) = snoc (J s) (app j x) :=
      fun {s x} hs hx => by
    have h1 := (mem_FinSeq_dom hs).2
    have h2 := hJf (snoc_mem_FinSeq hs hx)
    rw [dom_snoc hs hx] at h2
    refine h2.ext (isFunc_snoc (hJf hs) (hjM hx)) fun k hk => ?_
    rw [hJa (by rwa [dom_snoc hs hx])]
    rcases mem_succ.1 hk with hk | rfl
    · rw [app_snoc_of_mem h1 hx hk, app_snoc_of_mem (hJf hs) (hjM hx) hk, hJa hk]
    · rw [app_snoc_last h1 hx, app_snoc_last (hJf hs) (hjM hx)]
  have hJv : ∀ {s k x}, s ∈ FinSeq (omega : V) → opair k x ∈ s → opair k (app j x) ∈ J s := fun hs h => by
    have h1 := (mem_FinSeq_dom hs).2
    have h2 := (opair_mem_prod.1 (h1.1 _ h)).1
    rw [(h1.opair_mem_iff h2).1 h, ← hJa h2]
    exact (hJf hs).opair_app_mem h2
  -- the witnesses
  let G4 : V → V → V → Prop := fun φ s v =>
    (∀ Φ, φ = fConj Φ → J s ∉ bkSat M c P E φ → v ∈ Φ ∧ J s ∉ bkSat M c P E v) ∧
    ∀ χ, φ = fEx χ → J s ∈ bkSat M c P E φ → v ∈ D ∧ snoc (J s) (app j v) ∈ bkSat M c P E χ
  have hG4 : ∀ {φ s}, φ ∈ tc T → s ∈ FinSeq (omega : V) → ∃ v, v ∈ omega ∪ tc T ∧ G4 φ s v := fun {φ s} hφ hs => by
    have hd : (∅ : V) ∈ omega ∪ tc T := mem_union.2 (.inl empty_mem_omega)
    by_cases h1 : ∃ Φ, φ = fConj Φ
    · obtain ⟨Φ, rfl⟩ := h1
      by_cases h2 : J s ∈ bkSat M c P E (fConj Φ)
      · exact ⟨∅, hd, fun _ _ h => (h h2).elim, fun χ h => (fConj_ne_fEx h).elim⟩
      · have h3 := h2
        rw [mem_bkSat_conj (hJs hs)] at h3
        push Not at h3
        obtain ⟨v, hv, h3⟩ := h3
        refine ⟨v, mem_union.2 (.inr (tc_mono hφ _ (tc_mono opair_mem_tc _ (subset_tc _ _ hv)))), fun Ψ h _ => ?_,
          fun χ h => (fConj_ne_fEx h).elim⟩
        rw [← fConj_inj.1 h]; exact ⟨hv, h3⟩
    · by_cases h2 : ∃ χ, φ = fEx χ ∧ J s ∈ bkSat M c P E φ
      · obtain ⟨χ, rfl, h2⟩ := h2
        obtain ⟨x, hx, h3⟩ := (mem_bkSat_ex (hJs hs)).1 h2
        refine ⟨app i x, mem_union.2 (.inl (hiω hx)), fun Φ h => (h1 ⟨Φ, h⟩).elim, fun χ' h _ => ?_⟩
        rw [← fEx_inj.1 h, hji hx]; exact ⟨hiD hx, h3⟩
      · exact ⟨∅, hd, fun Φ h => (h1 ⟨Φ, h⟩).elim, fun χ h h3 => (h2 ⟨χ, h, h3⟩).elim⟩
  -- the values of the function
  let G : V → V → Prop := fun z v => v ∈ omega ∪ tc T ∧ (pfst z = num 0 → (v = ∅ ↔ psnd z ∈ D)) ∧
    (pfst z = num 1 → psnd z ∈ γ → v = app i (app c (psnd z))) ∧
    (pfst z = num 2 → (v = ∅ ↔ BkHolds P E (pfst (psnd z)) (app j (pfst (psnd (psnd z))))
      (app j (psnd (psnd (psnd z)))))) ∧
    (pfst z = num 3 → (v = ∅ ↔ J (psnd (psnd z)) ∈ bkSat M c P E (pfst (psnd z)))) ∧
    (pfst z = num 4 → psnd z ∈ prod (tc T) (FinSeq omega) → G4 (pfst (psnd z)) (psnd (psnd z)) v)
  have h01 : (∅ : V) ∈ omega ∪ tc T := mem_union.2 (.inl empty_mem_omega)
  have h11 : succ (∅ : V) ∈ omega ∪ tc T := mem_union.2 (.inl (succ_mem_omega empty_mem_omega))
  have hne : ∀ {k l : ℕ} {z : V}, z = num k → k ≠ l → z ≠ num l := fun h1 h2 h3 => h2 (num_inj (h1.symm.trans h3))
  obtain ⟨f, hf, hfG⟩ := exists_fn (R := G) (bkIn γ T) fun z hz => by
    by_cases h0 : pfst z = num 0
    · exact ⟨tr (psnd z ∈ D), tr_mem h01 h11 _, fun _ => tr_eq_empty, fun h => (hne h0 (by decide) h).elim,
        fun h => (hne h0 (by decide) h).elim, fun h => (hne h0 (by decide) h).elim,
        fun h => (hne h0 (by decide) h).elim⟩
    by_cases h1 : pfst z = num 1
    · by_cases h2 : psnd z ∈ γ
      · exact ⟨_, mem_union.2 (.inl (hiω (hc.app_mem h2))), fun h => (h0 h).elim, fun _ _ => rfl,
          fun h => (hne h1 (by decide) h).elim, fun h => (hne h1 (by decide) h).elim,
          fun h => (hne h1 (by decide) h).elim⟩
      · exact ⟨∅, h01, fun h => (h0 h).elim, fun _ h => (h2 h).elim,
          fun h => (hne h1 (by decide) h).elim, fun h => (hne h1 (by decide) h).elim,
          fun h => (hne h1 (by decide) h).elim⟩
    by_cases h2 : pfst z = num 2
    · exact ⟨tr _, tr_mem h01 h11 _, fun h => (h0 h).elim, fun h => (h1 h).elim, fun _ => tr_eq_empty,
        fun h => (hne h2 (by decide) h).elim, fun h => (hne h2 (by decide) h).elim⟩
    by_cases h3 : pfst z = num 3
    · exact ⟨tr _, tr_mem h01 h11 _, fun h => (h0 h).elim, fun h => (h1 h).elim, fun h => (h2 h).elim,
        fun _ => tr_eq_empty, fun h => (hne h3 (by decide) h).elim⟩
    by_cases h4 : psnd z ∈ prod (tc T) (FinSeq omega)
    · obtain ⟨φ, s, hφ, hs, h5⟩ := mem_prod.1 h4
      obtain ⟨v, hv, h6⟩ := hG4 hφ hs
      refine ⟨v, hv, fun h => (h0 h).elim, fun h => (h1 h).elim, fun h => (h2 h).elim, fun h => (h3 h).elim,
        fun _ _ => ?_⟩
      rwa [h5, pfst_opair, psnd_opair]
    · exact ⟨∅, h01, fun h => (h0 h).elim, fun h => (h1 h).elim, fun h => (h2 h).elim, fun h => (h3 h).elim,
        fun _ h => (h4 h).elim⟩
  have hff : IsFunc f (bkIn γ T) (omega ∪ tc T) := hf.isFunc fun z hz => (hfG z hz).1
  have hval : ∀ {k : ℕ} {x v}, bkIx k x v ∈ f → G (opair (num k) x) v := fun {k x v} h => by
    have h1 := (opair_mem_prod.1 (hff.1 _ h)).1
    rw [(hff.opair_mem_iff h1).1 h]; exact hfG _ h1
  have v0 : ∀ {x v}, bkIx 0 x v ∈ f → (v = ∅ ↔ x ∈ D) := fun h => by
    simpa only [psnd_opair] using (hval h).2.1 (pfst_opair _ _)
  have v1 : ∀ {x v}, bkIx 1 x v ∈ f → x ∈ γ → v = app i (app c x) := fun h => by
    simpa only [psnd_opair] using (hval h).2.2.1 (pfst_opair _ _)
  have v2 : ∀ {r x y v}, bkIx 2 (opair r (opair x y)) v ∈ f → (v = ∅ ↔ BkHolds P E r (app j x) (app j y)) :=
    fun h => by simpa only [psnd_opair, pfst_opair] using (hval h).2.2.2.1 (pfst_opair _ _)
  have v3 : ∀ {φ s v}, bkIx 3 (opair φ s) v ∈ f → (v = ∅ ↔ J s ∈ bkSat M c P E φ) := fun h => by
    simpa only [psnd_opair, pfst_opair] using (hval h).2.2.2.2.1 (pfst_opair _ _)
  have v4 : ∀ {φ s v}, φ ∈ tc T → s ∈ FinSeq omega → bkIx 4 (opair φ s) v ∈ f → G4 φ s v := fun {φ s v} h1 h2 h => by
    have := (hval h).2.2.2.2.2 (pfst_opair _ _)
    simp only [psnd_opair, pfst_opair] at this
    exact this (opair_mem_prod.2 ⟨h1, h2⟩)
  have hterm : ∀ {s t x}, s ∈ FinSeq (omega : V) → BkValR γ (fun z => z ∈ f) s t x → BkVal c (J s) t (app j x) :=
      fun {s t x} hs h => by
    rcases h with ⟨α, h1, rfl, h2⟩ | ⟨k, rfl, h1⟩
    · refine .inl ⟨α, rfl, ?_⟩
      rw [v1 h2 h1, hji (hc.app_mem h1)]
      exact hc.opair_app_mem h1
    · exact .inr ⟨k, rfl, hJv hs h1⟩
  refine ⟨f, hff, ?_⟩
  constructor
  · intro φ v hφ h
    rw [v3 h, hJ0]; exact hT φ hφ
  · intro α x hα h
    rw [v1 h hα]; exact hiω (hc.app_mem hα)
  · intro α x v hα h h1
    rw [v0 h1, v1 h hα]; exact hiD (hc.app_mem hα)
  · intro x y v hx hy h
    have hx' := (hD.1 ((v0 hx).1 rfl)).2
    have hy' := (hD.1 ((v0 hy).1 rfl)).2
    rw [v2 h]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩)
      · exact (succ_ne_empty _ h1).elim
      · exact (succ_ne_empty _ (succ_inj h1)).elim
      · rw [← hx', ← hy', h1]
    · rintro rfl; exact .inr (.inr ⟨rfl, rfl⟩)
  · intro φ r t u s x y v w ha hs hx hy h1 h2 h3 h4
    rw [v3 h4, v2 h3, mem_bkSat_atom (hJs hs) ha]
    constructor
    · rintro ⟨x', y', h5, h6, h7⟩
      rwa [bkVal_unique hc (hJs hs) (hterm hs h1) h5, bkVal_unique hc (hJs hs) (hterm hs h2) h6]
    · exact fun h5 => ⟨_, _, hterm hs h1, hterm hs h2, h5⟩
  · intro φ s v w hs h1 h2
    rw [v3 h1, Ne, v3 h2, mem_bkSat_neg (hJs hs)]
  · intro Φ φ s w hs hφ h1 h2
    rw [v3 h2]; exact (mem_bkSat_conj (hJs hs)).1 ((v3 h1).1 rfl) φ hφ
  · intro Φ s v χ hs hΦ h1 h2 h3
    exact ((v4 hΦ hs h3).1 Φ rfl fun h4 => h2 ((v3 h1).2 h4)).1
  · intro Φ s v χ w hs hΦ h1 h2 h3 h4 h5
    exact ((v4 hΦ hs h3).1 Φ rfl fun h4 => h2 ((v3 h1).2 h4)).2 ((v3 h4).1 h5)
  · intro φ s x v w hs h1 h2 h3 h4 h5
    have hx := (hD.1 ((v0 h3).1 rfl)).1
    have h6 := (v3 h4).1 h5
    rw [hJsnoc hs hx] at h6
    exact h2 ((v3 h1).2 ((mem_bkSat_ex (hJs hs)).2 ⟨_, hjM hx, h6⟩))
  · intro φ s x hs hφ h1 h2
    exact (hD.1 ((v4 hφ hs h2).2 φ rfl ((v3 h1).1 rfl)).1).1
  · intro φ s x v hs hφ h1 h2 h3
    exact (v0 h3).2 ((v4 hφ hs h2).2 φ rfl ((v3 h1).1 rfl)).1
  · intro φ s x w hs hφ h1 h2 h3
    have h4 := (v4 hφ hs h2).2 φ rfl ((v3 h1).1 rfl)
    rw [v3 h3, hJsnoc hs (hD.1 h4.1).1]; exact h4.2

end Models

/-! ### Absoluteness -/

section EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] (e : EndEmb W U)

theorem _root_.SetModel.EndEmb.bk_map_num (k : ℕ) : e (num k) = num k := by
  induction k with
  | zero => exact e.map_empty
  | succ k ih => exact (e.map_succ _).trans (congrArg succ ih)

theorem _root_.SetModel.EndEmb.map_bkIx (k : ℕ) (x v : W) : e (bkIx k x v) = bkIx k (e x) (e v) := by
  simp [bkIx, e.bk_map_num]

theorem _root_.SetModel.EndEmb.map_bkIn (γ T : W) : e (bkIn γ T) = bkIn (e γ) (e T) := by
  simp [bkIn, e.map_FinSeq, e.map_tc]

theorem _root_.SetModel.EndEmb.bkValR {γ s t x : W} {R : U → Prop} (h : BkValR γ (fun z => R (e z)) s t x) :
    BkValR (e γ) R (e s) (e t) (e x) := by
  rcases h with ⟨α, h1, rfl, h2⟩ | ⟨k, rfl, h1⟩
  · exact .inl ⟨e α, e.mem_iff.2 h1, e.map_bkCst α, by rwa [e.map_bkIx] at h2⟩
  · exact .inr ⟨e k, e.map_bkVar k, by rwa [← e.map_opair, e.mem_iff]⟩

/-- The clauses hold for the elements of a transitive model. -/
theorem _root_.SetModel.EndEmb.bkCl {γ T : W} {R : U → Prop} (h : BkCl (e γ) (e T) R) :
    BkCl γ T fun z => R (e z) := by
  have hE : ∀ {x : W}, e x = ∅ ↔ x = ∅ := fun {x} => by rw [← e.map_empty, e.eq_iff]
  have hs : ∀ {s : W}, s ∈ FinSeq omega → e s ∈ FinSeq (omega : U) := fun hs => by
    rw [← e.map_omega, ← e.map_FinSeq]; exact e.mem_iff.2 hs
  have ho : ∀ {s : W}, e s ∈ (omega : U) ↔ s ∈ (omega : W) := fun {s} => by rw [← e.map_omega, e.mem_iff]
  have ht : ∀ {x : W}, x ∈ tc T → e x ∈ tc (e T) := fun h => by rw [← e.map_tc]; exact e.mem_iff.2 h
  constructor <;> simp only [e.map_bkIx, e.map_opair, e.map_empty, e.map_fNeg, e.map_fConj, e.map_fEx, e.map_snoc,
    e.bk_map_num]
  · exact fun φ v h1 h2 => hE.1 (h.thy _ _ (e.mem_iff.2 h1) h2)
  · exact fun α x h1 h2 => ho.1 (h.cst _ _ (e.mem_iff.2 h1) h2)
  · exact fun α x v h1 h2 h3 => hE.1 (h.cst_mem _ _ _ (e.mem_iff.2 h1) h2 h3)
  · exact fun x y v h1 h2 h3 => by have := h.eq _ _ _ h1 h2 h3; rwa [hE, e.eq_iff] at this
  · exact fun φ i t u s x y v w h1 h2 h3 h4 h5 h6 h7 h8 => by
      have := h.atom _ _ _ _ _ _ _ _ _ (e.bkAtom_iff.2 ⟨i, t, u, rfl, rfl, rfl, h1⟩) (hs h2) (ho.2 h3) (ho.2 h4)
        (e.bkValR h5) (e.bkValR h6) h7 h8
      rwa [hE, hE] at this
  · exact fun φ s v w h1 h2 h3 => by have := h.neg _ _ _ _ (hs h1) h2 h3; rwa [hE, Ne, hE] at this
  · exact fun Φ φ s w h1 h2 h3 h4 => hE.1 (h.conj _ _ _ _ (hs h1) (e.mem_iff.2 h2) h3 h4)
  · exact fun Φ s v χ h1 h2 h3 h4 h5 => e.mem_iff.1 (h.conj_wit _ _ _ _ (hs h1)
      (by rw [← e.map_fConj]; exact ht h2) h3 (fun h => h4 (hE.1 h)) h5)
  · exact fun Φ s v χ w h1 h2 h3 h4 h5 h6 h7 => h.conj_false _ _ _ _ _ (hs h1)
      (by rw [← e.map_fConj]; exact ht h2) h3 (fun h => h4 (hE.1 h)) h5 h6 (hE.2 h7)
  · exact fun φ s x v w h1 h2 h3 h4 h5 h6 => h.ex _ _ _ _ _ (hs h1) h2 (fun h => h3 (hE.1 h)) h4 h5 (hE.2 h6)
  · exact fun φ s x h1 h2 h3 h4 => ho.1 (h.ex_wit _ _ _ (hs h1) (by rw [← e.map_fEx]; exact ht h2) h3 h4)
  · exact fun φ s x v h1 h2 h3 h4 h5 =>
      hE.1 (h.ex_mem _ _ _ _ (hs h1) (by rw [← e.map_fEx]; exact ht h2) h3 h4 h5)
  · exact fun φ s x w h1 h2 h3 h4 h5 =>
      hE.1 (h.ex_true _ _ _ _ (hs h1) (by rw [← e.map_fEx]; exact ht h2) h3 h4 h5)

theorem bkIn_leC {γ T : W} (hγ : γ ≼ᶜ omega) (hT : tc T ≼ᶜ omega) : bkIn γ T ≼ᶜ omega := by
  have hp : ∀ {a b : W}, a ≼ᶜ omega → b ≼ᶜ omega → prod a b ≼ᶜ omega := fun ha hb =>
    (prod_leC ha hb).trans omega_prod_leC
  have h0 : (omega : W) ≼ᶜ omega := .refl _
  exact hp h0 (union_leC_card h0 (union_leC_card h0 (union_leC_card h0 h0 hγ) (hp h0 (hp h0 h0)))
    (hp hT (FinSeq_leC h0)))

/-- **The absoluteness of the existence of a countable model.** Let `W` be a transitive model of `U`, let `γ` be a
countable ordinal of `W`, and let `T` be a set of sentences of `W` whose transitive closure is countable in `W`. If `T`
has a countable model in `U`, then `T` has a model in `W`. -/
theorem _root_.SetModel.EndEmb.bkMod_of_countable {γ T : W} (hγ : ∃ α, α ∈ γ) (hγω : γ ≼ᶜ omega)
    (hT : ∀ φ, φ ∈ T → BkForm γ ∅ φ) (hTω : tc T ≼ᶜ omega) {M c P E : U} (hM : M ≼ᶜ omega)
    (hs : BkStr (e γ) M c P E) (h : ∀ φ, φ ∈ e T → ∅ ∈ bkSat M c P E φ) : BkMod γ T := by
  obtain ⟨f, hf, h1⟩ := bk_exists_cl hs hM h
  have h2 : e (omega ∪ tc T) = omega ∪ tc (e T) := by simp [e.map_tc]
  rw [← e.map_bkIn, ← h2] at hf
  obtain ⟨f', hf', h3⟩ := e.bk_exists_fn (bkIn_leC hγω hTω)
    ⟨opair ∅ ∅, opair_mem_prod.2 ⟨empty_mem_omega, mem_union.2 (.inl (mem_union.2 (.inl (mem_union.2
      (.inl empty_mem_omega)))))⟩⟩ (bkCl_definable γ T) hf (bkCl_iff.1 (e.bkCl h1))
  exact (bkCl_iff.2 h3).bkMod hγ hT hf'

end EndEmb

end Woodin2019
