module

public import Woodin2019.Basic.InnerModels
public import SetModel.SetTheory.Delta0Embeddings
public import SetModel.SetTheory.LevyLevels
public import SetModel.SetTheory.ConstructibleModel
public import SetModel.StationaryTower.HullPair

/-!
# Elementary embeddings of inner models and their restrictions to sets

Let `N` and `M` be inner models of ZFC and let `j : N → M` be a class function.

* `ldEmb`: an elementary embedding of classes, as an elementary embedding of structures.
* `ld_emb_Vs_omega`: an elementary embedding `j : N → M` is the identity on `V_ω`.
* `ld_isElemEmb_lam`: if `j` is an elementary embedding, then `j ↾ X : (X, ∈) → (j(X), ∈)` is an
  elementary embedding for every `X ∈ N`.
* `ld_isClassEmb`: the converse, if `j(V_α ∩ N) = V_{j(α)} ∩ M` for all ordinals `α`.
* `ld_rank_of_power`: the condition of `ld_isClassEmb` follows from `j(P(X) ∩ N) = P(j(X)) ∩ M` for
  all `X ∈ N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Bounded quantification over finite sequences -/

/-- The bounded formulas are closed under quantification over all sequences of length `n` of elements
of a set. -/
theorem ld_ball_fin : ∀ {n m : ℕ} {P : ∀ A : ZModel.{u}, (Fin (m + n) → A) → Prop}, D0 P →
    ∀ a : Fin m, D0 fun A (c : Fin m → A) => ∀ d : Fin n → A, (∀ i, d i ∈ c a) → P A (Fin.append c d)
  | 0, m, P, hP, a => hP.congr fun A c => by
    have h1 : ∀ d : Fin 0 → A, Fin.append c d = c := fun d => funext fun i =>
      Fin.append_left c d i
    exact ⟨fun h => h1 _ ▸ h (fun i => i.elim0) fun i => i.elim0, fun h d _ => (h1 d).symm ▸ h⟩
  | n + 1, m, P, hP, a => by
    have h1 : D0 fun A (e : Fin (m + n) → A) =>
        ∀ x, x ∈ e (Fin.castAdd n a) → P A (Fin.snoc e x) := by
      refine D0.ball ⟨_, fun _ _ => rfl⟩ (hP.congr fun A c => ?_)
      exact iff_of_eq (congrArg (P A) (Fin.snoc_init_self (α := fun _ => A) (n := m + n) c))
    refine (ld_ball_fin h1 a).congr fun A c => ?_
    constructor
    · intro h d hd x hx
      have h2 := h (Fin.snoc d x) (Fin.lastCases (by simpa using hx) fun i => by simpa using hd i)
      rwa [Fin.append_snoc] at h2
    · intro h d hd
      have h2 := h (Fin.init d) (fun i => hd _) (d (Fin.last n)) (by simpa using hd (Fin.last n))
      rwa [← Fin.append_snoc, Fin.snoc_init_self] at h2

section ZF

variable [IsZF V]

/-- The set `V_a` depends only on the rank of `a`. -/
theorem ld_Vs_rk (a : V) : Vs a = Vs (rk a) := by
  refine mem_induction (P := fun a => Vs a = Vs (rk a)) (by prove_def) (fun a ih => ext fun x => ?_) a
  rw [mem_Vs (isOrd_rk a), mem_Vs']
  constructor
  · rintro ⟨b, hb, h⟩
    rw [ih b hb] at h
    exact (isOrd_rk x).mem_of_subset_of_mem (isOrd_rk a) (rk_subset (isOrd_rk b) fun y hy =>
      (mem_Vs (isOrd_rk b)).1 (h y hy)) (rk_mem hb)
  · intro h
    obtain ⟨b, hb, h2⟩ := mem_rk.1 h
    refine ⟨b, hb, fun y hy => ?_⟩
    rw [ih b hb, mem_Vs (isOrd_rk b)]
    rcases mem_succ.1 h2 with h2 | h2
    · exact (isOrd_rk b).trans (rk_mem hy) h2
    · exact h2 ▸ rk_mem hy

theorem ld_isTrans_Vs (a : V) : IsTrans (Vs a) := ld_Vs_rk a ▸ isTrans_Vs (isOrd_rk a)

/-- If `(P, ∈)` is elementarily embedded in `(P(z) ∩ M, ∈)` for a transitive set `P` and an element
`z` of a transitive class `M`, then `z` is transitive: the structure `(P(z) ∩ M, ∈)` satisfies the
axiom of extensionality, and for `v ∈ z` with `v ⊄ z` it contains the sets `z` and `z \ {v}`, which
have the same elements in it. -/
theorem ld_isTrans_of_ext {M : V → Prop} (hM : DP fun c : Fin 1 → V => M (c 0))
    (hs : ∀ v z, M z → M (z \ upair v v)) {k P z : V} (hP : IsTrans P)
    (hk : SetEmb k P (sep (power z) M)) (hz : M z) : IsTrans z := by
  have h1 : setSub (sep (power z) M) ⊨ axExt := by
    refine (hk.emb.elementarilyEquivalent.realize_sentence axExt).1 ?_
    have h2 : ∀ x y : setSub P, (∀ w, w ∈ x ↔ w ∈ y) → x = y := fun x y h => Subtype.ext <|
      ext fun w => ⟨fun hw => coe_mem_coe.2 ((h ⟨w, hP _ x.property _ hw⟩).1 (coe_mem_coe.1 hw)),
        fun hw => coe_mem_coe.2 ((h ⟨w, hP _ y.property _ hw⟩).2 (coe_mem_coe.1 hw))⟩
    simpa [axExt, Sentence.Realize, Formula.Realize, Fin.snoc] using h2
  have h2 : ∀ x y : setSub (sep (power z) M), (∀ w, w ∈ x ↔ w ∈ y) → x = y := by
    simpa [axExt, Sentence.Realize, Formula.Realize, Fin.snoc] using h1
  intro v hv
  by_contra hvz
  have hm : ∀ x, x ∈ sep (power z) M ↔ x ⊆ z ∧ M x := fun x => by rw [mem_sep hM, mem_power]
  have h3 := h2 ⟨z, (hm _).2 ⟨fun _ h => h, hz⟩⟩
    ⟨z \ upair v v, (hm _).2 ⟨fun _ h => (mem_sdiff.1 h).1, hs v z hz⟩⟩ fun w => by
      rw [← coe_mem_coe, ← coe_mem_coe]
      change (w : V) ∈ z ↔ (w : V) ∈ z \ upair v v
      rw [mem_sdiff]
      refine ⟨fun h => ⟨h, fun h4 => hvz ?_⟩, fun h => h.1⟩
      have h5 : (w : V) = v := by simpa using h4
      exact h5 ▸ ((hm _).1 w.property).1
  have h4 : z = z \ upair v v := congrArg Subtype.val h3
  rw [h4] at hv
  exact (mem_sdiff.1 hv).2 (mem_upair.2 (.inl rfl))

end ZF

section ZFC

variable [IsZFC V] {N M : V → Prop} {j : V → V}

/-! ### From elementary embeddings to restrictions -/

/-- An elementary embedding of classes, as an elementary embedding of structures. -/
def ldEmb (h : IsClassEmb j N M) : classSub N ↪ₑ[L] classSub M where
  toFun x := ⟨j x, h.mem _ x.property⟩
  map_formula' n φ c := by
    have key : ∀ {W : Type u} [L.Structure W] (c : Fin n → W),
        (BoundedFormula.relabel Sum.inr φ : L.BoundedFormula Empty n).Realize Empty.elim c ↔
          φ.Realize c :=
      fun c => Formula.realize_relabel_sumInr φ
    refine (key _).symm.trans (Iff.trans ?_ (key _))
    rw [← rC_iff, ← rC_iff]
    exact h.elem _ _ fun i => (c i).property

omit [IsZFC V] in
@[simp] theorem ldEmb_coe (h : IsClassEmb j N M) (x : classSub N) : (ldEmb h x : V) = j x := rfl

/-- The power set in the sense of an inner model. -/
theorem ld_power_coe (hN : IsInnerModel N) {x : V} (hx : N x) :
    have := hN.zfc
    ((power ⟨x, hx⟩ : classSub N) : V) = sep (power x) N := by
  have := hN.zfc
  refine hN.emb.eq_of (x := power ⟨x, hx⟩) (y := sep (power x) N) fun u => ?_
  rw [mem_sep hN.definable, SetModel.mem_power]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨u, h2⟩, SetModel.mem_power.2 (hN.emb.subset_iff.1 h1), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hN.emb.subset_iff.2 (SetModel.mem_power.1 hw), w.property⟩

/-- The levels of the cumulative hierarchy in the sense of an inner model. -/
theorem ld_Vs_coe (hN : IsInnerModel N) {α : V} (hα : IsOrd α) :
    have := hN.zfc
    ((Vs ⟨α, hN.ord _ hα⟩ : classSub N) : V) = sep (Vs α) N := by
  have := hN.zfc
  let a : classSub N := ⟨α, hN.ord _ hα⟩
  have ha : IsOrd a := hN.emb.isOrd_iff.1 hα
  refine hN.emb.eq_of (x := Vs a) (y := sep (Vs α) N) fun u => ?_
  rw [mem_sep hN.definable]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨u, h2⟩, (hN.emb.mem_Vs_iff (x := ⟨u, h2⟩) ha).1 h1, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(hN.emb.mem_Vs_iff ha).2 hw, w.property⟩

section

variable (hN : IsInnerModel N) (hM : IsInnerModel M) (h : IsClassEmb j N M)

include hN hM h

/-- An elementary embedding commutes with the bounded relations. -/
theorem ld_emb_d0 {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D0 P) (c : Fin n → V)
    (hc : ∀ i, N (c i)) : P ⟨V⟩ (fun i => j (c i)) ↔ P ⟨V⟩ c := by
  have := hN.zfc
  have := hM.zfc
  have h1 := hP.up.map_iff (ldEmb h) fun i => ⟨c i, hc i⟩
  have h2 := hP.endEmb hN.emb fun i => ⟨c i, hc i⟩
  have h3 := hP.endEmb hM.emb fun i => ldEmb h ⟨c i, hc i⟩
  exact h3.trans (h1.trans h2.symm)

theorem ld_emb_mem {x y : V} (hx : N x) (hy : N y) : j x ∈ j y ↔ x ∈ y :=
  ld_emb_d0 hN hM h (P := fun A (c : Fin 2 → A) => c 0 ∈ c 1) (by prove_d0) ![x, y]
    fun i => by fin_cases i <;> assumption

theorem ld_emb_inj {x y : V} (hx : N x) (hy : N y) : j x = j y ↔ x = y :=
  ld_emb_d0 hN hM h (P := fun A (c : Fin 2 → A) => c 0 = c 1) (by prove_d0) ![x, y]
    fun i => by fin_cases i <;> assumption

theorem ld_emb_union {x y : V} (hx : N x) (hy : N y) : j (x ∪ y) = j x ∪ j y := by
  have := hN.zfc
  have := hM.zfc
  have h1 := UT.map_eq (f := fun A (c : Fin 2 → A) => c 0 ∪ c 1) (by prove_up) (ldEmb h)
    ![⟨x, hx⟩, ⟨y, hy⟩]
  have h2 := congrArg Subtype.val h1
  have h3 := hN.emb.map_union ⟨x, hx⟩ ⟨y, hy⟩
  have h4 := hM.emb.map_union (ldEmb h ⟨x, hx⟩) (ldEmb h ⟨y, hy⟩)
  exact (congrArg j h3.symm).trans (h2.trans h4)

theorem ld_emb_upair {x y : V} (hx : N x) (hy : N y) : j (upair x y) = upair (j x) (j y) := by
  have := hN.zfc
  have := hM.zfc
  have h1 := UT.map_eq (f := fun A (c : Fin 2 → A) => upair (c 0) (c 1)) (by prove_up) (ldEmb h)
    ![⟨x, hx⟩, ⟨y, hy⟩]
  have h2 := congrArg Subtype.val h1
  have h3 := hN.emb.map_upair ⟨x, hx⟩ ⟨y, hy⟩
  have h4 := hM.emb.map_upair (ldEmb h ⟨x, hx⟩) (ldEmb h ⟨y, hy⟩)
  exact (congrArg j h3.symm).trans (h2.trans h4)

theorem ld_emb_empty : j ∅ = ∅ := by
  have h1 := (ld_emb_d0 hN hM h (P := fun A (c : Fin 1 → A) => ∀ x, x ∉ c 0) (D0.isEmpty ⟨0, fun _ _ => rfl⟩)
    ![∅] fun i => by fin_cases i; exact hN.empty).2 notMem_empty
  exact ext fun x => iff_of_false (h1 x) (notMem_empty x)

theorem ld_emb_opair {x y : V} (hx : N x) (hy : N y) : j (opair x y) = opair (j x) (j y) := by
  rw [opair, ld_emb_upair hN hM h (hN.upair hx hx) (hN.upair hx hy), ld_emb_upair hN hM h hx hx,
    ld_emb_upair hN hM h hx hy, opair]

/-- An elementary embedding is the identity on the hereditarily finite sets. -/
theorem ld_emb_Vs_omega {x : V} (hx : x ∈ Vs (omega : V)) : N x ∧ j x = x := by
  have hj := h.def_j
  have hN' := hN.definable
  refine mem_induction (P := fun x => x ∈ Vs (omega : V) → N x ∧ j x = x) (?_) (fun x ih hx => ?_) x hx
  · exact ((DP.mem (DT.var 0) (by prove_def)).imp (hN'.and (DP.eq hj (DT.var 0))))
  obtain ⟨k, hk, hxk⟩ := mem_Vs'.1 hx
  have hf : x ∈ fins x := mem_fins_of_subset (fins_of_subset (Vs_mem_fins hk) hxk) (Subset.refl x)
  refine fins_induction (P := fun s => N s ∧ j s = s) ⟨hN.empty, ld_emb_empty hN hM h⟩
    (fun s y _ hy ⟨h1, h2⟩ => ?_) hf (hN'.and (DP.eq hj (DT.var 0)))
  obtain ⟨h3, h4⟩ := ih y hy (isTrans_Vs isOrd_omega _ hx _ hy)
  refine ⟨hN.union h1 (hN.upair h3 h3), ?_⟩
  rw [ld_emb_union hN hM h h1 (hN.upair h3 h3), ld_emb_upair hN hM h h3 h3, h2, h4]

/-- An elementary embedding commutes with the satisfaction relation. -/
theorem ld_emb_Sat {x c : V} (hx : N x) (hc : N c) : j (Sat x c) = Sat (j x) (j c) := by
  have := hN.zfc
  have := hM.zfc
  have h1 := UT.map_eq (f := fun A (c : Fin 2 → A) => Sat (c 0) (c 1)) (by prove_up) (ldEmb h)
    ![⟨x, hx⟩, ⟨c, hc⟩]
  have h2 := congrArg Subtype.val h1
  have h3 := hN.emb.map_Sat ⟨x, hx⟩ ⟨c, hc⟩
  have h4 := hM.emb.map_Sat (ldEmb h ⟨x, hx⟩) (ldEmb h ⟨c, hc⟩)
  exact (congrArg j h3.symm).trans (h2.trans h4)

/-- The restriction of an elementary embedding of classes to a set is an elementary embedding. -/
theorem ld_isElemEmb_lam {X : V} (hX : N X) : IsElemEmb (lam X j) X (j X) := by
  have hj : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := fun hf =>
    h.def_j.subst (t := fun _ => _) fun _ => hf
  have := hN.zfc
  refine ⟨(isFn_lam X (hj (DT.var 0))).isFunc fun x hx => by
    rw [app_lam hx (hj (DT.var 0))]
    exact (ld_emb_mem hN hM h (hN.trans _ _ hX hx) hX).2 hx, fun c hc s hs => ?_⟩
  obtain ⟨hcN, hc'⟩ := ld_emb_Vs_omega hN hM h hc
  obtain ⟨k, hk, hs'⟩ := mem_FinSeq.1 hs
  have hsN : N s := hN.trans _ s ((hN.emb.map_FinSeq ⟨X, hX⟩) ▸ Subtype.property _ : N (FinSeq X)) hs
  have hSat : N (Sat X c) := (hN.emb.map_Sat ⟨X, hX⟩ ⟨c, hcN⟩) ▸ Subtype.property _
  have hkω : ∀ i, i ∈ k → N i ∧ j i = i := fun i hi => ld_emb_Vs_omega hN hM h
    (ord_mem_Vs isLim_omega (isOrd_omega.trans hi hk))
  obtain ⟨hkN, hk'⟩ := ld_emb_Vs_omega hN hM h (ord_mem_Vs isLim_omega hk)
  have h1 : IsFunc (j s) k (j X) := by
    have h2 := (ld_emb_d0 hN hM h (P := fun A (c : Fin 3 → A) => IsFunc (c 0) (c 1) (c 2))
      (D0.isFunc ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![s, k, X]
      fun i => by fin_cases i <;> assumption).2 hs'
    have h3 : IsFunc (j s) (j k) (j X) := h2
    rwa [hk'] at h3
  have h2 : SetModel.cmp (lam X j) s = j s := by
    refine IsFn.ext (x := k) ?_ h1.isFn fun i hi => ?_
    · rw [SetModel.cmp, hs'.dom_eq]; exact isFn_lam _
    · have h3 := (ld_emb_d0 hN hM h (P := fun A (c : Fin 3 → A) => c 0 = app (c 1) (c 2))
        (D0.eqApp ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩) ![app s i, s, i]
        fun l => by
          fin_cases l
          exacts [hN.trans _ _ hX (hs'.app_mem hi), hsN, (hkω i hi).1]).2 rfl
      have h4 : j (app s i) = app (j s) (j i) := h3
      rw [SetModel.cmp, hs'.dom_eq, app_lam hi, app_lam (hs'.app_mem hi) (hj (DT.var 0)), h4, (hkω i hi).2]
  rw [h2, ← ld_emb_mem hN hM h hsN hSat, ld_emb_Sat hN hM h hX hcN, hc']

/-- An elementary embedding commutes with the power set. -/
theorem ld_emb_power {x : V} (hx : N x) : j (sep (power x) N) = sep (power (j x)) M := by
  have := hN.zfc
  have := hM.zfc
  have h1 := UT.map_eq (f := fun A (c : Fin 1 → A) => power (c 0)) (by prove_up) (ldEmb h) ![⟨x, hx⟩]
  rw [← ld_power_coe hN hx, ← ld_power_coe hM (h.mem _ hx)]
  exact congrArg Subtype.val h1

/-- An elementary embedding commutes with the levels of the cumulative hierarchy. -/
theorem ld_emb_Vs {α : V} (hα : IsOrd α) : j (sep (Vs α) N) = sep (Vs (j α)) M := by
  have := hN.zfc
  have := hM.zfc
  have h1 := UT.map_eq (f := fun A (c : Fin 1 → A) => Vs (c 0)) (by prove_up) (ldEmb h)
    ![⟨α, hN.ord _ hα⟩]
  have h2 : IsOrd (j α) := (ld_emb_d0 hN hM h (P := fun A (c : Fin 1 → A) => IsOrd (c 0))
    (by prove_d0) ![α] fun i => by fin_cases i; exact hN.ord _ hα).2 hα
  rw [← ld_Vs_coe hN hα, ← ld_Vs_coe hM h2]
  exact congrArg Subtype.val h1

end

/-! ### From restrictions to elementary embeddings -/

section

variable (hN : IsInnerModel N) (hM : IsInnerModel M) (hj : DT fun c : Fin 1 → V => j (c 0))
  (he : ∀ X, N X → IsElemEmb (lam X j) X (j X))

include he hj

/-- The restriction of `j` to a transitive set with a transitive image preserves the bounded
relations. -/
theorem ld_restr_d0 {X : V} (hX : N X) (ht : IsTrans X) (ht' : IsTrans (j X))
    {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D0 P) (c : Fin n → V) (hc : ∀ i, c i ∈ X) :
    P ⟨V⟩ (fun i => j (c i)) ↔ P ⟨V⟩ c := by
  have := (he X hX).setEmb.d0_iff ht ht' hP c hc
  rwa [show (fun i => app (lam X j) (c i)) = fun i => j (c i) from
    funext fun i => app_lam (hc i) hj] at this

include hN hM

/-- If the restrictions of `j` to the sets of `N` are elementary embeddings of sets, and
`j(V_α ∩ N) = V_{j(α)} ∩ M` for all ordinals `α`, then `j` is an elementary embedding of classes. For
a formula `φ` and for the ordinals `α` in a closed unbounded class, the sets `V_α ∩ N` form a chain
that is elementary for `φ`, with union `N`. Their images form a chain that is elementary for `φ`, and
the union of this chain is `M`. -/
theorem ld_isClassEmb (hjm : ∀ x, N x → M (j x))
    (hr : ∀ α, IsOrd α → j (sep (Vs α) N) = sep (Vs (j α)) M) : IsClassEmb j N M := by
  have hWt : ∀ α, IsTrans (sep (Vs α) N) := fun α x hx y hy => (mem_sep hN.definable).2
    ⟨ld_isTrans_Vs α x ((mem_sep hN.definable).1 hx).1 y hy,
      hN.trans _ _ ((mem_sep hN.definable).1 hx).2 hy⟩
  have hWt' : ∀ α, IsTrans (sep (Vs α) M) := fun α x hx y hy => (mem_sep hM.definable).2
    ⟨ld_isTrans_Vs α x ((mem_sep hM.definable).1 hx).1 y hy,
      hM.trans _ _ ((mem_sep hM.definable).1 hx).2 hy⟩
  have T : ∀ {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop}, D0 P → ∀ c : Fin m → V,
      (∀ i, N (c i)) → (P ⟨V⟩ (fun i => j (c i)) ↔ P ⟨V⟩ c) := fun hP c hc => by
    obtain ⟨α, hα, h⟩ := exists_Vs_bound c
    exact ld_restr_d0 hj he (hN.Vs_mem hα) (hWt α) (hr α hα ▸ hWt' _) hP c fun i =>
      (mem_sep hN.definable).2 ⟨h i, hc i⟩
  have hmem : ∀ x y, N x → N y → (j x ∈ j y ↔ x ∈ y) := fun x y hx hy =>
    T (P := fun A (c : Fin 2 → A) => c 0 ∈ c 1) (by prove_d0) ![x, y]
      fun i => by fin_cases i <;> assumption
  have hord : ∀ α, IsOrd α → IsOrd (j α) := fun α hα =>
    (T (P := fun A (c : Fin 1 → A) => IsOrd (c 0)) (by prove_d0) ![α]
      fun i => by fin_cases i; exact hN.ord _ hα).2 hα
  have hj' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := fun hf =>
    hj.subst (t := fun _ => _) fun _ => hf
  have hle : ∀ α, IsOrd α → α ⊆ j α := fun α hα => by
    refine IsOrd.induction (P := fun α => α ⊆ j α) (fun α hα ih β hβ => ?_) hα (by
      exact DP.subset (DT.var 0) (hj' (DT.var 0)))
    have hβo := hα.mem hβ
    exact (hβo).mem_of_subset_of_mem (hord α hα) (ih β hβ)
      ((hmem β α (hN.ord _ hβo) (hN.ord _ hα)).2 hβ)
  have hsplit : ∀ {G H : V → V}, (∀ α, IsOrd α → IsOrd (G α)) → (∀ α, IsOrd α → IsOrd (H α)) →
      ∀ Θ, IsLim Θ → (∀ α, α ∈ Θ → G α ∪ H α ∈ Θ) → ∀ α, α ∈ Θ → G α ∈ Θ ∧ H α ∈ Θ :=
    fun hG hH Θ hΘ hcl α hα =>
      ⟨(hG α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inl hz))
        (hcl α hα), (hH α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1
          (fun z hz => mem_union.2 (.inr hz)) (hcl α hα)⟩
  -- the images of the sets `V_Θ ∩ N` that reflect `φ` reflect `φ` for the class `M`
  have key : ∀ {m : ℕ} (φ : L.BoundedFormula Empty m), ∃ G : V → V,
      (DT fun c : Fin 1 → V => G (c 0)) ∧ (∀ α : V, IsOrd α → IsOrd (G α)) ∧
      ∀ Θ : V, IsLim Θ → (∀ α, α ∈ Θ → G α ∈ Θ) → ∀ c : Fin m → V, (∀ i, c i ∈ j (sep (Vs Θ) N)) →
        (RIn (j (sep (Vs Θ) N)) φ c ↔ RC M φ c) := by
    intro m φ
    induction φ with
    | falsum => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
    | equal s t => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
    | rel r ts => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
    | imp φ ψ ih₁ ih₂ =>
      obtain ⟨G, hG, hGo, h1⟩ := ih₁
      obtain ⟨H, hH, hHo, h2⟩ := ih₂
      have hG' := fun {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) => hG.subst (t := fun _ => f) fun _ => hf
      have hH' := fun {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) => hH.subst (t := fun _ => f) fun _ => hf
      refine ⟨fun α => G α ∪ H α, (hG' (DT.var 0)).union (hH' (DT.var 0)),
        fun α hα => (hGo α hα).union (hHo α hα), fun Θ hΘ hcl c hc => ?_⟩
      have key := hsplit hGo hHo Θ hΘ hcl
      exact imp_congr (h1 Θ hΘ (fun α hα => (key α hα).1) c hc)
        (h2 Θ hΘ (fun α hα => (key α hα).2) c hc)
    | @all m φ ih =>
      obtain ⟨G, hG, hGo, h1⟩ := ih
      obtain ⟨H, hH, hHo, h2⟩ := exists_reflecting_op_class hN.definable (∀' φ)
      have hG' := fun {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) => hG.subst (t := fun _ => f) fun _ => hf
      have hH' := fun {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) => hH.subst (t := fun _ => f) fun _ => hf
      have hGH : DT fun c : Fin 1 → V => G (c 0) ∪ H (c 0) := (hG' (DT.var 0)).union (hH' (DT.var 0))
      have hGHo : ∀ α, IsOrd α → IsOrd (G α ∪ H α) := fun α hα => (hGo α hα).union (hHo α hα)
      refine ⟨fun α => G α ∪ H α, hGH, hGHo, fun Θ hΘ hcl c hc => ?_⟩
      have key := hsplit hGo hHo Θ hΘ hcl
      have hsn : ∀ {A : V} {c : Fin m → V} {x : V}, (∀ i, c i ∈ A) → x ∈ A →
          ∀ i, (Fin.snoc c x : Fin (m + 1) → V) i ∈ A := fun hc hx =>
        Fin.lastCases (by simpa using hx) fun i => by simpa using hc i
      constructor
      · intro h3 x hx
        obtain ⟨Θ', hΘ', h4, h5, -⟩ := exists_closed_stage isReg_omega (hΘ.1.union (isOrd_rk x)) hGH hGHo
        have key' := hsplit hGo hHo Θ' hΘ' h5
        have h6 : Θ ⊆ Θ' := hΘ'.1.1 _ (hΘ.1.mem_of_subset_of_mem hΘ'.1
          (fun z hz => mem_union.2 (.inl hz)) h4)
        have h7 : x ∈ j (sep (Vs Θ') N) := by
          rw [hr Θ' hΘ'.1, mem_sep hM.definable]
          exact ⟨(mem_Vs (hord _ hΘ'.1)).2 (hle _ hΘ'.1 _ ((isOrd_rk x).mem_of_subset_of_mem hΘ'.1
            (fun z hz => mem_union.2 (.inr hz)) h4)), hx⟩
        have h8 : sep (Vs Θ) N ⊆ sep (Vs Θ') N := fun z hz => (mem_sep hN.definable).2
          ⟨Vs_mono hΘ.1 hΘ'.1 h6 _ ((mem_sep hN.definable).1 hz).1, ((mem_sep hN.definable).1 hz).2⟩
        have hNW : ∀ i : Fin 2, N (![sep (Vs Θ) N, sep (Vs Θ') N] i) := fun i => by
          fin_cases i
          exacts [hN.Vs_mem hΘ.1, hN.Vs_mem hΘ'.1]
        have h9 : ∀ z, z ∈ j (sep (Vs Θ) N) → z ∈ j (sep (Vs Θ') N) :=
          (T (P := fun A (c : Fin 2 → A) => ∀ z, z ∈ c 0 → z ∈ c 1) (by prove_d0)
            ![sep (Vs Θ) N, sep (Vs Θ') N] hNW).2 h8
        have h10 := (T (ld_ball_fin (n := m) (m := 2) (P := fun A e =>
            RIn (e (Fin.castAdd m 0)) (∀' φ) (fun i => e (Fin.natAdd 2 i)) ↔
              RIn (e (Fin.castAdd m 1)) (∀' φ) fun i => e (Fin.natAdd 2 i))
            ((D0.rIn _ ⟨_, fun _ _ => rfl⟩ fun i => ⟨_, fun _ _ => rfl⟩).iff
              (D0.rIn _ ⟨_, fun _ _ => rfl⟩ fun i => ⟨_, fun _ _ => rfl⟩)) 0)
            ![sep (Vs Θ) N, sep (Vs Θ') N] hNW).2 fun d hd => by
          simp only [Fin.append_left, Fin.append_right]
          exact (h2 Θ hΘ (fun α hα => (key α hα).2) d hd).trans
            (h2 Θ' hΘ' (fun α hα => (key' α hα).2) d fun i => h8 _ (hd i)).symm
        have h11 := h10 c hc
        simp only [Fin.append_left, Fin.append_right] at h11
        have h12 : RIn (j (sep (Vs Θ') N)) (∀' φ) c := h11.1 h3
        exact (h1 Θ' hΘ' (fun α hα => (key' α hα).1) _ (hsn (fun i => h9 _ (hc i)) h7)).1 (h12 x h7)
      · intro h3 x hx
        have hx' : M x := by
          rw [hr Θ hΘ.1, mem_sep hM.definable] at hx
          exact hx.2
        exact (h1 Θ hΘ (fun α hα => (key α hα).1) _ (hsn hc hx)).2 (h3 x hx')
  refine ⟨hj, hjm, fun φ c hc => ?_⟩
  obtain ⟨G, hG, hGo, h1⟩ := key φ
  obtain ⟨H, hH, hHo, h2⟩ := exists_reflecting_op_class hN.definable φ
  have hG' := fun {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) => hG.subst (t := fun _ => f) fun _ => hf
  have hH' := fun {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) => hH.subst (t := fun _ => f) fun _ => hf
  obtain ⟨α₀, hα₀, h3⟩ := exists_Vs_bound c
  obtain ⟨Θ, hΘ, h4, h5, -⟩ := exists_closed_stage isReg_omega hα₀ (G := fun α => G α ∪ H α)
    ((hG' (DT.var 0)).union (hH' (DT.var 0))) fun α hα => (hGo α hα).union (hHo α hα)
  have key' := hsplit hGo hHo Θ hΘ h5
  have h6 : ∀ i, c i ∈ sep (Vs Θ) N := fun i => (mem_sep hN.definable).2
    ⟨Vs_mono hα₀ hΘ.1 (hΘ.1.1 _ h4) _ (h3 i), hc i⟩
  have h7 : ∀ i, j (c i) ∈ j (sep (Vs Θ) N) := fun i =>
    (hmem _ _ (hc i) (hN.Vs_mem hΘ.1)).2 (h6 i)
  rw [← h1 Θ hΘ (fun α hα => (key' α hα).1) _ h7, ← h2 Θ hΘ (fun α hα => (key' α hα).2) _ h6]
  have h8 := (he _ (hN.Vs_mem hΘ.1)).setEmb.rIn φ c h6
  rwa [show (fun i => app (lam (sep (Vs Θ) N) j) (c i)) = fun i => j (c i) from
    funext fun i => app_lam (h6 i) hj] at h8

/-- If the restrictions of `j` to the sets of `N` are elementary embeddings of sets, and
`j(P(x) ∩ N) = P(j(x)) ∩ M` for all `x ∈ N`, then `j(V_α ∩ N) = V_{j(α)} ∩ M` for all ordinals `α`. The
sequence `s = ⟨V_ξ ∩ N : ξ ≤ α⟩` satisfies a bounded recursion with the parameter `P(V_α ∩ N) ∩ N`, and
`j(s)` satisfies the recursion with the parameter `P(j(V_α ∩ N)) ∩ M`. -/
theorem ld_rank_of_power (hjm : ∀ x, N x → M (j x))
    (hp : ∀ x, N x → j (sep (power x) N) = sep (power (j x)) M) {α : V} (hα : IsOrd α) :
    j (sep (Vs α) N) = sep (Vs (j α)) M := by
  have hNm : ∀ {x y : V}, y ∈ sep x N ↔ y ∈ x ∧ N y := mem_sep hN.definable
  have hMm : ∀ {x y : V}, y ∈ sep x M ↔ y ∈ x ∧ M y := mem_sep hM.definable
  have hWt : ∀ α, IsTrans (sep (Vs α) N) := fun α x hx y hy =>
    hNm.2 ⟨ld_isTrans_Vs α x (hNm.1 hx).1 y hy, hN.trans _ _ (hNm.1 hx).2 hy⟩
  -- the image of a transitive set is transitive
  have ht : ∀ x, N x → IsTrans x → IsTrans (j x) := fun x hx hxt => by
    have h1 : IsTrans (sep (power x) N) := fun y hy z hz => by
      have h2 := hNm.1 hy
      exact hNm.2 ⟨mem_power.2 fun w hw => hxt _ (mem_power.1 h2.1 _ hz) _ hw, hN.trans _ _ h2.2 hz⟩
    refine ld_isTrans_of_ext hM.definable (fun v z hz => ?_) h1
      (hp x hx ▸ (he _ (hN.power_mem hx)).setEmb) (hjm x hx)
    by_cases hv : v ∈ z
    · have hv := hM.trans _ _ hz hv
      exact hM.sdiff hz (hM.upair hv hv)
    · have h2 : z \ upair v v = z := ext fun w => by
        rw [mem_sdiff]
        refine ⟨fun h => h.1, fun h => ⟨h, fun h3 => hv ?_⟩⟩
        have h4 : w = v := by simpa using h3
        exact h4 ▸ h
      exact h2.symm ▸ hz
  have T : ∀ {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop}, D0 P → ∀ c : Fin m → V,
      (∀ i, N (c i)) → (P ⟨V⟩ (fun i => j (c i)) ↔ P ⟨V⟩ c) := fun hP c hc => by
    obtain ⟨α, hα, h⟩ := exists_Vs_bound c
    exact ld_restr_d0 hj he (hN.Vs_mem hα) (hWt α) (ht _ (hN.Vs_mem hα) (hWt α)) hP c fun i =>
      hNm.2 ⟨h i, hc i⟩
  have hW : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => sep (Vs (f c)) N := fun hf =>
    DT.sep hf.Vs (hN.dp (DT.var _))
  let s : V := lam (succ α) fun ξ => sep (Vs ξ) N
  have hs : ∀ ξ, ξ ∈ succ α → app s ξ = sep (Vs ξ) N := fun ξ hξ => app_lam hξ (hW (DT.var 0))
  have hsN : N s := by
    have := hN.zfc
    have h1 := hN.emb.map_lam (x := succ ⟨α, hN.ord _ hα⟩) (F := Vs) (F' := fun ξ => sep (Vs ξ) N)
      (fun w hw => ?_) (by prove_def) (hW (DT.var 0))
    · rw [hN.emb.map_succ] at h1
      have h2 : ((lam (succ ⟨α, hN.ord _ hα⟩) Vs : classSub N) : V) = s := h1
      exact h2 ▸ Subtype.property _
    · have hw' : IsOrd (w : V) := hα.succ.mem (by
        have := hN.emb.mem_iff.2 hw
        rwa [hN.emb.map_succ] at this)
      exact ld_Vs_coe hN hw'
  have hα' : IsOrd (j α) := (T (P := fun A (c : Fin 1 → A) => IsOrd (c 0)) (by prove_d0) ![α]
    fun i => by fin_cases i; exact hN.ord _ hα).2 hα
  -- the recursion
  have h1 := (T (P := fun A (c : Fin 5 → A) => c 2 = succ (c 1) ∧ IsFn (c 0) (c 2) ∧
      (∀ η, η ∈ c 2 → ∃ r, r ∈ c 4 ∧ r = app (c 0) η ∧
        ∀ y, y ∈ c 4 → (y ∈ r ↔ ∃ ζ, ζ ∈ η ∧ ∀ z, z ∈ y → z ∈ app (c 0) ζ)) ∧ c 3 = app (c 0) (c 1))
    (by
      refine (D0.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩).and ?_
      prove_d0)
    ![s, α, succ α, sep (Vs α) N, sep (power (sep (Vs α) N)) N] fun i => by
      fin_cases i
      exacts [hsN, hN.ord _ hα, hN.ord _ hα.succ, hN.Vs_mem hα, hN.power_mem (hN.Vs_mem hα)]).2 <| by
    refine ⟨rfl, isFn_lam _ (hW (DT.var 0)), fun η hη => ⟨sep (Vs η) N, ?_, (hs η hη).symm,
      fun y hy => ?_⟩, (hs α (mem_succ.2 (.inr rfl))).symm⟩
    · have hηo := hα.succ.mem hη
      have hηα : η ⊆ α := by
        rcases mem_succ.1 hη with h | h
        · exact hα.1 _ h
        · exact h ▸ Subset.refl _
      exact hNm.2 ⟨mem_power.2 fun z hz => hNm.2
        ⟨Vs_mono hηo hα hηα _ (hNm.1 hz).1, (hNm.1 hz).2⟩, hN.Vs_mem hηo⟩
    · change y ∈ sep (Vs η) N ↔ ∃ ζ, ζ ∈ η ∧ ∀ z, z ∈ y → z ∈ app s ζ
      have hy' := (hNm.1 hy).2
      rw [hNm, and_iff_left hy', mem_Vs']
      refine exists_congr fun ζ => and_congr_right fun hζ => forall_congr' fun z =>
        imp_congr_right fun hz => ?_
      rw [hs ζ (hα.succ.trans hζ hη), hNm, and_iff_left (hN.trans _ _ hy' hz)]
  obtain ⟨h2, h3, h4, h5⟩ : j (succ α) = succ (j α) ∧ IsFn (j s) (j (succ α)) ∧
      (∀ η, η ∈ j (succ α) → ∃ r, r ∈ j (sep (power (sep (Vs α) N)) N) ∧ r = app (j s) η ∧
        ∀ y, y ∈ j (sep (power (sep (Vs α) N)) N) →
          (y ∈ r ↔ ∃ ζ, ζ ∈ η ∧ ∀ z, z ∈ y → z ∈ app (j s) ζ)) ∧
      j (sep (Vs α) N) = app (j s) (j α) := h1
  rw [h2, hp _ (hN.Vs_mem hα)] at h4
  have h6 := ht _ (hN.Vs_mem hα) (hWt α)
  have hW' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => sep (Vs (f c)) M := fun hf =>
    DT.sep hf.Vs (hM.dp (DT.var _))
  have h7 : ∀ η, η ∈ succ (j α) → app (j s) η = sep (Vs η) M := by
    refine mem_induction (P := fun η => η ∈ succ (j α) → app (j s) η = sep (Vs η) M)
      ((DP.mem (DT.var 0) (DT.const _)).imp (DP.eq (by prove_def) (hW' (DT.var 0))))
      fun η ih hη => ext fun y => ?_
    obtain ⟨r, hr, rfl, h8⟩ := h4 η hη
    have h9 := mem_power.1 (hMm.1 hr).1
    have h10 : ∀ y, M y → ((∃ ζ, ζ ∈ η ∧ ∀ z, z ∈ y → z ∈ app (j s) ζ) ↔ y ∈ Vs η) := fun y hy => by
      rw [mem_Vs']
      refine exists_congr fun ζ => and_congr_right fun hζ => forall_congr' fun z =>
        imp_congr_right fun hz => ?_
      rw [ih ζ hζ (hα'.succ.trans hζ hη), hMm, and_iff_left (hM.trans _ _ hy hz)]
    constructor
    · intro hy
      have hyM := hM.trans _ _ (hMm.1 hr).2 hy
      have h11 := (h8 y (hMm.2 ⟨mem_power.2 (h6 _ (h9 _ hy)), hyM⟩)).1 hy
      exact hMm.2 ⟨(h10 y hyM).1 h11, hyM⟩
    · intro hy
      obtain ⟨hy1, hyM⟩ := hMm.1 hy
      obtain ⟨ζ, hζ, h11⟩ := (h10 y hyM).2 hy1
      obtain ⟨r', hr', h12, -⟩ := h4 ζ (hα'.succ.trans hζ hη)
      refine (h8 y (hMm.2 ⟨mem_power.2 fun z hz => ?_, hyM⟩)).2 ⟨ζ, hζ, h11⟩
      exact mem_power.1 (hMm.1 hr').1 _ (h12 ▸ h11 z hz)
  rw [h5, h7 _ (mem_succ.2 (.inr rfl))]

end

end ZFC

end Woodin2019
