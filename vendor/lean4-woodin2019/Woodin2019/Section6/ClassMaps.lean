module

public import DerivedModel.Basic.SigmaOne
public import Woodin2019.Basic.InnerModels
public import Woodin2019.Section1.InnerModelsEmbeddings
public import SetModel.SetTheory.LevyLevels

/-!
# Absolute functions, inner models and embeddings of classes

A function whose graph is `Σ₁` in all models of ZF (`S1T f`) has the same values in a universe and in
its transitive classes, and it commutes with elementary embeddings between inner models. The same holds
for the `Δ₁` relations (`D1 P`).

* `S1T.ran`, `S1T.fins`, `S1T.inter`, `S1T.sdiff`: more functions whose graph is `Σ₁`.
* `S1T.map_endEmb`, `D1.map_endEmb`: absoluteness for end embeddings.
* `IsInnerModel.s1T_mem`: an inner model is closed under the functions `f` with `S1T f`.
* `IsClassEmb.isInnerModel`: a transitive class in which an inner model embeds is an inner model.
* `IsClassEmb.map_s1T`, `IsClassEmb.d1_iff`: an elementary embedding `j : N → M` commutes with them.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace SetModel

variable {n : ℕ} {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

theorem S1.map_endEmb {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : S1 P) (e : EndEmb W U)
    (c : Fin n → W) (hc : P ⟨W⟩ c) : P ⟨U⟩ fun i => e (c i) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact (h _ _).2 (e.realize_sigma1 hφ c ((h _ _).1 hc))

/-- An end embedding commutes with the functions whose graph is `Σ₁`. -/
theorem S1T.map_endEmb {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (e : EndEmb W U)
    (c : Fin n → W) : e (f ⟨W⟩ c) = f ⟨U⟩ fun i => e (c i) := by
  have h := S1.map_endEmb hf e (Fin.snoc c (f ⟨W⟩ c)) (by simp)
  have h2 : (Fin.init fun i => e ((Fin.snoc c (f ⟨W⟩ c) : Fin (n + 1) → W) i)) = fun i => e (c i) :=
    funext fun i => by simp [Fin.init]
  rw [h2] at h
  simpa using h

/-- The `Δ₁` relations are absolute for end embeddings. -/
theorem D1.map_endEmb {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D1 P) (e : EndEmb W U)
    (c : Fin n → W) : P ⟨U⟩ (fun i => e (c i)) ↔ P ⟨W⟩ c :=
  ⟨fun h1 => by_contra fun h2 => S1.map_endEmb h.neg e c h2 h1, h.pos.map_endEmb e c⟩

section Terms

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem S1T.inter (hf : S1T f) (hg : S1T g) : S1T fun A c => f A c ∩ g A c := by
  have hg' := hg.comp_init
  exact (by prove_s1 : S1T fun A c => SetModel.sep (f A c) fun x => x ∈ g A c).congr fun A c =>
    SetModel.ext fun x => by rw [mem_inter, mem_sep]

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.inter ?_ ?_)

theorem S1T.sdiff (hf : S1T f) (hg : S1T g) : S1T fun A c => f A c \ g A c := by
  have hg' := hg.comp_init
  exact (by prove_s1 : S1T fun A c => SetModel.sep (f A c) fun x => ¬ x ∈ g A c).congr fun A c =>
    SetModel.ext fun x => by rw [mem_sdiff, mem_sep]

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.sdiff ?_ ?_)

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.prod ?_ ?_)

/-- The range of a relation. -/
theorem S1T.ran (hf : S1T f) : S1T fun A c => ran (f A c) := by
  have hf' := hf.comp_init
  have h : S1T fun A c =>
      SetModel.sep (SetModel.sUnion (SetModel.sUnion (f A c))) fun b =>
        ∃ a, a ∈ SetModel.sUnion (SetModel.sUnion (f A c)) ∧ SetModel.opair a b ∈ f A c := by
    have hf'' := hf'.comp_init
    prove_s1
  refine h.congr fun A c => SetModel.ext fun b => ?_
  rw [mem_ran, mem_sep]
  exact ⟨fun ⟨a, hb⟩ => ⟨mem_sUnion_sUnion_right hb, a, mem_sUnion_sUnion_left hb, hb⟩,
    fun ⟨_, a, _, hb⟩ => ⟨a, hb⟩⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.ran ?_)

end Terms

/-! ### Finite sets and finite sequences -/

section Fins

variable {V : Type u} [L.Structure V] [IsZF V] {X s t x : V}

theorem ran_snoc (s x : V) : ran (snoc s x) = ran s ∪ upair x x := SetModel.ext fun y => by
  rw [mem_ran, mem_union, mem_ran, mem_upair, or_self]
  constructor
  · rintro ⟨a, h⟩
    rcases mem_union.1 h with h | h
    · exact .inl ⟨a, h⟩
    · rw [mem_upair, or_self] at h
      exact .inr (opair_inj.1 h).2
  · rintro (⟨a, h⟩ | rfl)
    · exact ⟨a, mem_union.2 (.inl h)⟩
    · exact ⟨dom s, mem_union.2 (.inr (mem_upair.2 (.inl rfl)))⟩

theorem ran_mem_fins_of_mem_FinSeq (hs : s ∈ FinSeq X) : ran s ∈ fins X := by
  obtain ⟨k, hk, h⟩ := mem_FinSeq.1 hs
  exact ran_mem_fins hk h

/-- Every finite set is the range of a finite sequence. -/
theorem exists_ran_eq (hs : s ∈ fins X) : ∃ t, t ∈ FinSeq X ∧ ran t = s := by
  refine fins_induction (P := fun s => ∃ t, t ∈ FinSeq X ∧ ran t = s)
    ⟨∅, empty_mem_FinSeq X, eq_empty_iff.2 fun z hz => ?_⟩ ?_ hs
  · obtain ⟨a, ha⟩ := mem_ran.1 hz
    exact notMem_empty _ ha
  · rintro _ x - hx ⟨t, ht, rfl⟩
    exact ⟨snoc t x, snoc_mem_FinSeq ht hx, ran_snoc t x⟩

theorem fins_eq_repl (X : V) : fins X = repl (FinSeq X) ran := SetModel.ext fun s => by
  rw [mem_repl]
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := exists_ran_eq hs
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ran_mem_fins_of_mem_FinSeq ht

end Fins

/-- The set of the finite subsets. -/
theorem S1T.fins {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) :
    S1T fun A c => fins (f A c) :=
  (by prove_s1 : S1T fun A c => SetModel.repl (SetModel.FinSeq (f A c)) SetModel.ran).congr
    fun _ _ => fins_eq_repl _

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.fins ?_)

end SetModel

namespace Woodin2019.IsInnerModel

variable {V : Type u} [L.Structure V] [IsZF V] {N : V → Prop} {n : ℕ}

/-- An inner model is closed under the functions whose graph is `Σ₁`. -/
theorem s1T_mem (hN : IsInnerModel N) {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f)
    (c : Fin n → V) (hc : ∀ i, N (c i)) : N (f ⟨V⟩ c) := by
  have := hN.zfc
  exact hf.map_endEmb hN.emb (fun i => ⟨c i, hc i⟩) ▸ Subtype.property _

/-- `s1T_mem` for a function of four variables. -/
theorem s1T_mem₄ (hN : IsInnerModel N) {F : ∀ A : ZModel.{u}, A → A → A → A → A}
    (hF : S1T fun A (c : Fin 4 → A) => F A (c 0) (c 1) (c 2) (c 3)) {a b c d : V} (ha : N a)
    (hb : N b) (hc : N c) (hd : N d) : N (F ⟨V⟩ a b c d) :=
  hN.s1T_mem hF ![a, b, c, d] fun i => by fin_cases i <;> assumption

end Woodin2019.IsInnerModel

namespace Woodin2019.IsClassEmb

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {n : ℕ}

/-- An elementary embedding between inner models commutes with the functions whose graph is `Σ₁`. -/
theorem map_s1T (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (c : Fin n → V) (hc : ∀ i, N (c i)) :
    j (f ⟨V⟩ c) = f ⟨V⟩ fun i => j (c i) := by
  have := hN.zfc
  have := hM.zfc
  have h1 := congrArg Subtype.val (hf.ut.map_eq (ldEmb h) fun i => ⟨c i, hc i⟩)
  have h2 := hf.map_endEmb hN.emb fun i => ⟨c i, hc i⟩
  have h3 := hf.map_endEmb hM.emb fun i => ldEmb h ⟨c i, hc i⟩
  exact (congrArg j h2.symm).trans (h1.trans h3)

/-- `map_s1T` for a function of four variables. -/
theorem map_s1T₄ (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    {F : ∀ A : ZModel.{u}, A → A → A → A → A}
    (hF : S1T fun A (c : Fin 4 → A) => F A (c 0) (c 1) (c 2) (c 3)) {a b c d : V} (ha : N a)
    (hb : N b) (hc : N c) (hd : N d) : j (F ⟨V⟩ a b c d) = F ⟨V⟩ (j a) (j b) (j c) (j d) :=
  h.map_s1T hN hM hF ![a, b, c, d] fun i => by fin_cases i <;> assumption

/-- An elementary embedding between inner models preserves the `Δ₁` relations. -/
theorem d1_iff (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D1 P) (c : Fin n → V) (hc : ∀ i, N (c i)) :
    P ⟨V⟩ (fun i => j (c i)) ↔ P ⟨V⟩ c := by
  have := hN.zfc
  have := hM.zfc
  have h1 := (UP.map_iff (S1.up hP.pos) (ldEmb h) fun i => ⟨c i, hc i⟩)
  exact (hP.map_endEmb hM.emb fun i => ldEmb h ⟨c i, hc i⟩).trans
    (h1.trans (hP.map_endEmb hN.emb fun i => ⟨c i, hc i⟩).symm)

section

variable (h : IsClassEmb j N M) (hN : IsInnerModel N)

include h hN

/-- If an inner model `N` is elementarily embedded in a transitive class `M`, then `M` is an inner
model. -/
theorem isInnerModel (hd : DP fun c : Fin 1 → V => M (c 0)) (ht : ∀ x y, M x → y ∈ x → M y) :
    IsInnerModel M := by
  have := hN.zfc
  have hz : IsZFC (classSub M) := by
    have h1 : classSub M ⊨ ZFC := ((ldEmb h).theory_model_iff ZFC).1 models_ZFC
    infer_instance
  have hj : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := fun hf =>
    h.def_j.subst (t := fun _ => _) fun _ => hf
  let e : EndEmb (classSub M) V := classEmb ht
  have hO : ∀ α, IsOrd α → IsOrd (j α) := fun α hα => by
    have h1 := (hN.emb.isOrd_iff (x := ⟨α, hN.ord _ hα⟩)).1 hα
    have h2 := (UP.map_iff (P := fun A (c : Fin 1 → A) => IsOrd (c 0)) (by prove_up) (ldEmb h)
      ![⟨α, hN.ord _ hα⟩]).2 h1
    exact e.isOrd_iff.2 h2
  have hm : ∀ x y, N x → N y → x ∈ y → j x ∈ j y := fun x y hx hy hxy =>
    coe_mem_coe.2 ((UP.map_iff (P := fun A (c : Fin 2 → A) => c 0 ∈ c 1) (by prove_up) (ldEmb h)
      ![⟨x, hx⟩, ⟨y, hy⟩]).2 (coe_mem_coe.1 hxy))
  have hle : ∀ α, IsOrd α → α ⊆ j α := fun α hα => by
    refine IsOrd.induction (P := fun α => α ⊆ j α) (fun α hα ih β hβ => ?_) hα
      (DP.subset (DT.var 0) (hj (DT.var 0)))
    have hβ' := hα.mem hβ
    exact hβ'.mem_of_subset_of_mem (hO α hα) (ih β hβ) (hm β α (hN.ord _ hβ') (hN.ord _ hα) hβ)
  refine ⟨hd, ht, fun α hα => ?_, hz⟩
  have h1 := hle _ hα.succ α (mem_succ.2 (.inr rfl))
  exact ht _ _ (h.mem _ (hN.ord _ hα.succ)) h1

end

section

variable (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)

include h hN hM

theorem mem_iff {x y : V} (hx : N x) (hy : N y) : j x ∈ j y ↔ x ∈ y := ld_emb_mem hN hM h hx hy

theorem inj {x y : V} (hx : N x) (hy : N y) : j x = j y ↔ x = y := ld_emb_inj hN hM h hx hy

theorem subset_iff {x y : V} (hx : N x) (hy : N y) : j x ⊆ j y ↔ x ⊆ y :=
  h.d1_iff hN hM (P := fun A (c : Fin 2 → A) => c 0 ⊆ c 1) (by prove_s1) ![x, y]
    fun i => by fin_cases i <;> assumption

theorem isOrd_iff {x : V} (hx : N x) : IsOrd (j x) ↔ IsOrd x :=
  h.d1_iff hN hM (P := fun A (c : Fin 1 → A) => IsOrd (c 0)) (by prove_s1) ![x]
    fun i => by fin_cases i; exact hx

theorem subset_map {α : V} (hα : IsOrd α) : α ⊆ j α := by
  have hj : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := fun hf =>
    h.def_j.subst (t := fun _ => _) fun _ => hf
  refine IsOrd.induction (P := fun α => α ⊆ j α) (fun α hα ih β hβ => ?_) hα
    (DP.subset (DT.var 0) (hj (DT.var 0)))
  have hβ' := hα.mem hβ
  exact hβ'.mem_of_subset_of_mem ((h.isOrd_iff hN hM (hN.ord _ hα)).2 hα) (ih β hβ)
    ((h.mem_iff hN hM (hN.ord _ hβ') (hN.ord _ hα)).2 hβ)

theorem map_app {f x : V} (hf : N f) (hx : N x) : j (app f x) = app (j f) (j x) :=
  h.map_s1T hN hM (f := fun A (c : Fin 2 → A) => app (c 0) (c 1)) (by prove_s1) ![f, x]
    fun i => by fin_cases i <;> assumption

/-- An elementary embedding is the identity on the finite subsets of a set of fixed points. -/
theorem map_fins {η s : V} (hη : N η) (hfix : ∀ ξ, ξ ∈ η → j ξ = ξ) (hs : s ∈ fins η) : j s = s := by
  have hj := h.def_j
  refine fins_induction (P := fun s => j s = s) (ld_emb_empty hN hM h)
    (fun s x hs hx ih => ?_) hs
  have hx' := hN.trans _ _ hη hx
  have hs' := hN.trans _ _ (hN.fins hη) hs
  rw [ld_emb_union hN hM h hs' (hN.upair hx' hx'), ld_emb_upair hN hM h hx' hx', hfix x hx, ih]

end

end Woodin2019.IsClassEmb
