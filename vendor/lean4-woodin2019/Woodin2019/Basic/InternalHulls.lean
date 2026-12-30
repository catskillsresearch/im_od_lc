module

public import SetModel.Embeddings.Relativization
public import SetModel.Determinacy.CodingStep
public import SetModel.Determinacy.ContinuouslyIllfounded

/-!
# The Löwenheim-Skolem theorem for the internal satisfaction relation

`IsElemSub Y M` says that `(Y, ∈)` is an elementary substructure of `(M, ∈)`, with respect to the
satisfaction relation of the universe, and `IsElemSubP Y M P` is the version with a predicate.

* `exists_isElemSub`: a small subset of a set `M` is contained in a small elementary substructure.
* `exists_isElemSubP`: the version for `(M, ∈, P)`.
* `twoPred P Q`: a predicate that codes the two predicates `P` and `Q`.
* `isElemSub_map`: end embeddings of models of set theory preserve `IsElemSub`.
* `IsElemSub.isExt`: an elementary substructure of a transitive set is extensional.
* `IsElemSub.inter_mem`: it is closed under intersections that belong to the transitive set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- An elementary substructure of a nonempty set satisfies the criterion of Tarski and Vaught. -/
theorem IsElemSub.tv {X M : V} (h : IsElemSub X M) (h0 : ∃ x, x ∈ X) : TV X M := .of_sat h.1 h0 h.2

/-- An elementary substructure of a transitive set is extensional. -/
theorem IsElemSub.isExt {X M : V} (h : IsElemSub X M) (hM : IsTrans M) : IsExt X :=
  fun x y hx => (h.tv ⟨x, hx⟩).isExt hM x y hx

/-- An elementary substructure of a transitive set `M` contains the intersection of two of its elements,
if the intersection belongs to `M`. -/
theorem IsElemSub.inter_mem {X M x y : V} (h : IsElemSub X M) (hM : IsTrans M) (hx : x ∈ X)
    (hy : y ∈ X) (hxy : x ∩ y ∈ M) : x ∩ y ∈ X := by
  obtain ⟨φ, hφ, h1⟩ : D0 fun (A : ZModel.{u}) (c : Fin 3 → A) =>
      (∀ u, u ∈ c 2 → u ∈ c 0 ∧ u ∈ c 1) ∧ ∀ u, u ∈ c 0 → u ∈ c 1 → u ∈ c 2 :=
    .and (.ball ⟨_, fun _ _ => rfl⟩ (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
      (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
  have key : ∀ z, z ∈ M → (RIn M φ (Fin.snoc ![x, y] z) ↔ z = x ∩ y) := fun z hz => by
    refine (rIn_iff_of_delta0 hM hφ fun j => ?_).trans ((h1 ⟨V⟩ _).symm.trans ?_)
    · fin_cases j
      exacts [h.1 _ hx, h.1 _ hy, hz]
    · change ((∀ u, u ∈ z → u ∈ x ∧ u ∈ y) ∧ ∀ u, u ∈ x → u ∈ y → u ∈ z) ↔ _
      constructor
      · exact fun h2 => SetModel.ext fun u =>
          ⟨fun hu => mem_inter.2 (h2.1 u hu), fun hu => h2.2 u (mem_inter.1 hu).1 (mem_inter.1 hu).2⟩
      · rintro rfl
        exact ⟨fun u hu => mem_inter.1 hu, fun u h3 h4 => mem_inter.2 ⟨h3, h4⟩⟩
  obtain ⟨z, hz, h2⟩ := (h.tv ⟨x, hx⟩).exists_mem φ (c := ![x, y])
    (forall_vecCons hx (forall_vecCons hy forall_vecEmpty)) ⟨_, hxy, (key _ hxy).2 rfl⟩
  exact (key z (h.1 _ hz)).1 h2 ▸ hz

end SetModel

namespace Woodin2019

universe u

section EndEmb

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

/-- An end embedding maps elementary substructures to elementary substructures. -/
theorem isElemSub_map (e : EndEmb W U) {X M : W} (h : SetModel.IsElemSub X M) :
    SetModel.IsElemSub (e X) (e M) := by
  refine ⟨e.subset_iff.2 h.1, fun c hc s hs => ?_⟩
  rw [← e.map_Vs_omega] at hc
  rw [← e.map_FinSeq] at hs
  obtain ⟨c, hc', rfl⟩ := e.mem_map.1 hc
  obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
  rw [← e.map_Sat, ← e.map_Sat, e.mem_iff, e.mem_iff]
  exact h.2 c hc' s hs'

end EndEmb



variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- A predicate that codes the two predicates `P` and `Q`: the element `⟨0, x⟩` stands for `x ∈ P`, and the
element `⟨1, x⟩` for `x ∈ Q`. -/
noncomputable def twoPred (P Q : V) : V := prod (succ ∅) P ∪ prod (upair (succ ∅) (succ ∅)) Q

@[defn] protected theorem DT.twoPred {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => twoPred (f c) (g c) := by unfold Woodin2019.twoPred; prove_def

theorem mem_twoPred_left {P Q x : V} : opair ∅ x ∈ twoPred P Q ↔ x ∈ P := by
  rw [twoPred, mem_union, opair_mem_prod, opair_mem_prod, mem_upair, or_self]
  refine ⟨fun h => h.elim (·.2) fun h => (succ_ne_empty _ h.1.symm).elim, fun h => .inl
    ⟨mem_succ.2 (.inr rfl), h⟩⟩

theorem mem_twoPred_right {P Q x : V} : opair (succ ∅) x ∈ twoPred P Q ↔ x ∈ Q := by
  rw [twoPred, mem_union, opair_mem_prod, opair_mem_prod, mem_upair, or_self]
  refine ⟨fun h => h.elim (fun h => (mem_irrefl _ h.1).elim) (·.2), fun h => .inr ⟨rfl, h⟩⟩

end ZF

variable [IsZFC V]

theorem sizeLt_upair {κ : V} (hκ : SmallCard κ) (x y : V) : SizeLt (upair x y) κ :=
  SmallCard.subset (fun _ hz => mem_union.2 ((mem_upair.1 hz).imp (fun h => mem_upair.2 (.inl h))
    fun h => mem_upair.2 (.inl h))) (hκ.union (hκ.singleton x) (hκ.singleton y))

/-- **The Löwenheim-Skolem theorem**, for the internal satisfaction relation. Let `κ` be an uncountable
regular cardinal. A subset of `M` of size less than `κ` is contained in an elementary substructure of
`(M, ∈)` of size less than `κ`. -/
theorem exists_isElemSub {κ M S : V} (hκ : SmallCard κ) (hSM : S ⊆ M) (hS : SizeLt S κ) :
    ∃ Y, S ⊆ Y ∧ SizeLt Y κ ∧ IsElemSub Y M := by
  -- the function that chooses the counterexamples
  obtain ⟨W, -, hW⟩ := exists_fn (R := fun p y => y ∈ M ∧ snoc (psnd p) y ∉ Sat M (pfst p))
    (sep (prod (Vs omega) (FinSeq M)) fun p => ∃ y, y ∈ M ∧ snoc (psnd p) y ∉ Sat M (pfst p))
    fun p hp => ((mem_sep).1 hp).2
  let F : V → V → V := fun x y => upair (snoc x y) (app W (opair x y))
  have hF : DT fun c : Fin 2 → V => F (c 0) (c 1) := by
    change DT fun c : Fin 2 → V => upair (snoc (c 0) (c 1)) (app W (opair (c 0) (c 1))); prove_def
  let T := clo F (S ∪ Vs omega)
  have hTS : S ∪ Vs omega ⊆ T := subset_clo hF
  have hT : ∀ x y, x ∈ T → y ∈ T → snoc x y ∈ T ∧ app W (opair x y) ∈ T := fun x y hx hy =>
    ⟨clo_closed hF hx hy _ (mem_upair.2 (.inl rfl)), clo_closed hF hx hy _ (mem_upair.2 (.inr rfl))⟩
  -- the finite sequences of elements of `T`
  have hseq : ∀ k, k ∈ (omega : V) → ∀ s, IsFunc s k (T ∩ M) → s ∈ T := fun k hk => by
    refine omega_induction (P := fun k => ∀ s, IsFunc s k (T ∩ M) → s ∈ T) (by prove_def)
      (fun s hs => ?_) (fun k hk ih s hs => ?_) hk
    · have h1 : s = ∅ := eq_empty_iff.2 fun z hz => by
        obtain ⟨a, b, ha, -, -⟩ := mem_prod.1 (hs.1 z hz)
        exact notMem_empty _ ha
      exact h1 ▸ hTS _ (mem_union.2 (.inr (ord_mem_Vs isLim_omega empty_mem_omega)))
    · have hks : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
      have hk' : k ∈ succ k := mem_succ.2 (.inr rfl)
      have h1 := hs.rst hks
      have h2 := hs.app_mem hk'
      have h3 := isFunc_snoc h1 h2
      have h4 : s = snoc (rst s k) (app s k) := hs.ext h3 fun i hi => by
        rcases mem_succ.1 hi with hi | rfl
        · rw [app_snoc_of_mem h1 h2 hi, hs.app_rst hks hi]
        · rw [app_snoc_last h1 h2]
      rw [h4]
      exact (hT _ _ (ih _ h1) (mem_inter.1 h2).1).1
  refine ⟨T ∩ M, fun x hx => mem_inter.2 ⟨hTS x (mem_union.2 (.inl hx)), hSM x hx⟩,
    SmallCard.subset (fun x hx => (mem_inter.1 hx).1) (sizeLt_clo hF hκ (hκ.union hS
      (hκ.of_countable Vs_omega_leC)) fun x y _ _ => ?_), fun x hx => (mem_inter.1 hx).2,
    mem_Sat_iff_of_witness (fun x hx => (mem_inter.1 hx).2) fun c hc s hs ⟨y, hy, h1⟩ => ?_⟩
  · exact sizeLt_upair hκ _ _
  · obtain ⟨k, hk, hsk⟩ := mem_FinSeq.1 hs
    have h2 := hW (opair c s) ((mem_sep).2 ⟨opair_mem_prod.2 ⟨hc, FinSeq_mono
      (fun x hx => (mem_inter.1 hx).2) s hs⟩, y, hy, by simpa using h1⟩)
    rw [pfst_opair, psnd_opair] at h2
    exact ⟨_, mem_inter.2 ⟨(hT _ _ (hTS _ (mem_union.2 (.inr hc))) (hseq k hk s hsk)).2, h2.1⟩, h2.2⟩

/-- **The Löwenheim-Skolem theorem** for a structure `(M, ∈, P)`. -/
theorem exists_isElemSubP {κ M P S : V} (hκ : SmallCard κ) (h0 : ∅ ∈ M) (hPM : P ⊆ M) (hSM : S ⊆ M)
    (hS : SizeLt S κ) : ∃ Y, S ⊆ Y ∧ SizeLt Y κ ∧ IsElemSubP Y M P := by
  -- an elementary substructure of a transitive set that contains `M` and `P`
  let B := tc (upair M P)
  have hB : IsTrans B := isTrans_tc _
  have hMB : M ∈ B := subset_tc _ _ (mem_upair.2 (.inl rfl))
  have hPB : P ∈ B := subset_tc _ _ (mem_upair.2 (.inr rfl))
  obtain ⟨Y, h1, h2, h3⟩ := exists_isElemSub (M := B) (S := S ∪ (upair M P ∪ upair ∅ ∅)) hκ
    (fun x hx => by
      rcases mem_union.1 hx with hx | hx
      · exact hB _ hMB _ (hSM x hx)
      · rcases mem_union.1 hx with hx | hx
        · exact subset_tc _ _ hx
        · rw [mem_upair, or_self] at hx
          exact hx ▸ hB _ hMB _ h0)
    (hκ.union hS (hκ.union (sizeLt_upair hκ _ _) (hκ.singleton _)))
  have hM : M ∈ Y := h1 _ (mem_union.2 (.inr (mem_union.2 (.inl (mem_upair.2 (.inl rfl))))))
  have hP : P ∈ Y := h1 _ (mem_union.2 (.inr (mem_union.2 (.inl (mem_upair.2 (.inr rfl))))))
  have h0' : ∅ ∈ Y := h1 _ (mem_union.2 (.inr (mem_union.2 (.inr (mem_upair.2 (.inl rfl))))))
  exact ⟨Y ∩ M, fun x hx => mem_inter.2 ⟨h1 x (mem_union.2 (.inl hx)), hSM x hx⟩,
    SmallCard.subset (fun x hx => (mem_inter.1 hx).1) h2,
    (h3.isElemSubP h0' hP (hB _ hPB)).inter h0' h0 hM (hB _ hMB) hPM⟩

end Woodin2019
