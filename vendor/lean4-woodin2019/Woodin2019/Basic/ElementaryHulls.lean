module

public import SetModel.SetTheory.RankAlgebra
public import SetModel.Embeddings.ClassEmbeddings

/-!
# Small elementary substructures of sets and their collapses

* `exists_elementary_hull`: the downward Löwenheim-Skolem theorem in a model of ZFC, for all formulas of the
  metatheory at once.
* `rIn_repl_col`: the transitive collapse of an extensional set preserves truth.
* `exists_transitive_hull`: a small subset of a transitive set `M` is contained, up to collapse, in a small
  transitive set with the same truths as `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

theorem mem_repl_col {Y y : V} : y ∈ repl Y (col Y) ↔ ∃ x, x ∈ Y ∧ y = col Y x := by rw [mem_repl]

/-- The collapse of an extensional set preserves truth. -/
theorem rIn_repl_col {Y : V} (hY : IsExt Y) : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V),
    (∀ i, c i ∈ Y) → (RIn (repl Y (col Y)) φ (fun i => col Y (c i)) ↔ RIn Y φ c)
  | _, .falsum, _, _ => Iff.rfl
  | n, .equal s t, c, hc => by
      have ht : ∀ t : L.Term (Empty ⊕ Fin n), ∃ i, ∀ c : Fin n → V, tv t c = c i := fun t => by
        cases t with
        | var x => cases x with
          | inl x => exact x.elim
          | inr i => exact ⟨i, fun _ => rfl⟩
        | func f _ => exact f.elim
      obtain ⟨i, hi⟩ := ht s
      obtain ⟨j, hj⟩ := ht t
      change tv s _ = tv t _ ↔ tv s c = tv t c
      rw [hi, hj, hi, hj]
      exact ⟨hY.col_inj (hc i) (hc j), congrArg _⟩
  | n, .rel (l := l) r ts, c, hc => by
      have ht : ∀ t : L.Term (Empty ⊕ Fin n), ∃ i, ∀ c : Fin n → V, tv t c = c i := fun t => by
        cases t with
        | var x => cases x with
          | inl x => exact x.elim
          | inr i => exact ⟨i, fun _ => rfl⟩
        | func f _ => exact f.elim
      choose g hg using fun i => ht (ts i)
      change ARel r (fun i => tv (ts i) _) ↔ ARel r fun i => tv (ts i) c
      simp only [hg]
      cases r
      exact hY.col_mem_iff (hc _)
  | _, .imp φ ψ, c, hc => imp_congr (rIn_repl_col hY φ c hc) (rIn_repl_col hY ψ c hc)
  | n, .all φ, c, hc => by
      have h1 : ∀ x : V, (Fin.snoc (fun i => col Y (c i)) (col Y x) : Fin (n + 1) → V) =
          fun i => col Y ((Fin.snoc c x : Fin (n + 1) → V) i) := fun x => by
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      have h2 : ∀ x, x ∈ Y → ∀ i, (Fin.snoc c x : Fin (n + 1) → V) i ∈ Y := fun x hx i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hx
        · simpa using hc i
      constructor
      · intro h x hx
        have h3 := h (col Y x) (mem_repl_col.2 ⟨x, hx, rfl⟩)
        rw [h1] at h3
        exact (rIn_repl_col hY φ _ (h2 x hx)).1 h3
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := mem_repl_col.1 hy
        rw [h1]
        exact (rIn_repl_col hY φ _ (h2 x hx)).2 (h x hx)

theorem isTrans_repl_col (Y : V) : IsTrans (repl Y (col Y)) := fun y hy z hz => by
  obtain ⟨x, -, rfl⟩ := mem_repl_col.1 hy
  obtain ⟨w, -, hw, rfl⟩ := mem_col.1 hz
  exact mem_repl_col.2 ⟨w, hw, rfl⟩

end ZF

section ZFC

variable [IsZFC V]

/-- **The downward Löwenheim-Skolem theorem.** Let `κ` be an uncountable regular cardinal. A nonempty subset
`S` of a set `M` with `|S| < κ` is contained in a subset `Y` of `M` with `|Y| < κ` in which every formula has
the same truth value as in `M`. -/
theorem exists_elementary_hull {κ M S : V} (hκ : SmallCard κ) (hS : S ⊆ M) (hS0 : ∃ x, x ∈ S)
    (hSκ : SizeLt S κ) : ∃ Y, S ⊆ Y ∧ Y ⊆ M ∧ SizeLt Y κ ∧ (IsTrans M → IsExt Y) ∧
      ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V), (∀ i, c i ∈ Y) →
        (RIn Y φ c ↔ RIn M φ c) := by
  obtain ⟨l, g, hl, hc, hB⟩ := exists_isAlg_mem M
  have hMl := isTrans_Vs hl.1 _ hc
  have hX := isElem_Hull hB (fun x hx => hMl x (hS x hx)) hS0
  have hXκ := sizeLt_Hull (B := Vs l) (g := g) (c := M) hκ hSκ
  have hSX : S ⊆ Hull (Vs l) g M S := subset_Hull
  generalize Hull (Vs l) g M S = X at hX hXκ hSX
  have hX' := isElem_iff.1 hX
  refine ⟨X ∩ M, fun x hx => mem_inter.2 ⟨hSX x hx, hS x hx⟩, fun x hx => (mem_inter.1 hx).2,
    SmallCard.subset (fun x hx => (mem_inter.1 hx).1) hXκ, fun hM x y hx hy h => ?_, ?_⟩
  · -- extensionality
    by_contra hne
    have h1 : ∃ u, u ∈ Vs l ∧ (u ∈ M ∧ ¬ (u ∈ x ↔ u ∈ y)) := by
      by_contra hcon
      push Not at hcon
      have hx' := (mem_inter.1 hx).2
      have hy' := (mem_inter.1 hy).2
      refine hne (ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩)
      · exact (hcon u (hMl u (hM x hx' u hu)) (hM x hx' u hu)).1 hu
      · exact (hcon u (hMl u (hM y hy' u hu)) (hM y hy' u hu)).2 hu
    have hP : SkP (Vs l) g M fun z => psnd z ∈ M ∧ ¬ (psnd z ∈ pfst (pfst z) ↔ psnd z ∈ psnd (pfst z)) :=
      (SkP.mem hB (.snd hB .id) .const).and hB (.not hB
        ((SkP.mem hB (.snd hB .id) (.fst hB (.fst hB .id))).iff hB
          (SkP.mem hB (.snd hB .id) (.snd hB (.fst hB .id)))))
    obtain ⟨u, hu, hu', h2⟩ := hX'.exists_mem hB
      (P := fun z u => u ∈ M ∧ ¬ (u ∈ pfst z ↔ u ∈ psnd z)) (x := opair x y) hP
      (hX'.opair _ _ (mem_inter.1 hx).1 (mem_inter.1 hy).1) (by simpa using h1)
    rw [pfst_opair, psnd_opair] at h2
    exact h2 (h u (mem_inter.2 ⟨hu, hu'⟩))
  · intro n φ
    induction φ with
    | falsum => exact fun _ _ => Iff.rfl
    | equal => exact fun _ _ => Iff.rfl
    | rel => exact fun _ _ => Iff.rfl
    | imp φ ψ h1 h2 => exact fun c hc => imp_congr (h1 c hc) (h2 c hc)
    | @all n φ ih =>
      intro c hc
      have h2 : ∀ x, x ∈ X ∩ M → ∀ i, (Fin.snoc c x : Fin (n + 1) → V) i ∈ X ∩ M := fun x hx i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hx
        · simpa using hc i
      refine ⟨fun h => ?_, fun h x hx => (ih _ (h2 x hx)).2 (h x (mem_inter.1 hx).2)⟩
      by_contra hcon
      have hcon : ∃ x, x ∈ M ∧ ¬ RIn M φ (Fin.snoc c x) := by
        by_contra h3
        exact hcon fun x hx => not_not.1 fun h4 => h3 ⟨x, hx, h4⟩
      obtain ⟨e, he⟩ := hX'.nonempty
      obtain ⟨v, hv, hv'⟩ := exists_tup_proj hB e n
      have hP : SkP (Vs l) g M fun z => psnd z ∈ M ∧
          ¬ RIn M φ fun i => (Fin.snoc (fun i z => v i (pfst z)) psnd : Fin (n + 1) → V → V) i z :=
        (SkP.mem hB (.snd hB .id) .const).and hB (.not hB (SkP.rIn hB φ .const fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using SkF.snd hB .id
          · simpa using (hv i).comp hB (.fst hB .id)))
      have key : ∀ z : V, (fun i => (Fin.snoc (fun i z => v i (pfst z)) psnd : Fin (n + 1) → V → V) i
          z) = Fin.snoc (fun i => v i (pfst z)) (psnd z) := fun z => by
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      obtain ⟨u, hu, hu', h4⟩ := hX'.exists_mem hB (P := fun z u => u ∈ M ∧
        ¬ RIn M φ (Fin.snoc (fun i => v i z) u)) (x := tup e c)
        (hP.congr fun z _ => by rw [key]) (hX'.tup he c fun i => (mem_inter.1 (hc i)).1) (by
          obtain ⟨x, hx, h5⟩ := hcon
          exact ⟨x, hMl x hx, hx, by simpa [hv'] using h5⟩)
      have h5 := h u (mem_inter.2 ⟨hu, hu'⟩)
      rw [ih _ (h2 u (mem_inter.2 ⟨hu, hu'⟩))] at h5
      exact h4 (by simpa [hv'] using h5)

/-- Let `κ` be an uncountable regular cardinal. A subset `S` of a transitive set `M` with `|S| < κ` is
contained, up to collapse, in a transitive set `N` with `|N| < κ` and with the same truths as `M`. The
elements of `S` that are subsets of a transitive set `T ⊆ S` belong to `N`, and the formulas have the same
truth values at these elements in `N` as in `M`. -/
theorem exists_transitive_hull {κ M S T : V} (hκ : SmallCard κ) (hM : IsTrans M) (hT : IsTrans T)
    (hTS : T ⊆ S) (hS : S ⊆ M) (hS0 : ∃ x, x ∈ S) (hSκ : SizeLt S κ) : ∃ N, IsTrans N ∧ SizeLt N κ ∧
      (∀ x, x ∈ S → x ⊆ T → x ∈ N) ∧ ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V),
        (∀ i, c i ∈ S ∧ c i ⊆ T) → (RIn N φ c ↔ RIn M φ c) := by
  obtain ⟨Y, h1, -, h3, h4, h5⟩ := exists_elementary_hull hκ hS hS0 hSκ
  have h6 : ∀ x, x ⊆ T → col Y x = x := fun x hx => col_eq_self hT (fun z hz => h1 z (hTS z hz)) hx
  refine ⟨repl Y (col Y), isTrans_repl_col Y, SmallCard.repl (by prove_def) h3,
    fun x hx hxT => mem_repl_col.2 ⟨x, h1 x hx, (h6 x hxT).symm⟩, fun φ c hc => ?_⟩
  have h7 := rIn_repl_col (h4 hM) φ c fun i => h1 _ (hc i).1
  rw [show (fun i => col Y (c i)) = c from funext fun i => h6 _ (hc i).2] at h7
  exact h7.trans (h5 φ c fun i => h1 _ (hc i).1)

end ZFC

end Woodin2019
