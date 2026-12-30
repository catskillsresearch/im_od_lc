module

public import SetModel.SetTheory.LeastLevel
public import SetModel.OrdinalDefinability.Defs

/-!
# Isomorphisms of sets and the satisfaction relation

* `ldMap F s`: the composition of a finite sequence `s` with a class function `F`.
* `ld_mem_Sat_iso`: if `F` is an isomorphism of `(X, ∈)` with `(Y, ∈)`, then a finite sequence `s` of
  elements of `X` satisfies a formula in `(X, ∈)` exactly if `F ∘ s` satisfies the formula in `(Y, ∈)`.
  Formulas are elements of `V_ω`, so that nonstandard formulas are included.

A sequence has the value `∅` outside its domain. Thus the function `F` also has to respect the
membership relation between `∅` and the elements of `X`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {F : V → V} {X Y : V}

/-- A set has the value `∅` outside its domain. -/
theorem ld_app_of_notMem {s i : V} (h : i ∉ dom s) : app s i = ∅ := by
  refine ext fun z => iff_of_false (fun hz => ?_) (notMem_empty z)
  obtain ⟨y, hy, -⟩ := mem_sUnion.1 hz
  exact h (mem_dom.2 ⟨y, ((mem_sep (by prove_def)).1 hy).2⟩)

/-- The composition `F ∘ s`. -/
noncomputable def ldMap (F : V → V) (s : V) : V := lam (dom s) fun i => F (app s i)

theorem DT.ldMap (hF : DT fun c : Fin 1 → V => F (c 0)) {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => ldMap F (f c) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  unfold Woodin2019.ldMap; prove_def

section

variable (hF : DT fun c : Fin 1 → V => F (c 0))

include hF

theorem ld_isFunc_map (hY : ∀ x, x ∈ X → F x ∈ Y) {s k : V} (hs : IsFunc s k X) :
    IsFunc (ldMap F s) k Y := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have h1 : IsFn (ldMap F s) k := by
    rw [ldMap, hs.dom_eq]; exact isFn_lam _
  refine h1.isFunc fun i hi => ?_
  rw [ldMap, hs.dom_eq, app_lam hi]; exact hY _ (hs.app_mem hi)

theorem ld_app_map (h0 : F ∅ = ∅) (s i : V) : app (ldMap F s) i = F (app s i) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  by_cases hi : i ∈ dom s
  · rw [ldMap, app_lam hi]
  · rw [ld_app_of_notMem hi, h0, ld_app_of_notMem]
    intro h
    obtain ⟨y, hy⟩ := mem_dom.1 h
    obtain ⟨z, hz, h2⟩ := (mem_lam (by prove_def)).1 hy
    exact hi ((opair_inj.1 h2).1 ▸ hz)

theorem ld_map_snoc (h0 : F ∅ = ∅) (hY : ∀ x, x ∈ X → F x ∈ Y) {s x : V} (hs : s ∈ FinSeq X)
    (hx : x ∈ X) : ldMap F (snoc s x) = snoc (ldMap F s) (F x) := by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  have h1 := ld_isFunc_map hF hY (isFunc_snoc hs hx)
  have h2 := ld_isFunc_map hF hY hs
  refine h1.isFn.ext (isFunc_snoc h2 (hY _ hx)).isFn fun i hi => ?_
  rw [ld_app_map hF h0]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem hs hx hi, app_snoc_of_mem h2 (hY _ hx) hi, ld_app_map hF h0]
  · rw [app_snoc_last hs hx, app_snoc_last h2 (hY _ hx)]

/-- **Invariance of the satisfaction relation under isomorphisms.** -/
theorem ld_mem_Sat_iso (h0 : F ∅ = ∅)
    (hinj : ∀ x y, x ∈ X ∨ x = ∅ → y ∈ X ∨ y = ∅ → F x = F y → x = y)
    (hmem : ∀ x y, x ∈ X ∨ x = ∅ → y ∈ X ∨ y = ∅ → (F x ∈ F y ↔ x ∈ y))
    (hY : ∀ y, y ∈ Y ↔ ∃ x, x ∈ X ∧ y = F x) (c : V) :
    ∀ s, s ∈ FinSeq X → (s ∈ Sat X c ↔ ldMap F s ∈ Sat Y c) := by
  have hY' : ∀ x, x ∈ X → F x ∈ Y := fun x hx => (hY _).2 ⟨x, hx, rfl⟩
  refine tc_induction (P := fun c => ∀ s, s ∈ FinSeq X → (s ∈ Sat X c ↔ ldMap F s ∈ Sat Y c))
    (fun c ih s hs => ?_) c (by
      have := @DT.ldMap V _ _
      exact DP.all ((DP.mem (DT.var _) (by prove_def)).imp
        ((DP.mem (DT.var _) (by prove_def)).iff (DP.mem (this hF (DT.var _)) (by prove_def)))))
  obtain ⟨k, hk, hs1⟩ := mem_FinSeq.1 hs
  have hs' : ldMap F s ∈ FinSeq Y := mem_FinSeq.2 ⟨k, hk, ld_isFunc_map hF hY' hs1⟩
  have hv : ∀ i, app s i ∈ X ∨ app s i = ∅ := fun i => by
    by_cases hi : i ∈ dom s
    · exact .inl (hs1.app_mem (hs1.dom_eq ▸ hi))
    · exact .inr (ld_app_of_notMem hi)
  by_cases hsh : (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i j, c = opair (succ ∅) (opair i j)) ∨
    (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a
  · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · rw [mem_Sat_eq hs, mem_Sat_eq hs', ld_app_map hF h0, ld_app_map hF h0]
      exact ⟨fun h => h ▸ rfl, hinj _ _ (hv i) (hv j)⟩
    · rw [mem_Sat_mem hs, mem_Sat_mem hs', ld_app_map hF h0, ld_app_map hF h0]
      exact (hmem _ _ (hv i) (hv j)).symm
    · rw [mem_Sat_imp hs, mem_Sat_imp hs', ih _ mem_tc_opair_left s hs,
        ih _ mem_tc_opair_right s hs]
    · rw [mem_Sat_all hs, mem_Sat_all hs']
      constructor
      · intro h1 y hy
        obtain ⟨x, hx, rfl⟩ := (hY y).1 hy
        rw [← ld_map_snoc hF h0 hY' hs hx]
        exact (ih _ mem_tc_opair _ (snoc_mem_FinSeq hs hx)).1 (h1 x hx)
      · intro h1 x hx
        refine (ih _ mem_tc_opair _ (snoc_mem_FinSeq hs hx)).2 ?_
        rw [ld_map_snoc hF h0 hY' hs hx]
        exact h1 _ (hY' x hx)
  · exact iff_of_false (fun h => hsh (shape_of_mem_Sat h)) fun h => hsh (shape_of_mem_Sat h)

end

end Woodin2019
