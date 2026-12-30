module

public import Woodin2019.Section6.DownwardAbsoluteness
public import Woodin2019.Section6.WeakExtenderReflection
public import Woodin2019.Section6.WeakExtenderCover
public import Woodin2019.Basic.StrongLimits
public import SetModel.Embeddings.KunenInconsistency

/-!
# Vopěnka cardinals (Lemma 6.37)

* `exists_isStrongLimit_mem`: below an inaccessible cardinal there are strong limit cardinals of large
  cofinality.
* `IsEmbedding.isElemEmbP_lam`: the restriction of an embedding `j : V → M` to a set `X` is an elementary
  embedding of `(X, ∈, P)` in `(j(X), ∈, j(P))`.
* `IsVopenka`: Vopěnka cardinals, defined by elementary embeddings between the structures of a sequence.
* `IsVopenka.exists_isEmbedding`: the Vopěnka property gives embeddings `j : V → M` with `j(p(a)) = p(b)`,
  for every function `p : κ → V_κ`.
* `isVopenka_classSub`, `lemma6_37`: Vopěnka cardinals greater than `δ` are Vopěnka cardinals in the inner
  models with the `δ`-cover and the `δ`-approximation property, and in the weak extender models for the
  supercompactness of `δ`.
* `isVopenka_iff`: an inaccessible cardinal `κ` is a Vopěnka cardinal exactly if for every `A ⊆ V_κ` some
  `μ < κ` is `A`-extendible below `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {N M : V → Prop} {j : V → V} {δ κ : V}

/-! ### Closure points below an inaccessible cardinal -/

/-- Let `F` be a function on an inaccessible cardinal `κ` with values in `κ`, and let `δ < κ` be a
regular cardinal. Then the closure points of `F` of cofinality at least `δ` are unbounded in `κ`. -/
theorem ld_exists_closure_cof (hκ : IsInacc κ) (hδ : IsReg δ) (hδκ : δ ∈ κ) {α : V} (hα : α ∈ κ)
    {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hFκ : ∀ β, β ∈ κ → F β ∈ κ) :
    ∃ l, l ∈ κ ∧ α ∈ l ∧ δ ⊆ cof l ∧ ∀ β, β ∈ l → F β ∈ l := by
  have hS := hκ.smallCard
  have hκO := hS.isOrd
  have hF' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  let G : V → V := fun γ => succ γ ∪ bigU (succ γ) fun β => succ (F β)
  have hGκ : ∀ γ, γ ∈ κ → G γ ∈ κ := fun γ hγ => hκO.union_mem (hS.succ_mem hγ)
    (hS.sup_mem ⟨_, hS.succ_mem hγ, .refl _⟩ hF fun β hβ => hFκ β (hκO.trans hβ (hS.succ_mem hγ)))
  have hG : ∀ {γ β}, β ∈ succ γ → β ∈ G γ ∧ F β ∈ G γ := fun {γ β} hβ => ⟨mem_union.2 (.inl hβ),
    mem_union.2 (.inr ((mem_bigU).2 ⟨β, hβ, mem_succ.2 (.inr rfl)⟩))⟩
  have hGd : DT fun c : Fin 1 → V => G (c 0) := by prove_def
  have hGd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hGd.subst (t := fun _ => _) fun _ => hf
  let H : V → V → V := fun ξ r => succ α ∪ bigU ξ fun η => succ (G (app r η))
  have hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by
    change DT fun c : Fin 2 → V => succ α ∪ bigU (c 0) fun η => succ (G (app (c 1) η))
    prove_def
  let B : V → V := recV H
  have hBd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => B (f c) := fun {m f} hf =>
    DT.recV (H := fun _ => H) (hH.subst (t := ![fun c => c (Fin.castSucc (Fin.last m)),
      fun c => c (Fin.last (m + 1))]) fun i => by fin_cases i <;> exact .var _) hf
  have hB : ∀ ξ, B ξ = succ α ∪ bigU ξ fun η => succ (G (B η)) := fun ξ => by
    refine (recV_eq ξ hH).trans (SetModel.ext fun z => ?_)
    change z ∈ succ α ∪ bigU ξ (fun η => succ (G (app (lam ξ B) η))) ↔ _
    rw [mem_union, mem_union, mem_bigU, mem_bigU]
    refine or_congr_right (exists_congr fun η => and_congr_right fun hη => ?_)
    rw [app_lam hη (hBd (.var 0))]
  have hBκ : ∀ ξ, ξ ∈ κ → B ξ ∈ κ := fun ξ => by
    refine mem_induction (P := fun ξ => ξ ∈ κ → B ξ ∈ κ) (by prove_def) (fun ξ ih hξ => ?_) ξ
    rw [hB]
    exact hκO.union_mem (hS.succ_mem hα) (hS.sup_mem ⟨ξ, hξ, .refl _⟩ (hGd' (hBd (.var 0))) fun η hη =>
      hGκ _ (ih η hη (hκO.trans hη hξ)))
  have hlt : ∀ {ξ η}, η ∈ ξ → G (B η) ∈ B ξ := fun {ξ η} hη => by
    rw [hB ξ]
    exact mem_union.2 (.inr ((mem_bigU).2 ⟨η, hη, mem_succ.2 (.inr rfl)⟩))
  have hBδ := hBκ δ hδκ
  have hBO := hκO.mem hBδ
  obtain ⟨o, ho⟩ := hδ.1.2.1
  have hα0 : ∀ ξ, α ∈ B ξ := fun ξ => by
    rw [hB ξ]
    exact mem_union.2 (.inl (mem_succ.2 (.inr rfl)))
  have hB' : ∀ {ξ x}, ξ ∈ δ → x ∈ succ (B ξ) → x ∈ B δ ∧ F x ∈ B δ := fun {ξ x} hξ hx =>
    ⟨hBO.trans (hG hx).1 (hlt hξ), hBO.trans (hG hx).2 (hlt hξ)⟩
  have hex : ∀ x, x ∈ B δ → ∃ η, η ∈ δ ∧ x ∈ succ (B η) := fun x hx => by
    have hx' := hx
    rw [hB δ] at hx'
    rcases mem_union.1 hx' with h1 | h1
    · refine ⟨o, ho, mem_succ.2 (.inl ?_)⟩
      rcases mem_succ.1 h1 with h2 | rfl
      · exact (hκO.mem (hBκ o (hκO.trans ho hδκ))).trans h2 (hα0 o)
      · exact hα0 o
    · obtain ⟨η, hη, h2⟩ := (mem_bigU).1 h1
      have hη' := hδ.1.2.2 η hη
      refine ⟨succ η, hη', mem_succ.2 (.inl ?_)⟩
      have h3 : G (B η) ∈ B (succ η) := hlt (mem_succ.2 (.inr rfl))
      rcases mem_succ.1 h2 with h4 | rfl
      · exact (hκO.mem (hBκ _ (hκO.trans hη' hδκ))).trans h4 h3
      · exact h3
  refine ⟨B δ, hBδ, hα0 δ, ?_, fun β hβ => ?_⟩
  · refine ((isOrd_cof _).mem_or_subset hδ.1.1).resolve_left fun h1 => ?_
    obtain ⟨f, hf, h2⟩ := exists_isCofFn hBO
    obtain ⟨g, hg, h3⟩ := exists_fn (R := fun ξ η => η ∈ δ ∧ app f ξ ∈ succ (B η)) (cof (B δ))
      fun ξ hξ => hex _ (hf.app_mem hξ)
    obtain ⟨β, hβ, h4⟩ := hδ.2 _ h1 g (hg.isFunc fun ξ hξ => (h3 ξ hξ).1)
    obtain ⟨ξ, hξ, h5⟩ := h2 _ (hB' hβ (mem_succ.2 (.inr rfl))).1
    have hξ' := h4 ξ hξ
    have hBβ := hκO.mem (hBκ β (hκO.trans hβ hδκ))
    have h7 : B (app g ξ) ∈ B β := hBβ.trans (hG (mem_succ.2 (.inr rfl))).1 (hlt hξ')
    have h8 : app f ξ ∈ B β := by
      rcases mem_succ.1 (h3 ξ hξ).2 with h9 | h9
      · exact hBβ.trans h9 h7
      · exact h9 ▸ h7
    exact mem_irrefl _ (h5 _ h8)
  · obtain ⟨η, hη, h1⟩ := hex β hβ
    exact (hB' hη h1).2

/-- Below an inaccessible cardinal `κ` the strong limit cardinals `l` with `cof(l) ≥ δ` and `|V_β| < l`
for all `β < l` are unbounded, for every regular cardinal `δ < κ`. -/
theorem exists_isStrongLimit_mem (hκ : IsInacc κ) (hδ : IsReg δ) (hδκ : δ ∈ κ) {α : V} (hα : α ∈ κ) :
    ∃ l, l ∈ κ ∧ IsStrongLimit l ∧ α ∈ l ∧ δ ⊆ cof l ∧ ∀ β, β ∈ l → SizeLt (Vs β) l := by
  have hκO := hκ.1.1.1
  have hF : ∀ β, β ∈ κ → crd (Vs (succ β)) ∈ κ := fun β hβ => by
    obtain ⟨μ, hμ, h1⟩ := hκ.sizeLt_Vs (hκ.1.1.2.2 β hβ)
    exact (isCard_crd _).1.mem_of_subset_of_mem hκO (((isCard_crd _).1.mem_or_subset
      (hκO.mem hμ)).elim (fun h => (hκO.mem hμ).1 _ h) fun h => by
        rcases ((hκO.mem hμ).subset_iff (isCard_crd _).1).1 h with h2 | h2
        · exact ((isCard_crd (Vs (succ β))).2 _ h2 ((crd_leC _).trans h1)).elim
        · exact h2 ▸ Subset.refl _) hμ
  obtain ⟨l, hl, h1, h2, h3⟩ := ld_exists_closure_cof hκ hδ hδκ (hκO.union_mem hα hκ.2.1)
    (F := fun β => crd (Vs (succ β))) (by prove_def) hF
  have hlO := hκO.mem hl
  have hsub : ∀ β, β ∈ l → β ⊆ Vs β := fun β hβ => ord_subset_Vs (hlO.mem hβ)
  have h4 : ∀ β, β ∈ l → SizeLt (power (Vs β)) l := fun β hβ => by
    rw [← Vs_succ (hlO.mem hβ)]
    exact ⟨_, h3 β hβ, leC_crd _⟩
  have h5 : ∀ β, β ∈ l → SizeLt (power β) l := fun β hβ =>
    .mono (leC_of_subset fun x hx => mem_power.2 (Subset.trans (mem_power.1 hx) (hsub β hβ))) (h4 β hβ)
  refine ⟨l, hl, ⟨⟨hlO, fun β hβ h6 => ?_⟩, fun n hn => ?_, h5⟩, ?_, h2, fun β hβ => ?_⟩
  · obtain ⟨μ, hμ, h7⟩ := h5 β hβ
    exact not_power_leC β (h7.trans ((leC_of_subset (hlO.1 μ hμ)).trans h6))
  · exact hlO.1 _ h1 n (mem_union.2 (.inr hn))
  · exact (hκO.mem hα).mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) h1
  · exact .mono (leC_power _) (h4 β hβ)

/-! ### Structures with a predicate -/

theorem _root_.SetModel.S1T.satP {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g)
    (hh : S1T h) : S1T fun A c => SatP (f A c) (g A c) (h A c) := by
  have hf1 := hf.comp_init.comp_init
  have hf2 := hf1.comp_init
  have hg2 := hg.comp_init.comp_init.comp_init
  have key : D1 fun A (c : Fin (n + 3) → A) =>
      SatStepP (f A (Fin.init (Fin.init (Fin.init c)))) (g A (Fin.init (Fin.init (Fin.init c))))
        (c (Fin.last n).castSucc.castSucc) (c (Fin.last (n + 1)).castSucc) (c (Fin.last (n + 2))) := by
    refine D1.congr (P := fun A c =>
      SatStep (f A (Fin.init (Fin.init (Fin.init c)))) (c (Fin.last n).castSucc.castSucc)
        (c (Fin.last (n + 1)).castSucc) (c (Fin.last (n + 2))) ∨
        ∃ i, i ∈ tc (c (Fin.last n).castSucc.castSucc) ∧ c (Fin.last n).castSucc.castSucc =
          opair (succ (succ (succ (succ ∅)))) i ∧
            app (c (Fin.last (n + 2))) i ∈ g A (Fin.init (Fin.init (Fin.init c)))) ?_ fun A c => ?_
    · have hg3 := hg2.comp_init
      prove_s1
    · unfold SatStepP
      exact or_congr_right ⟨fun ⟨i, h1, h2⟩ => ⟨i, h1 ▸ mem_tc_opair, h1, h2⟩,
        fun ⟨i, _, h1, h2⟩ => ⟨i, h1, h2⟩⟩
  unfold SetModel.SatP
  refine .recT (.sep (.FinSeq hf1) key) hh

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.satP ?_ ?_ ?_)

/-- To be an elementary embedding of structures with a predicate is absolute between transitive models. -/
theorem _root_.SetModel.EndEmb.isElemEmbP_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) {i X P Y Q : W} :
    IsElemEmbP (e i) (e X) (e P) (e Y) (e Q) ↔ IsElemEmbP i X P Y Q := by
  have hsat : ∀ X P c : W, e (SatP X P c) = SatP (e X) (e P) (e c) := fun X P c =>
    S1T.map_endEmb (f := fun A (c : Fin 3 → A) => SatP (c 0) (c 1) (c 2)) (by prove_s1) e ![X, P, c]
  unfold IsElemEmbP
  rw [e.isFunc_iff]
  refine and_congr_right fun _ => ⟨fun h c hc s hs => ?_, fun h c hc s hs => ?_⟩
  · have h1 := h (e c) (e.map_Vs_omega ▸ e.mem_iff.2 hc) (e s) (e.map_FinSeq X ▸ e.mem_iff.2 hs)
    rwa [← e.map_cmp, ← hsat, ← hsat, e.mem_iff, e.mem_iff] at h1
  · rw [← e.map_Vs_omega] at hc
    obtain ⟨c, hc, rfl⟩ := e.mem_map.1 hc
    rw [← e.map_FinSeq] at hs
    obtain ⟨s, hs, rfl⟩ := e.mem_map.1 hs
    rw [← e.map_cmp, ← hsat, ← hsat, e.mem_iff, e.mem_iff]
    exact h c (e.mem_iff.1 hc) s (e.mem_iff.1 hs)

/-- An elementary embedding of structures with a predicate preserves the predicate. -/
theorem _root_.SetModel.IsElemEmbP.pred_iff {V : Type u} [L.Structure V] [IsZF V] {i X P Y Q x : V}
    (h : IsElemEmbP i X P Y Q) (hx : x ∈ X) : app i x ∈ Q ↔ x ∈ P := by
  have h0 := isFunc_empty_empty X
  have h1 := snoc_mem_FinSeq (empty_mem_FinSeq X) hx
  have h2 := h.2 (opair (num 4) ∅) (num_opair_mem_Vs 4 (ord_mem_Vs isLim_omega empty_mem_omega)) _ h1
  have h3 : app (snoc ∅ x) ∅ = x := app_snoc_last h0 hx
  have h4 : app (cmp i (snoc ∅ x)) ∅ = app i x := by
    rw [app_cmp (isFunc_snoc h0 hx) (mem_succ.2 (.inr rfl)), h3]
  have h5 : (opair (num 4) ∅ : V) = opair (succ (succ (succ (succ ∅)))) ∅ := rfl
  rw [h5, mem_SatP_pred h1, mem_SatP_pred (IsFunc.comp_mem_FinSeq h.1 h1), h3, h4] at h2
  exact h2.symm

/-- The restriction of an embedding `j : V → M` to a set `X` is an elementary embedding of the structure
`(X, ∈, P)` in the structure `(j(X), ∈, j(P))`. -/
theorem _root_.SetModel.IsEmbedding.isElemEmbP_lam (hj : IsEmbedding j M) (X P : V) :
    IsElemEmbP (lam X j) X P (j X) (j P) := by
  have hE := hj.isElemEmb_lam X
  refine ⟨hE.1, fun c hc s hs => ?_⟩
  obtain ⟨k, hk, hs'⟩ := mem_FinSeq.1 hs
  have hfix : ∀ {x}, x ∈ Vs (omega : V) → j x = x := fun hx =>
    (ld_emb_Vs_omega isInnerModel_true hj.isInnerModel hj.isClassEmb_true hx).2
  have h1 : IsFunc (j s) k (j X) := by
    have h2 := hj.isFunc_iff.2 hs'
    rwa [hfix (ord_mem_Vs isLim_omega hk)] at h2
  have h2 : cmp (lam X j) s = j s := by
    refine IsFunc.ext (IsFunc.comp hE.1 hs') h1 fun i hi => ?_
    rw [app_cmp hs' hi, app_lam (hs'.app_mem hi) hj.def_j, hj.map_app,
      hfix (ord_mem_Vs isLim_omega (isOrd_omega.trans hi hk))]
  have h3 := hj.map_s1T (f := fun _ c => SatP (c 0) (c 1) (c 2)) (by prove_s1) ![X, P, c]
  have h4 : j (SatP X P c) = SatP (j X) (j P) (j c) := h3
  rw [hfix hc] at h4
  rw [h2, ← h4, hj.mem_iff]

/-! ### Vopěnka cardinals -/

/-- `κ` is a **Vopěnka cardinal** (`txt:6.37-vopenka`): it is inaccessible, and for all sequences
`⟨X_a : a < κ⟩` and `⟨P_a : a < κ⟩` of elements of `V_κ` with `P_a ⊆ X_a` there are `a < b < κ` and an
elementary embedding of the structure `(X_a, ∈, P_a)` in the structure `(X_b, ∈, P_b)`.

The notes use the notion without a definition. This is Vopěnka's principle for `V_κ`, with all subsets of
`V_κ` as classes, for the structures with the membership relation and one unary predicate. The theorem
`isVopenka_iff` gives the characterization through extendible cardinals. -/
def IsVopenka {V : Type u} [L.Structure V] [IsZF V] (κ : V) : Prop :=
  IsInacc κ ∧ ∀ X P, IsFunc X κ (Vs κ) → IsFunc P κ (Vs κ) → (∀ a, a ∈ κ → app P a ⊆ app X a) →
    ∃ a b i, a ∈ b ∧ b ∈ κ ∧ IsElemEmbP i (app X a) (app P a) (app X b) (app P b)

@[defn] protected theorem DP.isVopenka {V : Type u} [L.Structure V] [IsZF V] {f : (Fin n → V) → V}
    (hf : DT f) : DP fun c => IsVopenka (f c) := by unfold IsVopenka; prove_def

@[defnu] protected theorem UP.isVopenka {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UP fun A c => IsVopenka (f A c) := by unfold IsVopenka; prove_up

/-- Let `κ` be a Vopěnka cardinal and let `p` be a function on `κ` with values in `V_κ`. Then there are
`a < b < κ` and an elementary embedding `j : V → M` such that `j(a) = b` and `j(p(a)) = p(b)`, and such
that `V_{ρ+2} ⊆ M` for the rank `ρ` of `p(b)`. -/
theorem IsVopenka.exists_isEmbedding (hκ : IsVopenka κ) {p : V → V} (hp : DT fun c : Fin 1 → V => p (c 0))
    (hpκ : ∀ a, a ∈ κ → p a ∈ Vs κ) : ∃ a b, a ∈ b ∧ b ∈ κ ∧ ∃ (j : V → V) (M : V → Prop),
      IsEmbedding j M ∧ j a = b ∧ j (p a) = p b ∧ ∀ x, x ∈ Vs (succ (succ (rk (p b)))) → M x := by
  have hp' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => p (f c) := fun hf =>
    hp.subst (t := fun _ => _) fun _ => hf
  have hκL : IsLim κ := hκ.1.1.1
  let q : V → V := fun a => opair a (p a)
  let g : V → V := fun a => lst fun γ => IsLim γ ∧ omega ∈ γ ∧ q a ∈ Vs γ
  have hq : ∀ a, a ∈ κ → q a ∈ Vs κ := fun a ha => opair_mem_Vs hκL (ord_mem_Vs hκL ha) (hpκ a ha)
  have hg : ∀ a, a ∈ κ → g a ∈ κ ∧ IsLim (g a) ∧ omega ∈ g a ∧ q a ∈ Vs (g a) := fun a ha => by
    obtain ⟨l, hl, h1, h2, -, -⟩ := exists_isStrongLimit_mem hκ.1 isReg_omega hκ.1.2.1
      (hκL.1.union_mem hκ.1.2.1 ((mem_Vs hκL.1).1 (hq a ha)))
    have hlO := h1.1.1
    have h3 := isOrd_omega.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) h2
    have h4 : q a ∈ Vs l := (mem_Vs hlO).2 ((isOrd_rk _).mem_of_subset_of_mem hlO
      (fun z hz => mem_union.2 (.inr hz)) h2)
    have hP : IsLim l ∧ omega ∈ l ∧ q a ∈ Vs l := ⟨h1.1.isLim h1.2.1, h3, h4⟩
    have h5 := lst_spec (P := fun γ => IsLim γ ∧ omega ∈ γ ∧ q a ∈ Vs γ) hlO hP
    have h6 : g a ⊆ l := lst_subset (P := fun γ => IsLim γ ∧ omega ∈ γ ∧ q a ∈ Vs γ) hlO hP
    exact ⟨h5.1.mem_of_subset_of_mem hκL.1 h6 hl, h5.2.1⟩
  have hX : ∀ a, a ∈ κ → app (lam κ fun a => Vs (succ (g a))) a = Vs (succ (g a)) := fun a ha =>
    app_lam ha
  have hP : ∀ a, a ∈ κ → app (lam κ fun a => upair (q a) (q a)) a = upair (q a) (q a) := fun a ha =>
    app_lam ha
  have hmem : ∀ a, a ∈ κ → q a ∈ Vs (succ (g a)) := fun a ha =>
    isTrans_Vs_of_any _ _ (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))) _ (hg a ha).2.2.2
  obtain ⟨a, b, i, hab, hbκ, hi⟩ := hκ.2 (lam κ fun a => Vs (succ (g a))) (lam κ fun a => upair (q a) (q a))
    ((isFn_lam κ).isFunc fun a ha => by
      rw [hX a ha]; exact Vs_mem_Vs hκL (hκL.2.2 _ (hg a ha).1))
    ((isFn_lam κ).isFunc fun a ha => by
      rw [hP a ha]; exact upair_mem_Vs hκL (hq a ha) (hq a ha)) fun a ha => by
        rw [hP a ha, hX a ha]
        intro z hz
        rcases mem_upair.1 hz with rfl | rfl <;> exact hmem a ha
  have haκ := hκL.1.trans hab hbκ
  rw [hX a haκ, hX b hbκ, hP a haκ, hP b hbκ] at hi
  have h1 : app i (q a) = q b := by
    have h2 := (hi.pred_iff (hmem a haκ)).2 (mem_upair.2 (.inl rfl))
    rwa [mem_upair, or_self] at h2
  obtain ⟨j, M, hj, hji, hMV, -⟩ := exists_isEmbedding_of_setEmb (hg a haκ).2.1 (hg b hbκ).2.1
    (hg a haκ).2.2.1 hi.isElemEmb.setEmb
  have h2 : opair (j a) (j (p a)) = opair b (p b) := by
    refine (hj.map_s1T (f := fun _ c => opair (c 0) (c 1)) (by prove_s1) ![a, p a]).symm.trans ?_
    exact (hji _ (hg a haκ).2.2.2).trans h1
  obtain ⟨h3, h4⟩ := opair_inj.1 h2
  refine ⟨a, b, hab, hbκ, j, M, hj, h3, h4, fun x hx => hMV x ?_⟩
  have hL := (hg b hbκ).2.1
  have h5 : p b ∈ Vs (g b) := ((isTrans_Vs hL.1).of_opair_mem (hg b hbκ).2.2.2).2
  have h6 := hL.2.2 _ (hL.2.2 _ ((mem_Vs hL.1).1 h5))
  exact Vs_mono (hL.1.mem h6) hL.1 (hL.1.1 _ h6) x hx

/-- An embedding `j : V → M` maps `V_α` to `V_{j(α)}`, if `V_{j(α)} ⊆ M`. -/
theorem _root_.SetModel.IsEmbedding.ld_map_Vs (hj : IsEmbedding j M) {α : V} (hα : IsOrd α)
    (hMV : ∀ x, x ∈ Vs (j α) → M x) : j (Vs α) = Vs (j α) :=
  SetModel.ext fun x => (hj.mem_map_Vs hα).trans ⟨fun h => h.2, fun h => ⟨hMV x h, h⟩⟩

/-- By Kunen's inconsistency theorem, an embedding `j : V → M` with `j(α) = α` and `V_{α+2} ⊆ M` is the
identity on `V_{α+2}`. -/
theorem _root_.SetModel.IsEmbedding.ld_eq_of_kunen (hj : IsEmbedding j M) {α : V} (hα : IsOrd α)
    (hjα : j α = α) (hMV : ∀ x, x ∈ Vs (succ (succ α)) → M x) {x : V} (hx : x ∈ Vs (succ (succ α))) :
    j x = x := by
  have h1 : j (succ (succ α)) = succ (succ α) := by rw [hj.map_succ, hj.map_succ, hjα]
  have h2 := hj.isElemEmb_lam (Vs (succ (succ α)))
  rw [hj.ld_map_Vs hα.succ.succ (by rwa [h1]), h1] at h2
  have h3 := kunen_inconsistency hα h2 x hx
  rwa [app_lam hx hj.def_j] at h3

section Core

variable (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ)

include hN hδ hω hc ha

/-- Let `κ > δ` be a Vopěnka cardinal, and let `X` and `P` be functions on `κ` with values in `V_κ`. If
`X_a` and `P_a` belong to `N` for all `a < κ`, then there are `a < b < κ` and an elementary embedding of
`(X_a, ∈, P_a)` in `(X_b, ∈, P_b)` that belongs to `N`. -/
theorem ld_exists_elemEmbP_mem (hδκ : δ ∈ κ) (hκ : IsVopenka κ) {X P : V} (hX : IsFunc X κ (Vs κ))
    (hP : IsFunc P κ (Vs κ)) (hXN : ∀ a, a ∈ κ → N (app X a)) :
    ∃ a b i, a ∈ b ∧ b ∈ κ ∧ N i ∧ IsElemEmbP i (app X a) (app P a) (app X b) (app P b) := by
  have hκL : IsLim κ := hκ.1.1.1
  have hδO : IsOrd δ := hδ.1.1
  -- strong limit cardinals `L_a`, and the parameters of the structures
  let Q : V → V → Prop := fun a l => IsStrongLimit l ∧ a ∪ (δ ∪ rk (app X a)) ∈ l ∧ δ ⊆ cof l ∧
    ∀ β, β ∈ l → SizeLt (Vs β) l
  let l : V → V := fun a => lst (Q a)
  have hl : ∀ a, a ∈ κ → l a ∈ κ ∧ Q a (l a) := fun a ha => by
    obtain ⟨m, hm, h1, h2, h3, h4⟩ := exists_isStrongLimit_mem hκ.1 hδ hδκ
      (hκL.1.union_mem ha (hκL.1.union_mem hδκ ((mem_Vs hκL.1).1 (hX.app_mem ha))))
    have hQ : Q a m := ⟨h1, h2, h3, h4⟩
    have h5 := lst_spec (P := Q a) h1.1.1 hQ
    exact ⟨h5.1.mem_of_subset_of_mem hκL.1 (lst_subset (P := Q a) h1.1.1 hQ) hm, h5.2.1⟩
  let p : V → V := fun a => opair δ (opair (l a) (opair (app X a) (app P a)))
  obtain ⟨a, b, hab, hbκ, j, M, hj, hja, hjp, hMV⟩ := hκ.exists_isEmbedding (p := p) (by prove_def)
    fun a ha => opair_mem_Vs hκL (ord_mem_Vs hκL hδκ) (opair_mem_Vs hκL (ord_mem_Vs hκL (hl a ha).1)
      (opair_mem_Vs hκL (hX.app_mem ha) (hP.app_mem ha)))
  have haκ := hκL.1.trans hab hbκ
  have hjo : ∀ x y, j (opair x y) = opair (j x) (j y) := fun x y =>
    hj.map_s1T (f := fun _ c => opair (c 0) (c 1)) (by prove_s1) ![x, y]
  have hjp' : opair (j δ) (opair (j (l a)) (opair (j (app X a)) (j (app P a)))) = p b := by
    rw [← hjo, ← hjo, ← hjo]
    exact hjp
  obtain ⟨hjδ, h1⟩ := opair_inj.1 hjp'
  obtain ⟨hjl, h1⟩ := opair_inj.1 h1
  obtain ⟨hjX, hjP⟩ := opair_inj.1 h1
  obtain ⟨-, hS, h2, hcof, hsm⟩ := hl a haκ
  obtain ⟨-, hS', h2', -, -⟩ := hl b hbκ
  have hlO := hS.1.1
  have hlO' := hS'.1.1
  have haO := hκL.1.mem haκ
  have hXO := isOrd_rk (app X a)
  have haδ : a ∈ l a ∧ δ ∈ l a ∧ rk (app X a) ∈ l a :=
    ⟨haO.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) h2,
      hδO.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))) h2,
      hXO.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))) h2⟩
  have hδl' : δ ∈ l b := hδO.mem_of_subset_of_mem hlO'
    (fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))) h2'
  -- `V_{j(L_a)+1} ⊆ M`
  have hlp : l b ∈ rk (p b) := by
    have h3 : ∀ x y : V, rk x ∈ rk (opair x y) ∧ rk y ∈ rk (opair x y) := fun x y => by
      have h4 : upair x y ∈ opair x y := mem_upair.2 (.inr rfl)
      have h5 := rk_mem h4
      exact ⟨(isOrd_rk _).trans (rk_mem (mem_upair.2 (.inl rfl))) h5,
        (isOrd_rk _).trans (rk_mem (mem_upair.2 (.inr rfl))) h5⟩
    have h6 := (isOrd_rk (p b)).trans (h3 (l b) (opair (app X b) (app P b))).1 (h3 δ _).2
    rwa [rk_ord hlO'] at h6
  have hrO := isOrd_rk (p b)
  have hMV' : ∀ {α}, α ∈ succ (l b) → ∀ x, x ∈ Vs (succ (succ α)) → M x := fun {α} hα x hx => by
    have h3 : α ∈ rk (p b) := by
      rcases mem_succ.1 hα with h | rfl
      · exact hrO.trans h hlp
      · exact hlp
    have h4 := succ_mem_succ_of_mem hrO.succ (succ_mem_succ_of_mem hrO h3)
    exact hMV x (Vs_mono (hrO.succ.succ.mem h4) hrO.succ.succ (hrO.succ.succ.1 _ h4) x hx)
  have hMVl : ∀ x, x ∈ Vs (succ (j (l a))) → M x := fun x hx => by
    rw [hjl] at hx
    exact hMV' (mem_succ.2 (.inr rfl)) x
      (Vs_mono hlO'.succ hlO'.succ.succ (fun z hz => mem_succ.2 (.inl hz)) x hx)
  -- the critical point of `j` is greater than `δ`, by Kunen's inconsistency theorem
  have hfix : ∀ β, β ∈ succ δ → j β = β := fun β hβ =>
    hj.ld_eq_of_kunen hδO hjδ (hMV' (mem_succ.2 (.inl hδl')))
      ((ord_mem_Vs_iff hδO.succ.succ (hδO.succ.mem hβ)).2 (mem_succ.2 (.inl hβ)))
  have hjd := hj.def_j
  have hne : j a ≠ a := fun h => mem_irrefl a (by rw [hja] at h; exact h ▸ hab)
  obtain ⟨hμO, hμ, hμ'⟩ := lst_spec (P := fun α => j α ≠ α) haO hne (DP.eq hjd (.var 0)).not
  have hμa := lst_subset (P := fun α => j α ≠ α) haO hne (DP.eq hjd (.var 0)).not
  have hcrit : IsCritP j (lst fun α => j α ≠ α) := ⟨hμO, fun β hβ => not_not.1 (hμ' β hβ), hμ⟩
  have hδμ : δ ∈ lst fun α => j α ≠ α := (hδO.mem_or_subset hμO).resolve_right fun h =>
    hμ (hfix _ ((hμO.mem_succ_iff hδO).2 h))
  have hμl := hμO.mem_of_subset_of_mem hlO hμa haδ.1
  -- the restriction of `j` to `X_a` belongs to `N`
  have hgN := lam_sep_Vs_mem hN hδ hω hc ha hj hcrit hδμ hS hμl hsm hMVl hcof haδ.2.2
  have hXN' := hXN a haκ
  refine ⟨a, b, lam (app X a) j, hab, hbκ, ?_, hjX ▸ hjP ▸ hj.isElemEmbP_lam _ _⟩
  have h3 := hN.s1T_mem₄ (F := fun _ x g _ _ => lam x (app g)) (by prove_s1) hXN' hgN hXN' hXN'
  refine (?_ : lam (app X a) (app (lam (sep (Vs (rk (app X a))) N) j)) = lam (app X a) j) ▸ h3
  refine IsFn.ext (isFn_lam _) (isFn_lam _ hjd) fun x hx => ?_
  rw [app_lam hx, app_lam hx hjd, app_lam ((mem_sep hN.definable).2
    ⟨(mem_Vs hXO).2 (rk_mem hx), hN.trans _ _ hXN' hx⟩) hjd]

omit hδ hω hc ha in
/-- An inaccessible cardinal is inaccessible in every inner model of ZFC. -/
theorem isInacc_classSub (k : classSub N) (hk : IsInacc (k : V)) : haveI := hN.zfc
    IsInacc k := by
  have := hN.zfc
  refine ⟨isReg_classSub hN hk.1, ?_, fun α hα => ?_⟩
  · refine coe_mem_coe.1 ?_
    rw [show ((omega : classSub N) : V) = omega from hN.emb.map_omega]
    exact hk.2.1
  · have h1 : ((power α : classSub N) : V) = sep (power (α : V)) N := ld_power_coe hN α.2
    have h2 : SizeLt ((power α : classSub N) : V) (k : V) := by
      rw [h1]
      exact .mono (leC_of_subset fun x hx => ((mem_sep hN.definable).1 hx).1)
        (hk.2.2 α (coe_mem_coe.2 hα))
    exact (sizeLtIn_iff hN.trans _ k).1 ((hN.sizeLtIn_iff_sizeLt (Subtype.property _) hk.1.isCard).2 h2)

omit hδ hω hc ha in
theorem ld_isFunc_coe_Vs (k F : classSub N) (hk : IsOrd (k : V)) : haveI := hN.zfc
    IsFunc F k (Vs k) → IsFunc (F : V) (k : V) (Vs (k : V)) := by
  have := hN.zfc
  intro hF
  have h1 : IsFunc (F : V) (k : V) ((Vs k : classSub N) : V) := hN.emb.isFunc_iff.2 hF
  refine h1.isFn.isFunc fun a ha => ?_
  have h2 := h1.app_mem ha
  have h3 : N (app (F : V) a) := hN.trans _ _ (Subtype.property _) h2
  exact (hN.emb.mem_Vs_iff (x := ⟨_, h3⟩) (hN.emb.isOrd_iff.1 hk)).2 (coe_mem_coe.1 h2)

/-- **Lemma 6.37**, for inner models with cover and approximation: let `δ` be an uncountable regular
cardinal, and let `N` be an inner model with the `δ`-cover and the `δ`-approximation property. If `κ > δ`
is a Vopěnka cardinal, then `κ` is a Vopěnka cardinal in `N`. -/
theorem isVopenka_classSub (k : classSub N) (hδk : δ ∈ (k : V)) (hk : IsVopenka (k : V)) :
    haveI := hN.zfc
    IsVopenka k := by
  have := hN.zfc
  have hkO := hk.1.1.1.1
  refine ⟨isInacc_classSub hN k hk.1, fun X P hX hP _ => ?_⟩
  have happ : ∀ (F a : classSub N), ((app F a : classSub N) : V) = app (F : V) a :=
    fun F a => hN.emb.map_app F a
  obtain ⟨a, b, i, hab, hbk, hi, h1⟩ := ld_exists_elemEmbP_mem hN hδ hω hc ha hδk hk
    (ld_isFunc_coe_Vs hN k X hkO hX) (ld_isFunc_coe_Vs hN k P hkO hP)
    fun a ha => happ X ⟨a, hN.trans _ _ k.2 ha⟩ ▸ Subtype.property _
  have hbN := hN.trans _ _ k.2 hbk
  refine ⟨⟨a, hN.trans _ _ hbN hab⟩, ⟨b, hbN⟩, ⟨i, hi⟩, coe_mem_coe.1 hab, coe_mem_coe.1 hbk, ?_⟩
  refine hN.emb.isElemEmbP_iff.1 ?_
  rw [hN.emb.map_app, hN.emb.map_app, hN.emb.map_app, hN.emb.map_app]
  exact h1

end Core

/-- **Lemma 6.37** (`lem:6.37`). Let `N` be a weak extender model for the supercompactness of `δ`, and
let `κ > δ` be a Vopěnka cardinal. Then `κ` is a Vopěnka cardinal in `N`.

The notes give no proof. They present the lemma as a consequence of the local character of Theorem 6.19,
and the proof applies this theorem as for extendible cardinals (Theorem 6.36). Let `⟨(X_a, P_a) : a < κ⟩`
belong to `N`, and let `L_a < κ` be strong limit cardinals with `cof(L_a) ≥ δ`, `a < L_a` and
`X_a ∈ V_{L_a}`. The Vopěnka property in `V`, for structures that code `δ`, `L_a`, `X_a` and `P_a`, gives
`j : V → M` with `j(δ) = δ`, `j(L_a) = L_b`, `j(X_a) = X_b`, `j(P_a) = P_b` and `V_{j(L_a)+1} ⊆ M`. By
Kunen's inconsistency theorem the critical point of `j` is greater than `δ`. Hence `j ↾ X_a ∈ N`, by
Theorem 6.19. -/
theorem lemma6_37 (hN : IsWeakExtenderModel N δ) (hδκ : δ ∈ κ) (hκ : IsVopenka κ) :
    haveI := hN.zfc
    IsVopenka (⟨κ, hN.ord κ hκ.1.1.1.1⟩ : classSub N) :=
  isVopenka_classSub hN.toIsInnerModel hN.supercompact.isInacc.1 hN.supercompact.2.1 (theorem6_26 hN).2
    (theorem6_26 hN).1 _ hδκ hκ

/-! ### Vopěnka cardinals and extendible cardinals -/

/-- `μ` is **`A`-extendible below `κ`**: for every `l` with `μ < l < κ` there is an elementary embedding
`i : (V_{l+1}, ∈, A ∩ V_{l+1}) → (V_{i(l)+1}, ∈, A ∩ V_{i(l)+1})` with critical point `μ` such that
`i(l) < κ` and `l < i(μ)`. -/
def IsExtendibleBelow {V : Type u} [L.Structure V] [IsZF V] (A μ κ : V) : Prop :=
  ∀ l, l ∈ κ → μ ∈ l → ∃ i, app i l ∈ κ ∧ IsElemEmbP i (Vs (succ l)) (A ∩ Vs (succ l))
    (Vs (succ (app i l))) (A ∩ Vs (succ (app i l))) ∧ IsCrit i μ ∧ l ∈ app i μ

@[defn] protected theorem DP.isExtendibleBelow {V : Type u} [L.Structure V] [IsZF V]
    {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsExtendibleBelow (f c) (g c) (h c) := by unfold IsExtendibleBelow; prove_def

@[defnu] protected theorem UP.isExtendibleBelow {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) : UP fun A c => IsExtendibleBelow (f A c) (g A c) (h A c) := by
  unfold IsExtendibleBelow; prove_up

/-- If `κ` is a Vopěnka cardinal and `A ⊆ V_κ`, then some `μ < κ` is `A`-extendible below `κ`.

Otherwise let `f(μ)` be the least `l` for which there is no embedding. The Vopěnka property for structures
that code `f ↾ (a + 1)` and `A ∩ V_{t(a)}`, where `t(a) > f(ν)` for all `ν ≤ a`, gives an embedding
`j : V → M` with `j(f ↾ (a + 1)) = f ↾ (b + 1)` and `j(A ∩ V_{t(a)}) = A ∩ V_{t(b)}`. Let `μ` be its
critical point. For `ν < μ` we have `j(f(ν)) = f(ν)`, and so `f(ν) < μ` by Kunen's inconsistency theorem.
Hence `f(ν) < j(μ)` for all `ν < j(μ)`, in particular `f(μ) < j(μ)`, and the restriction of `j` to
`V_{f(μ)+1}` contradicts the choice of `f(μ)`. -/
theorem IsVopenka.exists_isExtendibleBelow (hκ : IsVopenka κ) (A : V) :
    ∃ μ, μ ∈ κ ∧ IsExtendibleBelow A μ κ := by
  by_contra hcon
  have hκL : IsLim κ := hκ.1.1.1
  have hκO := hκL.1
  have hS := hκ.1.smallCard
  let E : V → V → Prop := fun μ l => ∃ i, app i l ∈ κ ∧ IsElemEmbP i (Vs (succ l)) (A ∩ Vs (succ l))
    (Vs (succ (app i l))) (A ∩ Vs (succ (app i l))) ∧ IsCrit i μ ∧ l ∈ app i μ
  let f : V → V := fun μ => lst fun l => l ∈ κ ∧ μ ∈ l ∧ ¬ E μ l
  have hf : ∀ μ, μ ∈ κ → f μ ∈ κ ∧ μ ∈ f μ ∧ ¬ E μ (f μ) := fun μ hμ => by
    obtain ⟨l, hl, hμl, h1⟩ : ∃ l, l ∈ κ ∧ μ ∈ l ∧ ¬ E μ l := by
      by_contra h
      push Not at h
      exact hcon ⟨μ, hμ, h⟩
    exact (lst_spec (P := fun l => l ∈ κ ∧ μ ∈ l ∧ ¬ E μ l) (hκO.mem hl) ⟨hl, hμl, h1⟩).2.1
  have hfd : DT fun c : Fin 1 → V => f (c 0) := by prove_def
  have hfd' : ∀ {m : ℕ} {g : (Fin m → V) → V}, DT g → DT fun c => f (g c) := fun hg =>
    hfd.subst (t := fun _ => _) fun _ => hg
  let t : V → V := fun a => bigU (succ a) fun ν => succ (succ (succ (f ν)))
  have ht : ∀ a, a ∈ κ → t a ∈ κ := fun a ha => hS.sup_mem ⟨_, hκL.2.2 a ha, .refl _⟩ (by prove_def)
    fun ν hν => hκL.2.2 _ (hκL.2.2 _ (hf ν (hκO.trans hν (hκL.2.2 a ha))).1)
  have hft : ∀ {a ν}, a ∈ κ → ν ∈ succ a → succ (succ (f ν)) ∈ t a := fun {a ν} ha hν =>
    (mem_bigU).2 ⟨ν, hν, mem_succ.2 (.inr rfl)⟩
  have hft' : ∀ {a ν}, a ∈ κ → ν ∈ succ a → succ (f ν) ∈ t a ∧ f ν ∈ t a := fun {a ν} ha hν =>
    have hO := hκO.mem (ht a ha)
    have h1 := hO.trans (mem_succ.2 (.inr rfl)) (hft ha hν)
    ⟨h1, hO.trans (mem_succ.2 (.inr rfl)) h1⟩
  let p : V → V := fun a => opair (t a) (opair (lam (succ a) f) (A ∩ Vs (t a)))
  obtain ⟨a, b, hab, hbκ, j, M, hj, hja, hjp, hMV⟩ := hκ.exists_isEmbedding (p := p) (by prove_def)
    fun a ha => by
      have h1 := ord_mem_Vs hκL (ht a ha)
      refine opair_mem_Vs hκL h1 (opair_mem_Vs hκL (mem_Vs_of_subset (y := prod (succ a) (t a)) ?_
        (prod_mem_Vs hκL (ord_mem_Vs hκL (hκL.2.2 a ha)) h1)) (mem_Vs_of_subset
          (fun z hz => (mem_inter.1 hz).2) (Vs_mem_Vs hκL (ht a ha))))
      exact ((isFn_lam _ hfd).isFunc fun ν hν => by rw [app_lam hν hfd]; exact (hft' ha hν).2).1
  have haκ := hκO.trans hab hbκ
  have haO := hκO.mem haκ
  have hbO := hκO.mem hbκ
  have htO := hκO.mem (ht b hbκ)
  have hjd := hj.def_j
  have hjo : ∀ x y, j (opair x y) = opair (j x) (j y) := fun x y =>
    hj.map_s1T (f := fun _ c => opair (c 0) (c 1)) (by prove_s1) ![x, y]
  have hjp' : opair (j (t a)) (opair (j (lam (succ a) f)) (j (A ∩ Vs (t a)))) = p b := by
    rw [← hjo, ← hjo]
    exact hjp
  obtain ⟨hjt, h1⟩ := opair_inj.1 hjp'
  obtain ⟨hjf, hjA⟩ := opair_inj.1 h1
  -- `V_{t(b)} ⊆ M`
  have hMt : ∀ x, x ∈ Vs (t b) → M x := fun x hx => by
    have h2 : t b ∈ rk (p b) := by
      have h4 : upair (t b) (opair (lam (succ b) f) (A ∩ Vs (t b))) ∈ p b := mem_upair.2 (.inr rfl)
      have h5 := (isOrd_rk (p b)).trans (rk_mem (mem_upair.2 (.inl rfl))) (rk_mem h4)
      rwa [rk_ord htO] at h5
    have hrO := isOrd_rk (p b)
    exact hMV x (Vs_mono htO hrO.succ.succ (fun z hz => mem_succ.2 (.inl (mem_succ.2 (.inl
      (hrO.trans hz h2))))) x hx)
  have hMt' : ∀ {α}, α ∈ t b → ∀ x, x ∈ Vs α → M x := fun hα x hx =>
    hMt x (Vs_mono (htO.mem hα) htO (htO.1 _ hα) x hx)
  -- the critical point
  have hne : j a ≠ a := fun h => mem_irrefl a (by rw [hja] at h; exact h ▸ hab)
  obtain ⟨hμO, hμ, hμ'⟩ := lst_spec (P := fun α => j α ≠ α) haO hne (DP.eq hjd (.var 0)).not
  have hμa := lst_subset (P := fun α => j α ≠ α) haO hne (DP.eq hjd (.var 0)).not
  have hcrit : IsCritP j (lst fun α => j α ≠ α) := ⟨hμO, fun β hβ => not_not.1 (hμ' β hβ), hμ⟩
  generalize (lst fun α => j α ≠ α) = μ at hμO hμ hμ' hμa hcrit
  have hμs : μ ∈ succ a := (hμO.mem_succ_iff haO).2 hμa
  have hμκ : μ ∈ κ := hκO.trans hμs (hκL.2.2 a haκ)
  have hsab : ∀ ν, ν ∈ succ a → ν ∈ succ b := fun ν hν => by
    rcases mem_succ.1 hν with h | rfl
    · exact mem_succ.2 (.inl (hbO.trans h hab))
    · exact mem_succ.2 (.inl hab)
  have hjμ : μ ∈ j μ := hj.lc_crit_mem hcrit
  have h2 : ∀ ν, ν ∈ μ → f ν ∈ μ := fun ν hν => by
    have hνa : ν ∈ succ a := haO.succ.trans hν hμs
    have h3 : j (f ν) = f ν := by
      have h4 := hj.map_app (lam (succ a) f) ν
      rwa [app_lam hνa hfd, hjf, hcrit.2.1 ν hν, app_lam (hsab ν hνa) hfd] at h4
    have hfO := htO.mem (hft' hbκ (hsab ν hνa)).2
    refine (hfO.mem_or_subset hμO).resolve_right fun h4 => hμ ?_
    refine hj.ld_eq_of_kunen hfO h3 (hMt' (hft hbκ (hsab ν hνa)))
      ((ord_mem_Vs_iff hfO.succ.succ hμO).2 (mem_succ.2 (.inl ((hμO.mem_succ_iff hfO).2 h4))))
  have h3 : f μ ∈ j μ := by
    have h4 := hj.map_s1T (f := fun _ c => sep (c 0) fun ν => app (c 1) ν ∈ c 0) (by prove_s1)
      ![μ, lam (succ a) f]
    have h5 : j (sep μ fun ν => app (lam (succ a) f) ν ∈ μ) =
        sep (j μ) fun ν => app (j (lam (succ a) f)) ν ∈ j μ := h4
    rw [show (sep μ fun ν => app (lam (succ a) f) ν ∈ μ) = μ from SetModel.ext fun ν =>
      (mem_sep).trans ⟨fun h => h.1, fun h => ⟨h, by
        rw [app_lam (haO.succ.trans h hμs) hfd]; exact h2 ν h⟩⟩] at h5
    have h6 : μ ∈ sep (j μ) fun ν => app (j (lam (succ a) f)) ν ∈ j μ := h5 ▸ hjμ
    have h7 := ((mem_sep).1 h6).2
    rwa [hjf, app_lam (hsab μ hμs) hfd] at h7
  -- the restriction of `j` to `V_{f(μ)+1}`
  obtain ⟨hfκ, hμf, h4⟩ := hf μ hμκ
  obtain ⟨h5, h6⟩ := hft' haκ hμs
  have hfO := hκO.mem hfκ
  have h7 : j (f μ) ∈ t b := hjt ▸ hj.mem_iff.2 h6
  have h8 : succ (j (f μ)) ∈ t b := by rw [← hj.map_succ, ← hjt]; exact hj.mem_iff.2 h5
  have h9 : j (Vs (succ (f μ))) = Vs (succ (j (f μ))) := by
    rw [hj.ld_map_Vs hfO.succ (by rw [hj.map_succ]; exact hMt' h8), hj.map_succ]
  have hint : ∀ {α β : V}, IsOrd β → α ∈ β → A ∩ Vs β ∩ Vs α = A ∩ Vs α := fun {α β} hβ hα =>
    SetModel.ext fun z => by
      rw [mem_inter, mem_inter, mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Vs_mono (hβ.mem hα) hβ (hβ.1 _ hα) z h.2⟩, h.2⟩⟩
  have h10 : j (A ∩ Vs (succ (f μ))) = A ∩ Vs (succ (j (f μ))) := by
    rw [← hint (hκO.mem (ht a haκ)) h5]
    refine (hj.map_s1T (f := fun _ c => c 0 ∩ c 1) (by prove_s1)
      ![A ∩ Vs (t a), Vs (succ (f μ))]).trans ?_
    change j (A ∩ Vs (t a)) ∩ j (Vs (succ (f μ))) = _
    rw [hjA, h9, hint htO h8]
  have hV : ∀ {α}, α ∈ succ (f μ) → app (lam (Vs (succ (f μ))) j) α = j α := fun hα =>
    app_lam ((ord_mem_Vs_iff hfO.succ (hfO.succ.mem hα)).2 hα) hjd
  have hfs : f μ ∈ succ (f μ) := mem_succ.2 (.inr rfl)
  have hμf' : μ ∈ succ (f μ) := mem_succ.2 (.inl hμf)
  refine h4 ⟨lam (Vs (succ (f μ))) j, ?_, ?_, ⟨fun α hα => ?_, ?_⟩, ?_⟩
  · rw [hV hfs]
    exact hκO.trans h7 (ht b hbκ)
  · have h11 := hj.isElemEmbP_lam (Vs (succ (f μ))) (A ∩ Vs (succ (f μ)))
    rw [h9, h10] at h11
    rw [hV hfs]
    exact h11
  · rw [hV (hfO.succ.trans hα hμf')]
    exact hcrit.2.1 α hα
  · rw [hV hμf']
    exact hjμ
  · rw [hV hμf']
    exact h3

/-- **Characterization of the Vopěnka cardinals**: an inaccessible cardinal `κ` is a Vopěnka cardinal
exactly if for every `A ⊆ V_κ` some `μ < κ` is `A`-extendible below `κ`. -/
theorem isVopenka_iff (hκ : IsInacc κ) :
    IsVopenka κ ↔ ∀ A, A ⊆ Vs κ → ∃ μ, μ ∈ κ ∧ IsExtendibleBelow A μ κ := by
  refine ⟨fun h A _ => h.exists_isExtendibleBelow A, fun h => ⟨hκ, fun X P hX hP _ => ?_⟩⟩
  have hκL : IsLim κ := hκ.1.1
  let F : V → V := fun a => opair a (opair (app X a) (app P a))
  have hFV : ∀ a, a ∈ κ → F a ∈ Vs κ := fun a ha =>
    opair_mem_Vs hκL (ord_mem_Vs hκL ha) (opair_mem_Vs hκL (hX.app_mem ha) (hP.app_mem ha))
  have hA : ∀ z, z ∈ repl κ F ↔ ∃ a, a ∈ κ ∧ z = F a := fun z => mem_repl
  obtain ⟨μ, hμ, h1⟩ := h (repl κ F) fun z hz => by
    obtain ⟨a, ha, rfl⟩ := (hA z).1 hz
    exact hFV a ha
  obtain ⟨l, hl, hlS, h2, -, -⟩ := exists_isStrongLimit_mem hκ isReg_omega hκ.2.1
    (hκL.1.union_mem hκ.2.1 (hκL.1.union_mem hμ ((mem_Vs hκL.1).1 (hFV μ hμ))))
  have hlO := hlS.1.1
  have hlL := hlS.1.isLim hlS.2.1
  have hωl := isOrd_omega.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) h2
  have hμl := (hκL.1.mem hμ).mem_of_subset_of_mem hlO
    (fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))) h2
  have hFl : F μ ∈ Vs l := (mem_Vs hlO).2 ((isOrd_rk _).mem_of_subset_of_mem hlO
    (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))) h2)
  have hFl' : F μ ∈ Vs (succ l) := Vs_mono hlO hlO.succ (fun z hz => mem_succ.2 (.inl hz)) _ hFl
  obtain ⟨i, hi, hE, hcrit, -⟩ := h1 l hl hμl
  have hiE := hE.isElemEmb.setEmb
  obtain ⟨j, M, hj, hji, -, -⟩ := exists_isEmbedding_of_setEmb hlL (lc_isLim_map hlL hiE) hωl hiE
  have h3 : j (F μ) ∈ repl κ F := by
    rw [hji _ hFl]
    exact (mem_inter.1 ((hE.pred_iff hFl').2 (mem_inter.2 ⟨(hA _).2 ⟨μ, hμ, rfl⟩, hFl'⟩))).1
  obtain ⟨b, hb, h4⟩ := (hA _).1 h3
  have hjo : ∀ x y, j (opair x y) = opair (j x) (j y) := fun x y =>
    hj.map_s1T (f := fun _ c => opair (c 0) (c 1)) (by prove_s1) ![x, y]
  have h5 : opair (j μ) (opair (j (app X μ)) (j (app P μ))) = F b := by
    rw [← hjo, ← hjo]
    exact h4
  obtain ⟨h6, h7⟩ := opair_inj.1 h5
  obtain ⟨h7, h8⟩ := opair_inj.1 h7
  refine ⟨μ, b, lam (app X μ) j, ?_, hb, h7 ▸ h8 ▸ hj.isElemEmbP_lam _ _⟩
  rw [← h6, hji μ (ord_mem_Vs hlL hμl)]
  exact hcrit.2

end Woodin2019
