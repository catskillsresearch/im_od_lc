module

public import Woodin2019.Basic.InnerModels
public import SetModel.SetTheory.Magidor

/-!
# Normal measures of weak extender models

Let `N` be a weak extender model for the supercompactness of `δ`.

* `IsNormalMeasure.map_surj`: the image of a normal measure on `P_δ(l)` under a function from `l` onto
  `Y` is a normal measure on `P_δ(Y)`.
* `IsWeakExtenderModel.exists_measure_mem`: for every nonempty set `Y ∈ N` there is a normal measure
  `U` on `P_δ(Y)` with `P_δ(Y) ∩ N ∈ U` and `U ∩ N ∈ N`.
* `ae_exists_inter`: let `X ∈ N` and let `Y ∈ N` contain the subsets of `X` that belong to `N`. For
  almost all `s ∈ P_δ(Y)`, every subset `b ∈ N` of `s ∩ X` is `z ∩ s` for some `z ∈ s`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- The image of a normal measure on `P_δ(l)` under a function `f` from `l` onto `Y` is a normal
measure on `P_δ(Y)`. -/
theorem _root_.SetModel.IsNormalMeasure.map_surj {U l f Y : V} (hU : IsNormalMeasure U δ l)
    (hω : omega ∈ δ) (hf : IsFunc f l Y) (hs : ∀ y, y ∈ Y → ∃ ξ, ξ ∈ l ∧ app f ξ = y) :
    IsNormalMeasure (sep (power (Pk δ Y)) fun A => AEs U δ l fun s => repl s (app f) ∈ A) δ Y := by
  have hm : ∀ s z, z ∈ repl s (app f) ↔ ∃ ξ, ξ ∈ s ∧ z = app f ξ := fun s z => mem_repl
  have himPk : ∀ s, s ∈ Pk δ l → repl s (app f) ∈ Pk δ Y := fun s hs => mem_Pk.2 ⟨fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := (hm s z).1 hz
    exact hf.app_mem ((mem_Pk.1 hs).1 ξ hξ), SmallCard.repl (by prove_def) (mem_Pk.1 hs).2⟩
  let W : V := sep (power (Pk δ Y)) fun A => AEs U δ l fun s => repl s (app f) ∈ A
  have hW : ∀ A, A ∈ W ↔ A ⊆ Pk δ Y ∧ AEs U δ l fun s => repl s (app f) ∈ A := fun A => by
    rw [show W = sep (power (Pk δ Y)) fun A => AEs U δ l fun s => repl s (app f) ∈ A from rfl,
      mem_sep, mem_power]
  have hWP : ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) →
      (sep (Pk δ Y) P ∈ W ↔ AEs U δ l fun s => P (repl s (app f))) := fun {P} hP => by
    have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) :=
      fun hf => DP.comp₁ hP hf
    rw [hW]
    refine ⟨fun h => hU.ae_mono (by prove_def) (by prove_def) h.2 fun s _ hs =>
      ((mem_sep hP).1 hs).2,
      fun h => ⟨fun s hs => ((mem_sep hP).1 hs).1,
        hU.ae_mono (by prove_def) (by prove_def) h fun s hs h' =>
        (mem_sep hP).2 ⟨himPk s hs, h'⟩⟩⟩
  refine ⟨fun A hA => ((hW A).1 hA).1, fun h => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_,
    fun α k hα hk => ?_, fun x hx => ?_, fun k hk h => ?_⟩
  · obtain ⟨s, -, hs⟩ := hU.ae_exists (by prove_def) ((hW _).1 h).2
    exact notMem_empty _ hs
  · exact (hW B).2 ⟨hB,
      hU.ae_mono (by prove_def) (by prove_def) ((hW A).1 hA).2 fun s _ hs => hAB _ hs⟩
  · by_cases h : AEs U δ l fun s => repl s (app f) ∈ A
    · exact .inl ((hW A).2 ⟨hA, h⟩)
    · exact .inr ((hW _).2 ⟨fun z hz => (mem_sdiff.1 hz).1, hU.ae_mono (by prove_def) (by prove_def)
        (hU.ae_not (by prove_def) h) fun s hs h' => mem_sdiff.2 ⟨himPk s hs, h'⟩⟩)
  · exact (hWP (by prove_def)).2 (hU.ae_ball ⟨α, hα, .refl _⟩
      (R := fun ξ s => repl s (app f) ∈ app k ξ) (by prove_def)
      fun ξ hξ => ((hW _).1 (hk.app_mem hξ)).2)
  · obtain ⟨ξ, hξ, rfl⟩ := hs x hx
    exact (hWP (by prove_def)).2 (hU.ae_mono (by prove_def) (by prove_def)
        (hU.ae_fine hξ) fun s _ h => (hm s _).2 ⟨ξ, h, rfl⟩)
  · obtain ⟨ξ, hξ, h1⟩ :=
      hU.ae_normal hω (R := fun ξ s => app k (repl s (app f)) = app f ξ) (by prove_def)
        (hU.ae_mono (by prove_def) (by prove_def) ((hWP (by prove_def)).1 h) fun s _ hs =>
          (hm s _).1 hs)
    exact ⟨app f ξ, (hWP (by prove_def)).2 h1⟩

/-- The set `P_δ(Y) ∩ N` belongs to `N`, for `Y ∈ N` and a cardinal `δ`. -/
theorem sep_Pk_mem (hN : IsInnerModel N) (hδ : IsCard δ) {Y : V} (hY : N Y) : N (sep (Pk δ Y) N) := by
  have h1 := hN.sep_sizeLt_mem (hN.power_mem hY) hδ
  refine (congrArg N (ext fun s => ?_)).mp h1
  have h2 : s ∈ sep (sep (power Y) N) (fun z => SizeLt z δ) ↔ s ∈ sep (power Y) N ∧ SizeLt s δ := mem_sep
  rw [h2, mem_sep hN.definable, mem_sep hN.definable, mem_power, mem_Pk]
  tauto

/-- Let `N` be a weak extender model for the supercompactness of `δ`. For every nonempty set `Y ∈ N`
there is a normal measure `U` on `P_δ(Y)` with `P_δ(Y) ∩ N ∈ U` and `U ∩ N ∈ N`. -/
theorem _root_.Woodin2019.IsWeakExtenderModel.exists_measure_mem (hN : IsWeakExtenderModel N δ) {Y y₀ : V}
    (hY : N Y) (hy₀ : y₀ ∈ Y) :
    ∃ U, IsNormalMeasure U δ Y ∧ sep (Pk δ Y) N ∈ U ∧ N (sep U N) := by
  have hI := hN.toIsInnerModel
  have := hI.zfc
  have hδ := hN.supercompact
  have hN' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := fun h => hI.dp h
  obtain ⟨ζ, g, hζ, hg, ⟨⟨hgf, -⟩, hgs⟩, -⟩ := hI.exists_enum hY
  -- a function `f ∈ N` from an ordinal `l > δ` onto `Y`
  obtain ⟨l, hl, hζl, hδl⟩ : ∃ l, IsOrd l ∧ ζ ⊆ l ∧ δ ∈ l := by
    rcases hζ.mem_or_subset hδ.1.succ with h | h
    · exact ⟨succ δ, hδ.1.succ, fun x hx => hδ.1.succ.trans hx h, mem_succ.2 (.inr rfl)⟩
    · exact ⟨ζ, hζ, fun x hx => hx, h δ (mem_succ.2 (.inr rfl))⟩
  have hlN := hI.ord l hl
  obtain ⟨f', hf', hfs'⟩ := exists_fn (V := classSub N) (⟨l, hlN⟩ : classSub N)
    (R := fun ξ y => y ∈ (⟨Y, hY⟩ : classSub N) ∧
      (ξ ∈ (⟨ζ, hI.ord ζ hζ⟩ : classSub N) → y = app (⟨g, hg⟩ : classSub N) ξ)) (fun ξ hξ => by
        by_cases h : ξ ∈ (⟨ζ, hI.ord ζ hζ⟩ : classSub N)
        · refine ⟨_, hI.emb.mem_iff.1 ?_, fun _ => rfl⟩
          rw [hI.emb.map_app]
          exact hgf.app_mem (hI.emb.mem_iff.2 h)
        · exact ⟨⟨y₀, hI.trans _ _ hY hy₀⟩, hI.emb.mem_iff.1 hy₀, fun h' => absurd h' h⟩)
      (by prove_def)
  let f : V := (f' : V)
  have hfs : ∀ ξ, ξ ∈ l → app f ξ ∈ Y ∧ (ξ ∈ ζ → app f ξ = app g ξ) := fun ξ hξ => by
    have h := hfs' ⟨ξ, hI.trans _ _ hlN hξ⟩ (hI.emb.mem_iff.1 hξ)
    have h3 := hI.emb.mem_iff.2 h.1
    rw [hI.emb.map_app] at h3
    refine ⟨h3, fun h4 => ?_⟩
    have h5 := congrArg hI.emb (h.2 (hI.emb.mem_iff.1 h4))
    rwa [hI.emb.map_app, hI.emb.map_app] at h5
  have hfF : IsFunc f l Y := (hI.emb.isFn_iff.2 hf').isFunc fun ξ hξ => (hfs ξ hξ).1
  have hfS : ∀ y, y ∈ Y → ∃ ξ, ξ ∈ l ∧ app f ξ = y := fun y hy => by
    obtain ⟨ξ, hξ, rfl⟩ := hgs y hy
    exact ⟨ξ, hζl ξ hξ, (hfs ξ (hζl ξ hξ)).2 hξ⟩
  obtain ⟨U, hU, h1, h2⟩ := hN.exists_measure l hl hδl
  let T' : classSub N := ⟨_, sep_Pk_mem hI hδ.isCard hlN⟩
  let Y' : classSub N := ⟨_, sep_Pk_mem hI hδ.isCard hY⟩
  let u' : classSub N := ⟨_, h2⟩
  have hT : ∀ s, s ∈ (T' : V) ↔ s ∈ Pk δ l ∧ N s := fun s => mem_sep hI.definable
  have hY' : ∀ s, s ∈ (Y' : V) ↔ s ∈ Pk δ Y ∧ N s := fun s => mem_sep hI.definable
  have hu : ∀ s, s ∈ (u' : V) ↔ s ∈ U ∧ N s := fun s => mem_sep hI.definable
  have him : ∀ s : classSub N, ((repl s (app f') : classSub N) : V) = repl (s : V) (app f) := fun s =>
    hI.emb.map_repl (F' := app f) fun ξ _ => hI.emb.map_app f' ξ
  refine ⟨_, hU.map_surj hδ.2.1 hfF hfS, ?_, ?_⟩
  · refine (mem_sep (by prove_def)).2 ⟨mem_power.2 fun s hs => ((hY' s).1 hs).1, ?_⟩
    refine hU.ae_mono (P := N) hI.definable (by prove_def) h1 fun s hs hsN => (hY' _).2 ⟨?_, ?_⟩
    · refine mem_Pk.2 ⟨fun z hz => ?_, SmallCard.repl (by prove_def) (mem_Pk.1 hs).2⟩
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hz
      exact hfF.app_mem ((mem_Pk.1 hs).1 ξ hξ)
    · exact him ⟨s, hsN⟩ ▸ Subtype.property _
  · let w' : classSub N := sep (power Y') fun A => sep T' (fun s => repl s (app f') ∈ A) ∈ u'
    have hw : ∀ A, A ∈ w' ↔ A ⊆ Y' ∧ sep T' (fun s => repl s (app f') ∈ A) ∈ u' := fun A => by
      rw [← mem_power]; exact mem_sep
    have h3 : ∀ A : classSub N, ((sep T' (fun s => repl s (app f') ∈ A) : classSub N) : V) =
        sep (T' : V) fun s => repl s (app f) ∈ (A : V) := fun A =>
      hI.emb.map_sep (P' := fun s => repl s (app f) ∈ (A : V)) (fun s _ => by
        rw [hI.emb_apply, ← him s]; exact hI.emb.mem_iff (y := A)) (by prove_def) (by prove_def)
    have h4 : (w' : V) = sep (sep (power (Pk δ Y)) fun A => AEs U δ l fun s =>
        repl s (app f) ∈ A) N := ext fun A => by
      have h5 : A ∈ sep (sep (power (Pk δ Y)) fun A => AEs U δ l fun s => repl s (app f) ∈ A) N ↔
          (A ⊆ Pk δ Y ∧ AEs U δ l fun s => repl s (app f) ∈ A) ∧ N A := by
        rw [mem_sep hI.definable, mem_sep (by prove_def), mem_power]
      rw [h5]
      -- for `A ∈ N`, both sides are computed from `U ∩ N`
      have key : ∀ A : classSub N, A ∈ w' ↔
          (A : V) ⊆ Pk δ Y ∧ AEs U δ l fun s => repl s (app f) ∈ (A : V) := fun A => by
        have h6 : AEs U δ l (fun s => repl s (app f) ∈ (A : V)) ↔
            sep (T' : V) (fun s => repl s (app f) ∈ (A : V)) ∈ U := by
          constructor
          · intro h
            have h7 := hU.ae_and hδ.2.1 hI.definable (by prove_def) h1 h
            exact (congrArg (· ∈ U) (ext fun s => by
              rw [mem_sep (by prove_def), mem_sep (by prove_def), hT, and_assoc])).mp h7
          · intro h
            exact hU.mono _ _ h (fun s hs => by
              have h8 := (mem_sep (by prove_def)).1 hs
              exact (mem_sep (by prove_def)).2 ⟨((hT s).1 h8.1).1, h8.2⟩)
              fun s hs => ((mem_sep (by prove_def)).1 hs).1
        rw [hw, h6]
        refine and_congr ⟨fun h s hs => ?_, fun h s hs => ?_⟩ ?_
        · exact ((hY' s).1 (hI.emb.subset_iff.2 h s hs)).1
        · exact hI.emb.mem_iff.1 ((hY' _).2 ⟨h _ (hI.emb.mem_iff.2 hs), s.property⟩)
        · refine (hI.emb.mem_iff (y := u')).symm.trans ?_
          have h7 := h3 A
          rw [hI.emb_apply, hI.emb_apply, h7, hu]
          exact and_iff_left (h7 ▸ Subtype.property _)
      constructor
      · intro hA
        have hAN : N A := hI.trans _ _ w'.property hA
        exact ⟨(key ⟨A, hAN⟩).1 (hI.emb.mem_iff.1 hA), hAN⟩
      · rintro ⟨hA, hAN⟩
        exact hI.emb.mem_iff.2 ((key ⟨A, hAN⟩).2 hA)
    exact h4 ▸ w'.property

/-- Let `X ∈ N` and let `Y ∈ N` contain the subsets of `X` that belong to `N`. Let `U` be a normal
measure on `P_δ(Y)` with `P_δ(Y) ∩ N ∈ U` and `U ∩ N ∈ N`. Then for almost all `s`, every subset
`b ∈ N` of `s ∩ X` is `z ∩ s` for a subset `z ∈ s` of `X`. -/
theorem ae_exists_inter (hN : IsInnerModel N) (hδ : IsSupercompact δ) {X Y U : V} (hX : N X)
    (hY : N Y) (hXY : ∀ z, N z → z ⊆ X → z ∈ Y) (hU : IsNormalMeasure U δ Y)
    (h1 : sep (Pk δ Y) N ∈ U) (h2 : N (sep U N)) :
    AEs U δ Y fun s => ∀ b, N b → b ⊆ s → b ⊆ X → ∃ z, z ∈ s ∧ z ⊆ X ∧ b = z ∩ s := by
  have := hN.zfc
  have hω := hδ.2.1
  have hN' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := fun h => hN.dp h
  by_contra hcon
  -- the set `S` of the `s ∈ N` with a subset `b ∈ N` that is not of the form `z ∩ s`
  let X' : classSub N := ⟨X, hX⟩
  let T' : classSub N := ⟨_, sep_Pk_mem hN hδ.isCard hY⟩
  let u' : classSub N := ⟨_, h2⟩
  let S' : classSub N := sep T' fun s => ∃ b, b ⊆ s ∧ b ⊆ X' ∧ ∀ z, z ∈ s → z ⊆ X' → b ≠ z ∩ s
  have hS' : ∀ s, s ∈ S' ↔ s ∈ T' ∧ ∃ b, b ⊆ s ∧ b ⊆ X' ∧ ∀ z, z ∈ s → z ⊆ X' → b ≠ z ∩ s :=
    fun s => mem_sep
  obtain ⟨B', hB', hBs'⟩ := exists_fn S'
    (R := fun s b => b ⊆ s ∧ b ⊆ X' ∧ ∀ z, z ∈ s → z ⊆ X' → b ≠ z ∩ s)
    (fun s hs => ((hS' s).1 hs).2) (by prove_def)
  let z' : classSub N := sep X' fun x => sep S' (fun s => x ∈ app B' s) ∈ u'
  have hz' : ∀ x, x ∈ z' ↔ x ∈ X' ∧ sep S' (fun s => x ∈ app B' s) ∈ u' := fun x => mem_sep
  -- the same facts in `V`
  let S : V := (S' : V)
  let B : V := (B' : V)
  let z : V := (z' : V)
  have hST : ∀ s, s ∈ S → s ∈ (T' : V) := fun s hs =>
    hN.emb.mem_iff.2 ((hS' ⟨s, hN.trans _ _ S'.property hs⟩).1 (hN.emb.mem_iff.1 hs)).1
  have hT : ∀ s, s ∈ (T' : V) ↔ s ∈ Pk δ Y ∧ N s := fun s => mem_sep hN.definable
  have hu : ∀ s, s ∈ (u' : V) ↔ s ∈ U ∧ N s := fun s => mem_sep hN.definable
  have hne : ∀ b z s : classSub N, b ≠ z ∩ s ↔ (b : V) ≠ (z : V) ∩ (s : V) := fun b z s => by
    have h3 := hN.emb.map_inter z s
    exact not_congr ⟨fun h => (congrArg hN.emb h).trans h3, fun h => hN.emb.inj (h.trans h3.symm)⟩
  have hB : ∀ s, s ∈ S → app B s ⊆ s ∧ app B s ⊆ X ∧ ∀ z, z ∈ s → z ⊆ X → app B s ≠ z ∩ s :=
    fun s hs => by
    have hsN : N s := hN.trans _ _ S'.property hs
    obtain ⟨h3, h4, h5⟩ := hBs' ⟨s, hsN⟩ (hN.emb.mem_iff.1 hs)
    have h6 : ((app B' ⟨s, hsN⟩ : classSub N) : V) = app B s := hN.emb.map_app B' ⟨s, hsN⟩
    refine ⟨h6 ▸ hN.emb.subset_iff.2 h3, h6 ▸ hN.emb.subset_iff.2 h4, fun z hz hzX => ?_⟩
    have hzN : N z := hN.trans _ _ hsN hz
    exact h6 ▸ (hne _ _ _).1 (h5 ⟨z, hzN⟩ (hN.emb.mem_iff.1 hz) (hN.emb.subset_iff.1 hzX))
  have hz : ∀ x, x ∈ z ↔ x ∈ X ∧ AEs U δ Y fun s => s ∈ S ∧ x ∈ app B s := fun x => by
    have h3 : ∀ hx : N x, x ∈ X ∧ (AEs U δ Y fun s => s ∈ S ∧ x ∈ app B s) ↔ x ∈ z := fun hx => by
      have h4 : ((sep S' (fun s => (⟨x, hx⟩ : classSub N) ∈ app B' s) : classSub N) : V) =
          sep S fun s => x ∈ app B s :=
        hN.emb.map_sep (P' := fun s => x ∈ app B s) (fun s _ => by
          have h9 : ((app B' s : classSub N) : V) = app B s := hN.emb.map_app B' s
          change x ∈ app B (s : V) ↔ _
          rw [← h9]
          exact hN.emb.mem_iff (x := ⟨x, hx⟩) (y := app B' s)) (by prove_def) (by prove_def)
      have h5 : sep S (fun s => x ∈ app B s) = sep (Pk δ Y) fun s => s ∈ S ∧ x ∈ app B s :=
        ext fun s => by
          rw [mem_sep (by prove_def), mem_sep (by prove_def)]
          exact ⟨fun h => ⟨((hT s).1 (hST s h.1)).1, h⟩, fun h => h.2⟩
      refine Iff.trans (and_congr (hN.emb.mem_iff (x := ⟨x, hx⟩) (y := X')) ?_)
        ((hz' ⟨x, hx⟩).symm.trans hN.emb.mem_iff.symm)
      refine Iff.trans ?_ (hN.emb.mem_iff (y := u'))
      rw [hN.emb_apply, hN.emb_apply, h4, hu, h5]
      exact (and_iff_left (h5 ▸ h4 ▸ Subtype.property _)).symm
    constructor
    · intro hx
      exact (h3 (hN.trans _ _ z'.property hx)).2 hx
    · intro hx
      exact (h3 (hN.trans _ _ hX hx.1)).1 hx
  have hSU : AEs U δ Y fun s => s ∈ S := by
    refine hU.ae_mono (by prove_def) (by prove_def)
      (hU.ae_and hω hN.definable (by prove_def) h1 (hU.ae_not (by prove_def) hcon))
      fun s hs ⟨h3, h4⟩ => hN.emb.mem_iff.2 ((hS' ⟨s, h3⟩).2
        ⟨hN.emb.mem_iff.1 ((hT s).2 ⟨hs, h3⟩), ?_⟩)
    exact by_contra fun h => h4 fun b h5 h6 h7 => by_contra fun h8 =>
      h ⟨⟨b, h5⟩, hN.emb.subset_iff.1 h6, hN.emb.subset_iff.1 h7, fun z h9 h10 =>
        (hne _ _ _).2 fun h11 => h8 ⟨z, hN.emb.mem_iff.2 h9, hN.emb.subset_iff.2 h10, h11⟩⟩
  have hzY : z ∈ Y := hXY z z'.property fun x hx => ((hz x).1 hx).1
  -- `B(s) = z ∩ s` for almost all `s`
  have h3 : AEs U δ Y fun s => ∀ x, x ∈ s → (x ∈ app B s ↔ x ∈ z) := by
    refine hU.ae_diag hω (R := fun x s => (x ∈ app B s ↔ x ∈ z)) (by prove_def) fun x hx => ?_
    by_cases h : AEs U δ Y fun s => s ∈ S ∧ x ∈ app B s
    · refine hU.ae_mono (by prove_def) (by prove_def) h fun s _ hs => ?_
      exact iff_of_true hs.2 ((hz x).2 ⟨(hB s hs.1).2.1 x hs.2, h⟩)
    · refine hU.ae_mono (by prove_def) (by prove_def)
        (hU.ae_and hω (by prove_def) (by prove_def) hSU (hU.ae_not (by prove_def) h))
        fun s _ hs => iff_of_false (fun h5 => hs.2 ⟨hs.1, h5⟩) fun h5 => h ((hz x).1 h5).2
  obtain ⟨s, -, ⟨h4, h5⟩, h6⟩ := hU.ae_exists (by prove_def) (hU.ae_and hω (by prove_def)
    (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def) h3 hSU) (hU.ae_fine hzY))
  refine (hB s h5).2.2 z h6 (fun x hx => ((hz x).1 hx).1) (ext fun x => ?_)
  rw [mem_inter]
  exact ⟨fun h => ⟨(h4 x ((hB s h5).1 x h)).1 h, (hB s h5).1 x h⟩, fun h => (h4 x h.2).2 h.1⟩

end Woodin2019
