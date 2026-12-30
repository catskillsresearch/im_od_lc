module

public import Woodin2019.Section6.ImageModel
public import SetModel.SetTheory.WoodinLimit
public import SetModel.Embeddings.SetEmbeddings
public import Woodin2019.Section1.LargeCardinalsExtendible

/-!
# Reflection for weak extender models

Magidor's characterization of supercompact cardinals and its generalization to weak extender models,
Lemma 6.24 and Theorem 6.25 of the notes.

* `ReflEmb θ`: the statement of Theorem 6.25 for the class that the formula `θ` defines from a
  parameter, as one formula in all models.
* `theorem6_25`: reflection for weak extender models.
* `isWeakExtenderModel_true`: the universe is a weak extender model for each of its supercompact
  cardinals.
* `lemma6_24`: Magidor's characterization of supercompact cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

theorem _root_.SetModel.EndEmb.isElemEmb_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) {j M N : W} : IsElemEmb (e j) (e M) (e N) ↔ IsElemEmb j M N := by
  refine ⟨fun h => ⟨e.isFunc_iff.1 h.1, fun c hc s hs => ?_⟩, e.isElemEmb⟩
  have h1 := h.2 (e c) (e.map_Vs_omega ▸ e.mem_iff.2 hc) (e s) (e.map_FinSeq M ▸ e.mem_iff.2 hs)
  rwa [← e.map_cmp, ← e.map_Sat, ← e.map_Sat, e.mem_iff, e.mem_iff] at h1

theorem dp_inCls {W : Type u} [L.Structure W] [IsZF W] (θ : L.BoundedFormula Empty 2) (p : W) :
    DP fun c : Fin 1 → W => inCls θ ⟨W⟩ p (c 0) :=
  (UP.dp (P := fun A (c : Fin 2 → A) => inCls θ A (c 0) (c 1)) (by prove_up) ⟨W⟩).subst
    (t := ![fun _ => p, fun c => c 0]) fun i => by
      fin_cases i
      exacts [.const _, .var _]

/-- For the class `N` that `θ` defines from `p`: there are `δ' < Λ' < δ`, a set `a' ∈ V_{Λ'}` and an
elementary embedding `π : V_{Λ'+1} → V_{Λ+1}` with critical point `δ'`, such that `π(δ') = δ`,
`π(a') = a`, `π(N ∩ V_{Λ'}) = N ∩ V_Λ` and `π ↾ (N ∩ V_{Λ'}) ∈ N`. -/
def ReflEmb (θ : L.BoundedFormula Empty 2) (A : ZModel.{u}) (p δ Λ a : A) : Prop :=
  ∃ δ' Λ' a' π, δ' ∈ Λ' ∧ Λ' ∈ δ ∧ a' ∈ Vs Λ' ∧ IsElemEmb π (Vs (succ Λ')) (Vs (succ Λ)) ∧
    IsCrit π δ' ∧ app π δ' = δ ∧ app π a' = a ∧
      app π (sep (Vs Λ') fun x => inCls θ A p x) = sep (Vs Λ) (fun x => inCls θ A p x) ∧
        inCls θ A p (lam (sep (Vs Λ') fun x => inCls θ A p x) fun x => app π x)

theorem UP.reflEmb (θ : L.BoundedFormula Empty 2) :
    UP.{u} fun A (c : Fin 4 → A) => ReflEmb θ A (c 0) (c 1) (c 2) (c 3) := by
  unfold ReflEmb; prove_up

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ Λ a : V}

/-- **Theorem 6.25** (`thm:6.25`). Let `N` be a weak extender model for the supercompactness of `δ`.
For all `Λ > δ` and `a ∈ V_Λ` there are `δ' < Λ' < δ`, a set `a' ∈ V_{Λ'}` and an elementary embedding
`π : V_{Λ'+1} → V_{Λ+1}` such that

1. `δ'` is the critical point of `π`, `π(δ') = δ` and `π(a') = a`;
2. `π(N ∩ V_{Λ'}) = N ∩ V_Λ`;
3. `π ↾ (N ∩ V_{Λ'}) ∈ N`.

The notes cite this theorem from Woodin's work on suitable extender models. The proof here reflects
the embedding `j ↾ V_{Λ+1}` for the ultrapower embedding `j : V → M` by a normal fine ultrafilter on
`P_δ(l)`, for a large `l`: the class `j(N)` contains `j ↾ (N ∩ V_Λ)` and has the same elements in
`V_Λ` as `N`. -/
theorem theorem6_25 (hN : IsWeakExtenderModel N δ) (hΛ : IsOrd Λ) (hδΛ : δ ∈ Λ) (ha : a ∈ Vs Λ) :
    ∃ δ' Λ' a' π, δ' ∈ Λ' ∧ Λ' ∈ δ ∧ a' ∈ Vs Λ' ∧ IsElemEmb π (Vs (succ Λ')) (Vs (succ Λ)) ∧
      IsCrit π δ' ∧ app π δ' = δ ∧ app π a' = a ∧ app π (sep (Vs Λ') N) = sep (Vs Λ) N ∧
        N (lam (sep (Vs Λ') N) (app π)) := by
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact
  have hω := hδ.2.1
  have hδr : IsReg δ := hδ.isInacc.1
  obtain ⟨θ, p, hθ⟩ := exists_inCls hI.definable
  have hθ' : N = inCls θ ⟨V⟩ p := funext fun x => propext (hθ x)
  suffices h : ReflEmb θ ⟨V⟩ p δ Λ a by rw [hθ']; exact h
  -- a normal measure on `P_δ(l)` for a large cardinal `l`
  set X : V := Vs (succ Λ) with hXdef
  have hX : IsTrans X := isTrans_Vs hΛ.succ
  have hΛX : Λ ∈ X := (ord_mem_Vs_iff hΛ.succ hΛ).2 (mem_succ.2 (.inr rfl))
  have hδX : δ ∈ X := hX Λ hΛX δ hδΛ
  obtain ⟨l, hl, hlm⟩ := exists_hartogs X
  have hXl : X ≼ᶜ l := by
    obtain ⟨κ, hκ, h1, h2⟩ := SetModel.exists_card X
    exact h1.trans (leC_of_subset (hl.1.1 κ ((hlm κ).2 ⟨hκ.1, h2⟩)))
  have hmem : ∀ {α}, IsOrd α → α ∈ X → α ∈ l := fun h1 h2 =>
    (hlm _).2 ⟨h1, leC_of_subset (hX _ h2)⟩
  have hδl := hmem hδ.1 hδX
  have hΛl := hmem hΛ hΛX
  obtain ⟨U, hU, hU1, hU2⟩ := hN.exists_measure l hl.1 hδl
  have hj := hU.lc_isEmbedding hω
  have himg := hU.imCls_image hω hI hU1
  have hcr := hU.lc_isCritP hω hδr (hl.1.1 δ hδl)
  have hlj := hU.lc_mem_map hω hδr.isCard hl.1
  have hcl : ∀ Y : V, (∀ y, y ∈ Y → Ult U (Pk δ l) y) → Y ≼ᶜ l → Ult U (Pk δ l) Y :=
    fun _ => hU.lc_mem_of_subset hω
  have hback : ∀ x, imCls (jUlt U (Pk δ l)) N x → x ∈ Vs Λ → N x := fun x h1 h2 =>
    hU.mem_of_imCls hω hδr.isCard hl.1 hI hU1 hU2 hΛ (hl.1.1 Λ hΛl) (fun μ hμ h3 => hl.1.1 μ
      ((hlm μ).2 ⟨hμ, h3.trans (leC_of_subset (hX _ (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl)))))⟩)) h1 h2
  generalize hjdef : jUlt U (Pk δ l) = j at hj himg hcr hlj hback
  generalize hMdef : Ult U (Pk δ l) = M at hj hcl
  have hM := hj.isInnerModel
  have hzM := hj.isZFC
  have hTXa : a ∈ X := hX _ (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))) a ha
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  -- `V_{Λ+1}` and `j ↾ V_{Λ+1}` belong to `M`
  have hXM : ∀ x, x ∈ X → M x := by
    refine mem_induction (P := fun x => x ∈ X → M x)
      ((by prove_def : DP fun c : Fin 1 → V => c 0 ∈ X).imp (hM.dp (.var 0))) fun x ih hx => ?_
    exact hcl x (fun y hy => ih y hy (hX x hx y hy)) ((leC_of_subset (hX x hx)).trans hXl)
  have hπM : M (lam X j) := by
    refine hcl _ (fun z hz => ?_) (LeC.trans ?_ hXl)
    · obtain ⟨x, hx, rfl⟩ := (mem_lam hj.def_j).1 hz
      exact hM.opair (hXM x hx) (hj.mem x)
    · refine leC_of (F := pfst) (fun z hz => ?_) fun z z' hz hz' h => ?_
      · obtain ⟨x, hx, rfl⟩ := (mem_lam hj.def_j).1 hz
        simpa using hx
      · obtain ⟨x, hx, rfl⟩ := (mem_lam hj.def_j).1 hz
        obtain ⟨x', hx', rfl⟩ := (mem_lam hj.def_j).1 hz'
        simp only [pfst_opair] at h
        rw [h]
  -- `j ↾ (N ∩ V_Λ)` belongs to `j(N)`
  set T : V := sep (Vs Λ) N with hTdef
  have hTm : ∀ x, x ∈ T ↔ x ∈ Vs Λ ∧ N x := fun x => mem_sep hI.definable
  have hTN : N T := hI.Vs_mem hΛ
  have hTt : IsTrans T := fun x hx y hy => (hTm y).2
    ⟨isTrans_Vs hΛ x ((hTm x).1 hx).1 y hy, hI.trans _ _ ((hTm x).1 hx).2 hy⟩
  have hTX : T ⊆ X := fun x hx =>
    hX _ (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))) x ((hTm x).1 hx).1
  have hTX' : T ∈ X := by
    rw [hXdef, Vs_succ hΛ]
    exact mem_power.2 fun x hx => ((hTm x).1 hx).1
  obtain ⟨ζ, g, hζ, hg, hgb, -⟩ := hI.exists_enum hTN
  have hζl : ζ ⊆ l := hl.1.1 ζ ((hlm ζ).2 ⟨hζ, LeC.trans ⟨g, hgb.1⟩
    (leC_of_subset hTX)⟩)
  have hjT : imCls j N (lam T j) := imCls_lam hj hI himg hTt hg hgb hζ hζl
  have hP := isInnerModel_imCls hj hI
  have hTP : ∀ x, x ∈ T → imCls j N x := fun x hx =>
    (hP.of_opair (hP.trans _ _ hjT ((mem_lam hj.def_j).2 ⟨x, hx, rfl⟩))).1
  -- the embedding `j ↾ V_{Λ+1}` witnesses the statement in `M`
  have hΛM := hj.ord_mem hΛ
  refine (hj.up_iff (UP.reflEmb θ) ![p, δ, Λ, a]).1 ?_
  change ReflEmb θ ⟨classSub M⟩ (hj.toFun p) (hj.toFun δ) (hj.toFun Λ) (hj.toFun a)
  let e := classEmb hj.trans
  let L' : classSub M := ⟨Λ, hΛM⟩
  let π' : classSub M := ⟨lam X j, hπM⟩
  have hL' : IsOrd L' := e.isOrd_iff.1 hΛ
  have hv1 : ((Vs (succ L') : classSub M) : V) = X := by
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have hzM := hj.trans _ _ (Subtype.property _) hz
      have h1 := (e.mem_Vs_iff (x := ⟨z, hzM⟩) hL'.succ).2 (coe_mem_coe.1 hz)
      rwa [e.map_succ] at h1
    · refine coe_mem_coe.2 ((e.mem_Vs_iff (x := ⟨z, hXM z hz⟩) hL'.succ).1 ?_)
      rwa [e.map_succ]
  have hv2 : ((Vs (succ (hj.toFun Λ)) : classSub M) : V) = j X :=
    congrArg Subtype.val (hj.ut_eq (f := fun _ c => Vs (succ (c 0))) (by prove_up) ![Λ])
  have happ : ∀ x : classSub M, (x : V) ∈ X → ((app π' x : classSub M) : V) = j x := fun x hx => by
    refine (e.map_app π' x).trans ?_
    exact app_lam hx hj.def_j
  have hs1 : ((sep (Vs L') (fun x => inCls θ ⟨classSub M⟩ (hj.toFun p) x) : classSub M) : V) = T := by
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have hzM := hj.trans _ _ (Subtype.property _) hz
      obtain ⟨h1, h2⟩ := (mem_sep (dp_inCls θ _)).1 ((coe_mem_coe (x := ⟨z, hzM⟩)).1 hz)
      have h3 : z ∈ Vs Λ := (e.mem_Vs_iff (x := ⟨z, hzM⟩) hL').2 h1
      exact (hTm z).2 ⟨h3, hback z ((imCls_iff hj hθ).2 ⟨hzM, h2⟩) h3⟩
    · obtain ⟨hzM, h2⟩ := (imCls_iff hj hθ).1 (hTP z hz)
      exact (coe_mem_coe (x := ⟨z, hzM⟩)).2 ((mem_sep (dp_inCls θ _)).2
        ⟨(e.mem_Vs_iff (x := ⟨z, hzM⟩) hL').1 ((hTm z).1 hz).1, h2⟩)
  have hs2 : ((sep (Vs (hj.toFun Λ)) (fun x => inCls θ ⟨classSub M⟩ (hj.toFun p) x) : classSub M) : V) =
      j T := by
    have h1 := congrArg Subtype.val (hj.ut_eq (f := fun A c => sep (Vs (c 0)) fun x =>
      inCls θ A (c 1) x) (by prove_up) ![Λ, p])
    refine h1.trans ?_
    change j (sep (Vs Λ) fun x => inCls θ ⟨V⟩ p x) = j T
    rw [hTdef, hθ']
  refine ⟨⟨δ, hj.ord_mem hδ.1⟩, L', ⟨a, hXM a (hTXa)⟩, π', coe_mem_coe.1 hδΛ, coe_mem_coe.1 ?_,
    (e.mem_Vs_iff hL').1 ha, e.isElemEmb_iff.1 ?_, ⟨fun α hα => ?_, coe_mem_coe.1 ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (hj.isOrd_iff.2 hδ.1).trans hΛl hlj
  · change IsElemEmb (lam X j) ((Vs (succ L') : classSub M) : V)
      ((Vs (succ (hj.toFun Λ)) : classSub M) : V)
    rw [hv1, hv2]
    exact hj.isElemEmb_lam X
  · have hα' : (α : V) ∈ δ := coe_mem_coe.2 hα
    exact Subtype.ext ((happ α (hX _ hδX _ hα')).trans (hcr.2.1 _ hα'))
  · rw [happ _ hδX]
    exact hj.lc_crit_mem hcr
  · exact Subtype.ext (happ _ hδX)
  · exact Subtype.ext (happ _ hTXa)
  · refine Subtype.ext ((happ _ ?_).trans ?_)
    · rw [hs1]; exact hTX'
    · rw [hs1, hs2]
  · have h1 : ((lam (sep (Vs L') fun x => inCls θ ⟨classSub M⟩ (hj.toFun p) x) fun x => app π' x :
        classSub M) : V) = lam T j := by
      refine (e.map_lam (F' := app (lam X j)) fun x _ => e.map_app π' x).trans ?_
      change lam ((sep (Vs L') (fun x => inCls θ ⟨classSub M⟩ (hj.toFun p) x) : classSub M) : V) _ = _
      rw [hs1]
      exact lam_congr fun x hx => app_lam (hTX x hx) hj.def_j
    obtain ⟨h2, h3⟩ := (imCls_iff hj hθ).1 (h1 ▸ hjT)
    exact h3

/-- The universe is a weak extender model for the supercompactness of each supercompact cardinal. -/
theorem isWeakExtenderModel_true (hδ : IsSupercompact δ) :
    IsWeakExtenderModel (fun _ : V => True) δ where
  toIsInnerModel := isInnerModel_true
  supercompact := hδ
  exists_measure l hl hδl := by
    obtain ⟨U, hU⟩ := hδ.2.2 l hl (hl.1 δ hδl)
    have h1 : sep (Pk δ l) (fun _ => True) = Pk δ l := SetModel.ext fun s => by
      rw [mem_sep]; exact and_iff_left trivial
    have h2 : Pk δ l ∈ U := by
      exact hU.mono _ _ (hU.fine δ hδl) (hU.subset _ (hU.fine δ hδl)) fun _ hs => hs
    exact ⟨U, hU, by rw [h1]; exact h2, trivial⟩

/-- An elementary embedding `π : V_{Λ'+1} → V_{Λ+1}`, for a limit ordinal `Λ`, sends `Λ'` to `Λ`, and
`Λ'` is a limit ordinal. -/
theorem app_eq_of_setEmb {π Λ' : V} (hΛ : IsLim Λ) (hΛ' : IsOrd Λ')
    (h : SetEmb π (Vs (succ Λ')) (Vs (succ Λ))) : app π Λ' = Λ ∧ IsLim Λ' := by
  have hM := isTrans_Vs hΛ'.succ
  have hN := isTrans_Vs hΛ.1.succ
  have h1 : Λ' ∈ Vs (succ Λ') := (ord_mem_Vs_iff hΛ'.succ hΛ').2 (mem_succ.2 (.inr rfl))
  have h2 := h.func.app_mem h1
  have h3 : IsOrd (app π Λ') := h.isOrd hM hN h1 hΛ'
  have h4 := (h.all_d0_iff hM hN (P := fun _ c x => IsOrd x → x ∈ c 0 ∨ x = c 0)
    (by simp only [Fin.init]; prove_d0) ![Λ'] fun i => by fin_cases i; exact h1).2
      fun x hx hxO => mem_succ.1 ((ord_mem_Vs_iff hΛ'.succ hxO).1 hx)
  have h5 : app π Λ' = Λ := by
    rcases h4 Λ ((ord_mem_Vs_iff hΛ.1.succ hΛ.1).2 (mem_succ.2 (.inr rfl))) hΛ.1 with h5 | h5
    · rcases mem_succ.1 ((ord_mem_Vs_iff hΛ.1.succ h3).1 h2) with h6 | h6
      · exact (mem_irrefl _ (hΛ.1.trans h5 h6)).elim
      · exact h6
    · exact h5.symm
  exact ⟨h5, (h.d0_iff hM hN (P := fun _ c => IsLim (c 0)) (.isLim ⟨0, fun _ _ => rfl⟩) ![Λ'] fun i => by
    fin_cases i; exact h1).1 (by change IsLim (app π Λ'); rwa [h5])⟩

/-- **Lemma 6.24, Magidor** (`lem:6.24`). Let `δ` be an inaccessible cardinal. Then `δ` is
supercompact if and only if for all `Λ > δ` there are `δ' < Λ' < δ` and an elementary embedding
`π : V_{Λ'+1} → V_{Λ+1}` with critical point `δ'` and `π(δ') = δ`.

The notes cite this lemma. In the proof, the embeddings come from Theorem 6.25 for `N = V`. Conversely,
if there is no normal fine ultrafilter on `P_δ(l)`, then the embedding for a limit ordinal `Λ > l`
gives an ordinal `l' < Λ'` with no such ultrafilter on `P_{δ'}(l')`. But `l' < π(δ')`, and so the
family of all `A` with `π[l'] ∈ π(A)` is one. -/
theorem lemma6_24 (hδ : IsInacc δ) : IsSupercompact δ ↔ ∀ Λ, IsOrd Λ → δ ∈ Λ →
    ∃ δ' Λ' π, δ' ∈ Λ' ∧ Λ' ∈ δ ∧ IsElemEmb π (Vs (succ Λ')) (Vs (succ Λ)) ∧ IsCrit π δ' ∧
      app π δ' = δ := by
  constructor
  · intro h Λ hΛ hδΛ
    obtain ⟨δ', Λ', -, π, h1, h2, -, h3, h4, h5, -⟩ :=
      theorem6_25 (isWeakExtenderModel_true h) hΛ hδΛ (ord_mem_Vs_iff hΛ (hΛ.mem hδΛ) |>.2 hδΛ)
    exact ⟨δ', Λ', π, h1, h2, h3, h4, h5⟩
  · intro h
    have hδO := hδ.1.1.1
    refine ⟨hδO, hδ.2.1, fun l hl hδl => ?_⟩
    by_contra hne
    obtain ⟨Λ, hΛ, hlΛ⟩ := exists_isReg_mem _ hl
    have hδΛ : δ ∈ Λ := hδO.mem_of_subset_of_mem hΛ.1.1 hδl hlΛ
    obtain ⟨δ', Λ', π, h1, h2, h3, h4, h5⟩ := h Λ hΛ.1.1 hδΛ
    have hΛ' : IsOrd Λ' := hδO.mem h2
    obtain ⟨h6, hL⟩ := app_eq_of_setEmb hΛ.1 hΛ' h3.setEmb
    have hE : SetEmb π (Vs (succ Λ')) (Vs (succ (app π Λ'))) := by rw [h6]; exact h3.setEmb
    have hM := isTrans_Vs hΛ'.succ
    have hN := isTrans_Vs (h6.symm ▸ hΛ.1.1 : IsOrd (app π Λ')).succ
    have hD : D0 fun (A : ZModel.{u}) (c : Fin 3 → A) => ∃ l, l ∈ c 1 ∧ ∀ P, P ∈ c 2 → ∀ U, U ∈ c 2 →
        ¬ NMat (c 2) P U (c 0) l := by
      have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i :=
        fun i => ⟨i, fun _ _ => rfl⟩
      refine .bex (v 1) (.ball (v 2) (.ball (v 2) (.not ?_)))
      exact (D0.nMat.rename ![2, 4, 5, 0, 3]).congr fun _ _ => Iff.rfl
    obtain ⟨l', hl', h7⟩ := (hE.d0_iff hM hN hD ![δ', Λ', Vs Λ'] fun i => by
      fin_cases i <;> [exact (ord_mem_Vs_iff hΛ'.succ (hΛ'.mem h1)).2 (mem_succ.2 (.inl h1));
        exact (ord_mem_Vs_iff hΛ'.succ hΛ').2 (mem_succ.2 (.inr rfl));
        exact Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))]).1 (by
          change ∃ l, l ∈ app π Λ' ∧ ∀ P, P ∈ app π (Vs Λ') → ∀ U, U ∈ app π (Vs Λ') →
            ¬ NMat (app π (Vs Λ')) P U (app π δ') l
          rw [lc_map_Vs hL hE, h6, h5]
          exact ⟨l, hlΛ, fun P hP U hU h8 =>
            hne ⟨U, ((nMat_iff hΛ.1 hδΛ hlΛ).1 ⟨hP, hU, h8⟩).2⟩⟩)
    have h8 := lc_isNormalMeasure_der hL hE (hΛ'.mem h1) h1 hl' h4.1 (h5 ▸ hδO.trans hl' h2)
    obtain ⟨h9, h10, h11⟩ := (nMat_iff hL h1 hl').2 ⟨rfl, h8⟩
    exact h7 _ h9 _ h10 h11

/-- **Magidor's lemma with a parameter** (`lem:6.24`). Let `δ` be a supercompact cardinal. For all `Λ > δ`
and `a ∈ V_Λ` there are `δ' < Λ' < δ` and an elementary embedding `π : V_{Λ'+1} → V_{Λ+1}` with critical
point `δ'`, `π(δ') = δ` and `π(a') = a` for some `a' ∈ V_{Λ'}`. This is the first half of Lemma 6.24 for
embeddings that have a given set in their range, as in Theorem 6.25. -/
theorem lemma6_24_param (hδ : IsSupercompact δ) (hΛ : IsOrd Λ) (hδΛ : δ ∈ Λ) (ha : a ∈ Vs Λ) :
    ∃ δ' Λ' a' π, δ' ∈ Λ' ∧ Λ' ∈ δ ∧ a' ∈ Vs Λ' ∧ IsElemEmb π (Vs (succ Λ')) (Vs (succ Λ)) ∧
      IsCrit π δ' ∧ app π δ' = δ ∧ app π a' = a := by
  obtain ⟨δ', Λ', a', π, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    theorem6_25 (isWeakExtenderModel_true hδ) hΛ hδΛ ha
  exact ⟨δ', Λ', a', π, h1, h2, h3, h4, h5, h6, h7⟩

end Woodin2019
