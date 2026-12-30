module

public import Woodin2019.Section1.ExtendersHull
public import Woodin2019.Section1.ExtendersUltrapower
public import Mathlib.ModelTheory.DirectLimit

/-!
# The ultrapower by an extender as a direct limit (Section 1.4)

Let `j : N → M` be an elementary embedding between inner models, let `η` be an ordinal and let
`E = ⟨E_s : s ∈ [η]^{<ω}⟩` be the `N`-extender of length `η` defined by `j`.

* `extUF h hN hM hη s`: the ultrafilter `E_s`, and `extUlt h hN hM hη s`: the ultrapower `Ult₀(N, E_s)`.
* `extPull`: the map `f ↦ f ∘ π_ts` on functions, for `s ⊆ t`.
* `extMap`: the elementary embedding `e_ts : Ult₀(N, E_s) → Ult₀(N, E_t)` induced by `π_ts`.
* `text1_4_directLimit`: the ultrapowers `Ult₀(N, E_s)` with the maps `e_ts` form a directed system, and its
  direct limit is isomorphic to `(M_E, ∈)`, where the class of `f` in `Ult₀(N, E_s)` goes to `j_E(f)(s)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The finite subsets of `η`, ordered by inclusion. -/
def FinIdx (η : V) : Type u := {s : V // s ∈ fins η}

instance (η : V) : Preorder (FinIdx η) where
  le s t := s.1 ⊆ t.1
  le_refl _ := Subset.refl _
  le_trans _ _ _ := Subset.trans

instance (η : V) : IsDirectedOrder (FinIdx η) :=
  ⟨fun s t => ⟨⟨s.1 ∪ t.1, union_mem_fins s.2 t.2⟩, fun _ hz => mem_union.2 (.inl hz),
    fun _ hz => mem_union.2 (.inr hz)⟩⟩

instance (η : V) : Nonempty (FinIdx η) := ⟨⟨∅, empty_mem_fins η⟩⟩

/-- The function `f ∘ π_ts` on `[l]^{<ω}`. -/
noncomputable def extPull (l s t f : V) : V := lam (fins l) fun a => app f (posMap t s a)

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {N M : V → Prop} {j : V → V} {η : V}
  (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M) (hη : IsOrd η)

/-- The ultrafilter `E_s` on the sets in `N` of finite subsets of `η̄`. -/
noncomputable def extUF (s : FinIdx η) : haveI := hN.zfc
    UFOn (classSub N) ⟨fins (lenBase j η), (lc_fins_base h hN hM hη).1⟩ :=
  haveI := hN.zfc
  have hU := text1_4_ultrafilter h hN hM hη s.2
  have hsub : ∀ {A B : classSub N}, A ⊆ B ↔ (A : V) ⊆ B := fun {A B} =>
    (hN.emb.subset_iff (x := A) (y := B)).symm
  have h0 : ((∅ : classSub N) : V) = ∅ := hN.emb.map_empty
  have h1 : ∀ A B : classSub N, ((A ∩ B : classSub N) : V) = (A : V) ∩ B := hN.emb.map_inter
  have h2 : ∀ A B : classSub N, ((A \ B : classSub N) : V) = (A : V) \ B := hN.emb.map_sdiff
  { U := {A | (A : V) ∈ app (derExt N j η) s.1}
    subset := fun _ hA => hsub.2 (hU.subset _ hA).1
    empty_notMem := fun h => hU.empty_notMem (h0 ▸ h)
    inter := fun A B hA hB => by
      rw [Set.mem_ofPred_eq, h1]; exact hU.inter _ _ hA hB
    mono := fun _ B hA hAB hB => hU.mono _ _ hA (hsub.1 hAB) (hsub.1 hB) B.property
    ultra := fun A hA => (hU.ultra _ (hsub.1 hA) A.property).imp id fun h => by
      rw [Set.mem_ofPred_eq, h2]; exact h }

/-- The ultrapower `Ult₀(N, E_s)`. -/
abbrev extUlt (s : FinIdx η) : Type u := haveI := hN.zfc; (extUF h hN hM hη s).Ult

/-- **Łoś's theorem** for the ultrapower `Ult₀(N, E_s)` and an ultrapower embedding `j_E : N → M_E` of
`E`: a formula holds in `Ult₀(N, E_s)` at the classes of functions `f_i` if and only if it holds in `M_E`
at the sets `j_E(f_i)(s)`. -/
theorem extUF_los {jE : V → V} {ME : V → Prop} (hU : IsUltExt N (derExt N j η) η jE ME) (s : FinIdx η)
    (φ : L.BoundedFormula Empty n) (f : haveI := hN.zfc; Fin n → (extUF h hN hM hη s).Fnc) :
    haveI := hN.zfc; (φ.Realize Empty.elim fun i => (extUF h hN hM hη s).cls (f i)) ↔
      RC ME φ fun i => app (jE ((f i).1 : V)) s.1 := by
  have := hN.zfc
  have hE := hU.isInnerModel hN
  have hd := (lc_fins_base h hN hM hη).1
  obtain ⟨-, hdj, hsub⟩ := lc_fins_base hU.emb hN hE hη
  have hs := hdj ▸ hsub _ s.2
  rw [lc_lenBase_eq h hN hM hU] at hs
  obtain ⟨h1, h2⟩ := lc_los hU.emb hN hE φ hd hs fun i => (f i).1.property
  refine ((extUF h hN hM hη s).los φ f).trans (Iff.trans ?_ h2.symm)
  change ((sep _ _ : classSub N) : V) ∈ app (derExt N j η) s.1 ↔ _
  rw [lc_sep_rC hN φ ⟨_, hd⟩ fun i => (f i).1, lc_app_derExt h hN s.2]
  have h3 : ∀ z, z ∈ (sep (fins (lenBase j η)) fun z => RC N φ fun i => app ((f i).1 : V) z) →
      z ∈ fins (lenBase j η) := fun z hz => ((mem_sep (DP.rC hN.definable φ fun i => by
    prove_def)).1 hz).1
  exact ⟨fun h4 => (lc_mem_map_iff h hN hM hU s.2 h1 h3).2 h4.2.2,
    fun h4 => ⟨h3, h1, (lc_mem_map_iff h hN hM hU s.2 h1 h3).1 h4⟩⟩

/-! ### The maps `e_ts` -/

include hN hη in
/-- The function `f ∘ π_ts` represents at `t` the set that `f` represents at `s`. -/
theorem lc_app_extPull {M : V → Prop} {j : V → V} (h : IsClassEmb j N M) (hM : IsInnerModel M)
    {l s t f : V} (hl : IsOrd l) (hj : η ⊆ j l) (ht : t ∈ fins η) (hst : s ⊆ t) (hf : N f) :
    N (extPull l s t f) ∧ app (j (extPull l s t f)) t = app (j f) s := by
  have hOt : ∀ x, x ∈ t → IsOrd x := fun x hx => hη.mem (fins_subset ht x hx)
  have hself := posMap_self hOt hst
  obtain ⟨hpN, hpj⟩ := ld_emb_Vs_omega hN hM h (lc_pos_mem_Vs ht hst)
  unfold extPull
  rw [posMap_eq] at hself
  simp only [posMap_eq]
  set p := repl s (col t)
  have hF : S1T.{u} fun A (c : Fin 3 → A) => lam (fins (c 0)) fun a =>
      app (c 1) (sep a fun x => col a x ∈ c 2) :=
    .lam (by prove_s1) (.app (by prove_s1) (.sep (.var _) (.mem (.lc_col (by prove_s1) (by prove_s1))
      (by prove_s1))))
  have hc : ∀ i, N (![l, f, p] i) := fun i => by
    fin_cases i
    exacts [hN.ord _ hl, hf, hpN]
  have h1 := h.map_s1T hN hM hF _ hc
  change j (lam (fins l) fun a => app f (sep a fun x => col a x ∈ p)) =
    lam (fins (j l)) fun a => app (j f) (sep a fun x => col a x ∈ j p) at h1
  refine ⟨hN.s1T_mem hF _ hc, ?_⟩
  rw [h1, hpj, app_lam (fins_mono hj t ht), hself]

/-- The function `f ∘ π_ts` for a function `f` of `Ult₀(N, E_s)`, as a function of `Ult₀(N, E_t)`. -/
noncomputable def extFnc {s t : FinIdx η} (hst : s ≤ t) (f : haveI := hN.zfc; (extUF h hN hM hη s).Fnc) :
    haveI := hN.zfc; (extUF h hN hM hη t).Fnc :=
  haveI := hN.zfc
  ⟨⟨extPull (lenBase j η) s.1 t.1 (f.1 : V), (lc_app_extPull hN hη h hM (lc_lenBase h hN hM hη).1
    (lc_lenBase h hN hM hη).2.1 t.2 hst f.1.property).1⟩, hN.emb.isFn_iff.1 (isFn_lam _)⟩

theorem extFnc_los {jE : V → V} {ME : V → Prop} (hU : IsUltExt N (derExt N j η) η jE ME)
    {s t : FinIdx η} (hst : s ≤ t) (φ : L.BoundedFormula Empty n)
    (f : haveI := hN.zfc; Fin n → (extUF h hN hM hη s).Fnc) : haveI := hN.zfc
    (φ.Realize Empty.elim fun i => (extUF h hN hM hη t).cls (extFnc h hN hM hη hst (f i))) ↔
      φ.Realize Empty.elim fun i => (extUF h hN hM hη s).cls (f i) := by
  have := hN.zfc
  have hE := hU.isInnerModel hN
  rw [extUF_los h hN hM hη hU, extUF_los h hN hM hη hU]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  have hl := lc_lenBase hU.emb hN hE hη
  rw [lc_lenBase_eq h hN hM hU] at hl
  exact (lc_app_extPull hN hη hU.emb hE hl.1 hl.2.1 t.2 hst (f i).1.property).2

/-- Two functions of `Ult₀(N, E_s)` have the same class if and only if they represent the same element of
`M_E`. -/
theorem ext_cls_eq {jE : V → V} {ME : V → Prop} (hU : IsUltExt N (derExt N j η) η jE ME) (s : FinIdx η)
    (f g : haveI := hN.zfc; (extUF h hN hM hη s).Fnc) : haveI := hN.zfc
    (extUF h hN hM hη s).cls f = (extUF h hN hM hη s).cls g ↔
      app (jE (f.1 : V)) s.1 = app (jE (g.1 : V)) s.1 := by
  have := hN.zfc
  exact extUF_los h hN hM hη hU s (BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) :
    L.BoundedFormula Empty 2) ![f, g]

/-- The elementary embedding `e_ts : Ult₀(N, E_s) → Ult₀(N, E_t)`, for `s ⊆ t`, which the map
`π_ts : [η̄]^{|t|} → [η̄]^{|s|}` induces: the class of `f` goes to the class of `f ∘ π_ts`. -/
noncomputable def extMap {s t : FinIdx η} (hst : s ≤ t) :
    extUlt h hN hM hη s ↪ₑ[L] extUlt h hN hM hη t :=
  haveI := hN.zfc
  have hU := (text1_4_ultrapower h hN hM hη).2.2.2
  { toFun := Quotient.lift (fun f => (extUF h hN hM hη t).cls (extFnc h hN hM hη hst f)) fun f g hfg => by
      have h1 : (extUF h hN hM hη s).cls f = (extUF h hN hM hη s).cls g := Quotient.sound hfg
      exact (extFnc_los h hN hM hη hU hst (BoundedFormula.equal (Term.var (Sum.inr 0))
        (Term.var (Sum.inr 1)) : L.BoundedFormula Empty 2) ![f, g]).2 h1
    map_formula' := fun n φ c => by
      have key : ∀ {W : Type u} [L.Structure W] (c : Fin n → W),
          (BoundedFormula.relabel Sum.inr φ : L.BoundedFormula Empty n).Realize Empty.elim c ↔
            φ.Realize c := fun c => Formula.realize_relabel_sumInr φ
      choose f hf using fun i => (extUF h hN hM hη s).cls_surjective (c i)
      obtain rfl : c = fun i => (extUF h hN hM hη s).cls (f i) := funext fun i => (hf i).symm
      exact (key _).symm.trans ((extFnc_los h hN hM hη hU hst _ f).trans (key _)) }

theorem extMap_cls {s t : FinIdx η} (hst : s ≤ t) (f : haveI := hN.zfc; (extUF h hN hM hη s).Fnc) :
    haveI := hN.zfc; extMap h hN hM hη hst ((extUF h hN hM hη s).cls f) =
      (extUF h hN hM hη t).cls (extFnc h hN hM hη hst f) := rfl

/-- The element of `M_E` that `f ∘ π_ts` represents at `t`. -/
theorem app_extFnc {jE : V → V} {ME : V → Prop} (hU : IsUltExt N (derExt N j η) η jE ME)
    {s t : FinIdx η} (hst : s ≤ t) (f : haveI := hN.zfc; (extUF h hN hM hη s).Fnc) :
    haveI := hN.zfc; app (jE ((extFnc h hN hM hη hst f).1 : V)) t.1 = app (jE (f.1 : V)) s.1 := by
  have := hN.zfc
  have hE := hU.isInnerModel hN
  have hl := lc_lenBase hU.emb hN hE hη
  rw [lc_lenBase_eq h hN hM hU] at hl
  exact (lc_app_extPull hN hη hU.emb hE hl.1 hl.2.1 t.2 hst f.1.property).2

/-- The ultrapowers `Ult₀(N, E_s)` with the maps `e_ts` form a directed system. -/
instance extSystem : DirectedSystem (extUlt h hN hM hη)
    fun _ _ hst => (extMap h hN hM hη hst).toEmbedding where
  map_self := fun s x => by
    have := hN.zfc
    have hU := (text1_4_ultrapower h hN hM hη).2.2.2
    obtain ⟨f, rfl⟩ := (extUF h hN hM hη s).cls_surjective x
    exact (ext_cls_eq h hN hM hη hU s _ _).2 (app_extFnc h hN hM hη hU _ f)
  map_map := fun s t u hst htu x => by
    have := hN.zfc
    have hU := (text1_4_ultrapower h hN hM hη).2.2.2
    obtain ⟨f, rfl⟩ := (extUF h hN hM hη _).cls_surjective x
    refine (ext_cls_eq h hN hM hη hU _ _ _).2 ?_
    rw [app_extFnc h hN hM hη hU, app_extFnc h hN hM hη hU, app_extFnc h hN hM hη hU]

/-- The embedding of `Ult₀(N, E_s)` in `M_E`: the class of `f` goes to `j_E(f)(s)`. -/
noncomputable def extTo {jE : V → V} {ME : V → Prop} (hU : IsUltExt N (derExt N j η) η jE ME)
    (s : FinIdx η) : extUlt h hN hM hη s ↪ₑ[L] classSub ME :=
  haveI := hN.zfc
  { toFun := Quotient.lift (fun f => ⟨app (jE (f.1 : V)) s.1,
      lc_seedHull_sub hU.emb hN (hU.isInnerModel hN) hη ((lc_seedHull_iff hU.emb hN (hU.isInnerModel hN)
        hη).2 ⟨_, _, f.1.property, s.2, rfl⟩)⟩) fun f g hfg => by
      have h1 : (extUF h hN hM hη s).cls f = (extUF h hN hM hη s).cls g := Quotient.sound hfg
      exact Subtype.ext ((ext_cls_eq h hN hM hη hU s f g).1 h1)
    map_formula' := fun n φ c => by
      have key : ∀ {W : Type u} [L.Structure W] (c : Fin n → W),
          (BoundedFormula.relabel Sum.inr φ : L.BoundedFormula Empty n).Realize Empty.elim c ↔
            φ.Realize c := fun c => Formula.realize_relabel_sumInr φ
      choose f hf using fun i => (extUF h hN hM hη s).cls_surjective (c i)
      obtain rfl : c = fun i => (extUF h hN hM hη s).cls (f i) := funext fun i => (hf i).symm
      refine (key _).symm.trans (Iff.trans ?_ (key _))
      exact (rC_iff _ _).symm.trans (extUF_los h hN hM hη hU s _ f).symm }

/-- Running text of Section 1.4 (`txt:1.4-direct-limit`): the ultrapower `M_E` of `N` by `E` is the
transitive collapse of the direct limit of the ultrapowers `Ult₀(N, E_s)`, for `s ∈ [η]^{<ω}`, with the
elementary embeddings `e_ts : Ult₀(N, E_s) → Ult₀(N, E_t)`. The class of `f` in `Ult₀(N, E_s)` goes to
`j_E(f)(s)`. -/
theorem text1_4_directLimit {jE : V → V} {ME : V → Prop} (hU : IsUltExt N (derExt N j η) η jE ME) :
    ∃ Φ : Language.DirectLimit (extUlt h hN hM hη)
        (fun _ _ hst => (extMap h hN hM hη hst).toEmbedding) ≃[L] classSub ME,
      haveI := hN.zfc; ∀ (s : FinIdx η) (f : (extUF h hN hM hη s).Fnc),
        (Φ (Language.DirectLimit.of L (FinIdx η) (extUlt h hN hM hη)
          (fun _ _ hst => (extMap h hN hM hη hst).toEmbedding) s ((extUF h hN hM hη s).cls f)) : V) =
            app (jE (f.1 : V)) s.1 := by
  have := hN.zfc
  let F := Language.DirectLimit.lift L (FinIdx η) (extUlt h hN hM hη)
    (fun _ _ hst => (extMap h hN hM hη hst).toEmbedding) (fun s => (extTo h hN hM hη hU s).toEmbedding)
    fun s t hst x => by
      obtain ⟨f, rfl⟩ := (extUF h hN hM hη s).cls_surjective x
      exact Subtype.ext (app_extFnc h hN hM hη hU hst f)
  have hF : ∀ (s : FinIdx η) (f : (extUF h hN hM hη s).Fnc),
      (F (Language.DirectLimit.of L (FinIdx η) (extUlt h hN hM hη)
        (fun _ _ hst => (extMap h hN hM hη hst).toEmbedding) s ((extUF h hN hM hη s).cls f)) : V) =
          app (jE (f.1 : V)) s.1 := fun s f =>
    congrArg Subtype.val (Language.DirectLimit.lift_of _ _ _)
  have hsurj : Function.Surjective F := fun y => by
    obtain ⟨f, s, hf, hfn, hs, hy⟩ := hU.exists_rep y y.property
    rw [lc_lenBase_eq h hN hM hU] at hfn
    exact ⟨_, Subtype.ext ((hF ⟨s, hs⟩ ⟨⟨f, hf⟩, hN.emb.isFn_iff.1 hfn⟩).trans hy.symm)⟩
  exact ⟨{ toEquiv := Equiv.ofBijective F ⟨F.injective, hsurj⟩
           map_fun' := fun f x => F.map_fun f x
           map_rel' := fun r x => F.map_rel r x }, hF⟩

end Woodin2019
