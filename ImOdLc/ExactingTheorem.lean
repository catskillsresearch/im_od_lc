module

public import ImOdLc.ExactingLifting

/-!
# Exacting cardinals and HOD

Theorem 2.10 of Aguilera–Bagaria–Lücke: an exacting cardinal `λ` is regular in
`HOD_{V_λ}`, and therefore `V ≠ HOD`. The stage `V_ζ` with `ζ ∈ C^(3)` is replaced by
a limit stage reflecting the formulas used in the proof.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- For a limit cardinal, regularity in `M` is the negation of singularity in `M`. -/
theorem isRegularIn_iff {M : ZFClass.{u}} {lam : Cardinal.{u}} (hl : IsLimitOrd lam.ord) :
    IsRegularIn M lam.ord ↔ ¬ IsSingularIn M lam := by
  constructor
  · rintro ⟨_, r⟩ ⟨α, hα, f, hc, hf, cof⟩
    obtain ⟨γ, hγ, b⟩ := r α hα f hc hf
    obtain ⟨β, hβ, l⟩ := cof γ hγ
    exact not_le.2 (b β hβ) l
  · refine fun n => ⟨hl, fun α hα f hc hf => ?_⟩
    by_contra! cof
    exact n ⟨α, hα, f, hc, hf, cof⟩

theorem graphMem_ofg {α : Ordinal.{u}} {f : Ordinal.{u} → ZFSet.{u}} {a b : ZFSet.{u}} :
    GraphMem (ordinalFunctionGraph α f) a b ↔ ∃ β < α, a = β.toZFSet ∧ b = f β := by
  simp only [GraphMem, ordinalFunctionGraph, ZFSet.mem_range, ZFSet.pair_inj]
  constructor
  · rintro ⟨β, rfl, rfl⟩; exact ⟨β, β.toOrd.2, rfl, rfl⟩
  · rintro ⟨β, h, rfl, rfl⟩
    exact ⟨Ordinal.ToType.mk ⟨β, h⟩, by simp⟩

/-- `c` maps `δ` cofinally into `l`. -/
def CofIn (δ l c : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc δ l c ∧ ∀ γ ∈ l, ∃ β ∈ δ, ∃ η ∈ l, GraphMem c β η ∧ (γ ∈ η ∨ γ = η)

/-- `c` is a cofinal map from `δ` into `l` belonging to `HOD_{x}`. -/
def CofHOD (D : ZFClass.{u}) (x δ l c : ZFSet.{u}) : Prop := CofIn δ l c ∧ PHODDef D x c

/-- `c` is the least such map in the canonical well-ordering of `HOD_{x}`. -/
def LeastCof (D : ZFClass.{u}) (x δ l c : ZFSet.{u}) : Prop :=
  CofHOD D x δ l c ∧ ∀ d ∈ D, CofHOD D x δ l d → ¬ PODLT D x d c

theorem UniformDef.cofIn {α : Type} (δ l c : α) : UniformDef (InV.{u})
    (fun _ (v : α → ZFSet.{u}) => CofIn (v δ) (v l) (v c)) := by unfold CofIn; definability

set_option maxHeartbeats 4000000 in
theorem UniformDef.cofHOD {α : Type} (x δ l c : α) : UniformDef (InV.{u})
    (fun D (v : α → ZFSet.{u}) => CofHOD D (v x) (v δ) (v l) (v c)) := by
  unfold CofHOD; definability

set_option maxHeartbeats 8000000 in
theorem UniformDef.leastCof {α : Type} (x δ l c : α) : UniformDef (InV.{u})
    (fun D (v : α → ZFSet.{u}) => LeastCof D (v x) (v δ) (v l) (v c)) := by
  unfold LeastCof; definability

theorem mem_ofg {α : Ordinal.{u}} {f : Ordinal.{u} → ZFSet.{u}} {p : ZFSet.{u}} :
    p ∈ ordinalFunctionGraph α f ↔ ∃ β < α, p = ZFSet.pair β.toZFSet (f β) := by
  rw [ordinalFunctionGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨β, rfl⟩; exact ⟨β, β.toOrd.2, rfl⟩
  · rintro ⟨β, h, rfl⟩; exact ⟨Ordinal.ToType.mk ⟨β, h⟩, by simp⟩

theorem ofg_sub_prod {α lam : Ordinal.{u}} (hα : α ≤ lam) {f : Ordinal.{u} → Ordinal.{u}}
    (hf : ∀ β < α, f β < lam) :
    ordinalFunctionGraph α (fun β => (f β).toZFSet) ⊆ ZFSet.prod lam.toZFSet lam.toZFSet := by
  intro p hp
  obtain ⟨β, h, rfl⟩ := mem_ofg.1 hp
  exact mem_prod_pair ((toZFSet_mem_iff _ _).2 (h.trans_le hα)) ((toZFSet_mem_iff _ _).2 (hf β h))

theorem cofIn_ofg {α lam : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    (hf : ∀ β < α, f β < lam) (cof : ∀ γ < lam, ∃ β < α, γ ≤ f β) :
    CofIn α.toZFSet lam.toZFSet (ordinalFunctionGraph α fun β => (f β).toZFSet) := by
  refine ⟨⟨fun p hp => ?_, fun a ha => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨β, h, rfl⟩ := mem_ofg.1 hp
    exact mem_prod_pair ((toZFSet_mem_iff _ _).2 h) ((toZFSet_mem_iff _ _).2 (hf β h))
  · obtain ⟨β, h, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ha
    refine ⟨_, graphMem_ofg.2 ⟨β, h, rfl, rfl⟩, fun y hy => ?_⟩
    obtain ⟨_, _, e, rfl⟩ := graphMem_ofg.1 hy
    rw [Ordinal.toZFSet_injective e]
  · obtain ⟨γ, h, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hg
    obtain ⟨β, hb, l⟩ := cof γ h
    exact ⟨_, (toZFSet_mem_iff _ _).2 hb, _, (toZFSet_mem_iff _ _).2 (hf β hb),
      graphMem_ofg.2 ⟨β, hb, rfl, rfl⟩, l.lt_or_eq.imp ((toZFSet_mem_iff _ _).2) (congrArg _)⟩

/-- A set of pairs of ordinals that lies in `OD_Γ` lies in `HOD_Γ`. -/
theorem HODWith_of_prod {Γ : ZFClass.{u}} {lam : Ordinal.{u}} {c : ZFSet.{u}}
    (hc : c ∈ ODWith Γ) (hs : c ⊆ ZFSet.prod lam.toZFSet lam.toZFSet) : c ∈ HODWith Γ := by
  refine mem_HODWith.2 ⟨hc, fun p hp => HOD_subset_HODWith Γ ?_⟩
  obtain ⟨_, ha, _, hb, rfl⟩ := ZFSet.mem_prod.1 (hs hp)
  obtain ⟨_, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ha
  obtain ⟨_, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hb
  exact HOD_orderedPair (ordinal_mem_HOD _) (ordinal_mem_HOD _)

theorem cofHOD_sub {lam δ : Ordinal.{u}} {x c : ZFSet.{u}} (hδ : δ ≤ lam)
    (h : CofHOD (Univ : ZFClass.{u}) x δ.toZFSet lam.toZFSet c) :
    c ⊆ ZFSet.prod lam.toZFSet lam.toZFSet := fun p hp => by
  obtain ⟨_, ha, _, hb, rfl⟩ := ZFSet.mem_prod.1 (func_subset_prod h.1.1 hp)
  obtain ⟨_, l, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ha
  exact mem_prod_pair ((toZFSet_mem_iff _ _).2 (l.trans_le hδ)) hb

/-- Relation: `c` is the least cofinal map `δ → λ` in `HOD_{x}`. -/
def leastCofRel : VRel.{u} 3 := fun c a => LeastCof (Univ : ZFClass.{u}) (a 0) (a 1) (a 2) c

theorem leastCofRel_def : VRel.Definable.{u} leastCofRel :=
  VDef.of (UniformDef.leastCof (some 0) (some 1) (some 2) none)

/-- The core of the proof of Theorem 2.10: no `HOD_{x}` with `x ∈ V_λ` contains a cofinal
map into the exacting cardinal `λ` from a smaller ordinal. -/
theorem IsExacting.no_cofHOD {lam : Cardinal.{u}} (h : IsExacting lam) {x c0 : ZFSet.{u}}
    (hx : x ∈ (V lam.ord : ZFSet.{u})) {δ : Ordinal.{u}} (hδ : δ < lam.ord)
    (h0 : CofHOD (Univ : ZFClass.{u}) x δ.toZFSet lam.ord.toZFSet c0) : False := by
  obtain ⟨hl, -, -⟩ := h.cofinality
  let S := fun c => CofHOD (Univ : ZFClass.{u}) x δ.toZFSet lam.ord.toZFSet c
  obtain ⟨c, _, hc, min⟩ := (hodWithOrder_wo x).least S ⟨c0, pHODDef_iff.1 h0.2, h0⟩
  have lc : LeastCof (Univ : ZFClass.{u}) x δ.toZFSet lam.ord.toZFSet c :=
    ⟨hc, fun d _ hd => min d (pHODDef_iff.1 hd.2) hd⟩
  obtain ⟨ζ, hζ, R, r⟩ := exists_exactStage [⟨3, leastCofRel⟩]
    (by simp only [List.forall_mem_cons]; exact ⟨leastCofRel_def, by simp⟩) lam.ord
  have rc : ExpressedIn (V ζ) leastCofRel := r _ (List.mem_singleton_self _)
  let α := max x.rank δ + 1
  have hα : α < lam.ord := hl.2 _ (max_lt (mem_V_iff.1 hx) hδ)
  have dα : δ < α := (le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨X, J, e, fa⟩ := h.lift hζ hα
  have xv : x ∈ (V α : ZFSet.{u}) := mem_V_iff.2 ((le_max_left _ _).trans_lt (lt_add_one _))
  have lV := toZFSet_mem_V_iff.2 hζ
  have cV : c ∈ (V ζ : ZFSet.{u}) :=
    V_subset_of_mem (cofHOD_sub hδ.le hc) (prod_mem_V R.lim lV lV)
  obtain ⟨cX, cf⟩ := J.fix_unique rc (a := ![x, δ.toZFSet, lam.ord.toZFSet]) (c := c)
    (three_params (P := (· ∈ X)) (e.sub hx) (e.omem hδ) e.mem)
    (three_params (P := fun y => J.ap y = y) (e.fix_rank R hα.le fa x xv) (fa δ dα) e.fix) cV
    fun d _ => ⟨fun (ld : LeastCof Univ x δ.toZFSet lam.ord.toZFSet d) =>
      (((hodWithOrder_wo x).total (pHODDef_iff.1 ld.1.2) (pHODDef_iff.1 hc.2)).resolve_left
        (lc.2 d trivial ld.1)).resolve_right (ld.2 c trivial hc), fun q => q ▸ lc⟩
  obtain ⟨b, hb0, t, ht0, gr, le⟩ := hc.1.2 _ ((toZFSet_mem_iff _ _).2 e.crit_spec.1)
  obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hb0
  obtain ⟨t, ht, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ht0
  have bX := e.omem (hb.trans hδ)
  have tX := e.omem ht
  have hG : ExpressedIn (V ζ) graphRel := R.kunen ⟨2, graphRel⟩ (by simp [kunenRels])
  have gr' := (J.map_graph hG cX bX tX).2 gr
  rw [cf, fa b (hb.trans dα)] at gr'
  have same : J.ap t.toZFSet = t.toZFSet :=
    (funcValue_eq hc.1.1 gr').symm.trans (funcValue_eq hc.1.1 gr)
  have ge : J.crit lam.ord ≤ t := le.elim (fun m => ((toZFSet_mem_iff _ _).1 m).le)
    fun q => (Ordinal.toZFSet_injective q).le
  exact (e.lt_ord R ge ht).ne' ((e.fixed_iff ht).1 same)

/-- An exacting cardinal is regular in `HOD_{V_λ}` (Theorem 2.10). -/
theorem IsExacting.regular_in_HODWith {lam : Cardinal.{u}} (h : IsExacting lam) :
    IsRegularIn (HODWith (rankParams lam.ord)) lam.ord := by
  obtain ⟨hl, hw, -⟩ := h.cofinality
  refine (isRegularIn_iff hl).2 ?_
  rintro ⟨δ, hδ, f, hc, hf, cof⟩
  obtain ⟨x, hx, od⟩ := exists_single_param hl hw (mem_HODWith.1 hc).1
  exact h.no_cofHOD hx hδ ⟨cofIn_ofg hf cof,
    pHODDef_iff.2 (HODWith_of_prod od (ofg_sub_prod hδ.le hf))⟩

/-- An exacting cardinal is singular. -/
theorem IsExacting.singular {lam : Cardinal.{u}} (h : IsExacting lam) :
    IsSingularIn (Univ : ZFClass.{u}) lam := by
  obtain ⟨ζ, hζ, R, -⟩ := exists_exactStage [] (by simp) lam.ord
  obtain ⟨_, J, e⟩ := h.exactEmb hζ
  let f : Ordinal.{u} → Ordinal.{u} := fun β => J.critSeq lam.ord β.card.toNat
  refine ⟨Ordinal.omega0, e.omega_lt R.toReadyStage, f, trivial,
    fun _ _ => (e.critSeq_spec _).1, fun γ g => ?_⟩
  have g' : γ < ⨆ n, J.critSeq lam.ord n := by
    rw [show ⨆ n, J.critSeq lam.ord n = lam.ord from e.critSup_eq R.toReadyStage R.sup]; exact g
  obtain ⟨n, l⟩ := Ordinal.lt_iSup_iff.1 g'
  exact ⟨n, Ordinal.natCast_lt_omega0 n, by simpa [f] using l.le⟩

/-- **Theorem 2.10 of Aguilera–Bagaria–Lücke.** If ~λ~ is exacting, then ~λ~ is regular in
~HOD_{V_λ}~, and therefore ~HOD_{V_λ} ≠ V~. -/
theorem exactingRegularInHODWith : ExactingRegularInHODWith.{u} := by
  intro lam h
  refine ⟨h.regular_in_HODWith, ?_⟩
  obtain ⟨α, hα, f, -, hf, cof⟩ := h.singular
  exact ⟨ordinalFunctionGraph α fun β => (f β).toZFSet, fun m =>
    (isRegularIn_iff (h.cofinality.1)).1 h.regular_in_HODWith ⟨α, hα, f, m, hf, cof⟩⟩

/-- If there is an exacting cardinal, then ~V ≠ HOD~. -/
theorem exactingImpliesNotHOD : ExactingImpliesNotHOD.{u} :=
  exactingImpliesNotHOD_of_stronger exactingRegularInHODWith

end ImOdLc
