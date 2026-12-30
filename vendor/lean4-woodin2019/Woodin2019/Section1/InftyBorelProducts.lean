module

public import Woodin2019.Section1.InftyBorel
public import SetModel.Determinacy.ConeMeasure
public import SetModel.Determinacy.WeakHomogeneity
public import SetModel.UniversallyBaire.RealQuantifiers

/-!
# Codes for subsets of finite powers of `ω^ω` (Section 1.6)

* `subC F w`: the code obtained from `w` if the function `F` replaces each atom by a code.
  `trC_subC`: it is true for the set `E` of atoms exactly if `w` is true for the set of the atoms
  `s` such that `F(s)` is true for `E`.
* `IsClosedFor N T X E`: closedness of `N` for the codes with atoms from `T`, interpreted as subsets
  of `X`, where `E x` is the set of the atoms that are true at `x`. `IsClosedFor.of_red`: it passes
  to a second interpretation, if the points of the second are the images of the points of the first,
  and codes in `N` express the atoms of the second in the first.
* `dgC en m j`: a code of `{x ∈ ω^ω | x(m) = j}`.
* `sect k x`: the point of `(ω^ω)^k` given by the real `x`; every point has this form.
  `boxC en k s`: a code of the set of the `x` such that the atom `s` is true at `sect k x`.
* `lemma1_54` (Lemma 1.54): `(∼_∞)`-closed inner models are `(∼_∞^(k))`-closed for all `k`.
* `mem_bSetk_emb`: the interpretation of the codes for subsets of `(ω^ω)^k` is absolute.
* `ib_exists_code_of_reals`: if `ω^ω ⊆ N`, then the sets of reals in `N` have codes in `N`.
* `remark1_56` (Remark 1.56): inner models that contain `ω^ω` are strongly `(∼_∞)`-closed.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Substitution -/

section Subst

open Classical

/-- One step of the substitution, from its values on the transitive closure. -/
noncomputable def subStep (F w h : V) : V :=
  if w = cAt (psnd w) then app F (psnd w) else if w = cUn (psnd w) then
    cUn (lam (dom (psnd w)) fun α => app h (app (psnd w) α)) else
      if w = cNg (psnd w) then cNg (app h (psnd w)) else ∅

@[defn] protected theorem DT.subStep {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => subStep (f c) (g c) (h c) := by
  unfold Woodin2019.subStep; prove_def

@[defnu] protected theorem UT.subStep {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) : UT fun A c => subStep (f A c) (g A c) (h A c) := by
  unfold Woodin2019.subStep; prove_up

/-- The code obtained from the code `w` by the replacement of every atom `(0, s)` by the code
`F(s)`. -/
noncomputable def subC (F w : V) : V := recT (subStep F) w

@[defn] protected theorem DT.subC {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => subC (f c) (g c) := by unfold Woodin2019.subC; prove_def

@[defnu] protected theorem UT.subC {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => subC (f A c) (g A c) := by unfold Woodin2019.subC; prove_up

variable {T T' E E' F s f v w η α : V}

theorem subC_eq : subC F w = subStep F w (lam (tc w) (subC F)) := recT_eq w

@[simp] theorem subC_cAt : subC F (cAt s) = app F s := by
  rw [subC_eq, subStep, show psnd (cAt s) = s by simp [cAt], ite_eq_left rfl]

theorem subC_cUn (hf : IsFn f η) : subC F (cUn f) = cUn (lam η fun α => subC F (app f α)) := by
  rw [subC_eq, subStep, show psnd (cUn f) = f by simp [cUn], ite_eq_right (cUn_ne_cAt),
    ite_eq_left rfl, hf.dom_eq]
  exact congrArg cUn (lam_congr fun α hα => app_lam (app_mem_tc_cUn hf hα))

@[simp] theorem subC_cNg : subC F (cNg w) = cNg (subC F w) := by
  rw [subC_eq, subStep, show psnd (cNg w) = w by simp [cNg], ite_eq_right (cNg_ne_cAt),
    ite_eq_right (cNg_ne_cUn), ite_eq_left rfl, app_lam mem_tc_cNg]

theorem isCodeOn_subC (hF : ∀ s, s ∈ T → IsCodeOn T' (app F s)) (hw : IsCodeOn T w) :
    IsCodeOn T' (subC F w) := by
  refine IsCodeOn.induction (P := fun w => IsCodeOn T' (subC F w)) (fun s hs => ?_)
    (fun f η hη h0 hf _ ih => ?_) (fun w _ ih => ?_) hw
  · rw [subC_cAt]; exact hF s hs
  · rw [subC_cUn hf]
    exact isCodeOn_cUn.2 ⟨η, hη, h0, isFn_lam η, fun α hα => by rw [app_lam hα]; exact ih α hα⟩
  · rw [subC_cNg]; exact isCodeOn_cNg.2 ih

/-- The truth of the code after a substitution. -/
theorem trC_subC (hw : IsCodeOn T w) :
    TrC E (subC F w) ↔ TrC (sep T fun s => TrC E (app F s)) w := by
  refine IsCodeOn.induction (P := fun w => TrC E (subC F w) ↔
    TrC (sep T fun s => TrC E (app F s)) w) (fun s hs => ?_) (fun f η hη h0 hf _ ih => ?_)
      (fun w _ ih => ?_) hw
  · rw [subC_cAt, trC_cAt, mem_sep]; exact (and_iff_right hs).symm
  · rw [subC_cUn hf, trC_cUn (isFn_lam η), trC_cUn hf]
    exact exists_congr fun α => and_congr_right fun hα => by rw [app_lam hα]; exact ih α hα
  · rw [subC_cNg, trC_cNg, trC_cNg, ih]

theorem map_subC {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (F w : W) : e (subC F w) = subC (e F) (e w) := by
  refine e.map_recT (fun x g => ?_) w
  have h1 : e (psnd x) = psnd (e x) := by simp
  unfold subStep
  rw [apply_ite e, apply_ite e, apply_ite e, e.map_app, e.map_empty, map_cUn, map_cNg, e.map_app,
    e.map_lam (F' := fun α => app (e g) (app (e (psnd x)) α)) fun w _ => by simp, e.map_dom, h1]
  simp only [← e.eq_iff, map_cAt, map_cUn, map_cNg, h1]

end Subst

/-! ### Closedness for an interpretation of the atoms -/

variable {N : V → Prop} {T T' X X' : V} {E E' : V → V}

/-- The class `N` is closed for the codes with atoms from `T` and their interpretation as subsets of
`X`: for all ordinals `α` the set of the pairs `(w, v) ∈ V_α ∩ N` of codes with
`{x ∈ X | w is true at x} = {x ∈ X | v is true at x}` belongs to `N`. The set of the atoms that are
true at `x` is `E x`. -/
def IsClosedFor (N : V → Prop) (T X : V) (E : V → V) : Prop :=
  ∀ α, IsOrd α → N (sep (Vs α) fun p => N p ∧ ∃ w v, p = opair w v ∧ IsCodeOn T w ∧
    IsCodeOn T v ∧ sep X (fun x => TrC (E x) w) = sep X fun x => TrC (E x) v)

theorem isSimClosed_iff : IsSimClosed N ↔
    IsClosedFor N (FinSeq omega) (Rl V) fun x => sep (FinSeq omega) fun s => s ⊆ x := Iff.rfl

theorem isSimClosedK_iff {k : V} : IsSimClosedK N k ↔
    IsClosedFor N (funcs k (FinSeq omega)) (RlPow k)
      fun x => sep (funcs k (FinSeq omega)) fun s => BoxAt k s x := Iff.rfl

/-- The sets with the codes `w` and `v` are equal exactly if this holds after the substitution. -/
theorem ib_red {F w v : V} {π : V → V} (hE : DT fun c : Fin 1 → V => E (c 0))
    (hE' : DT fun c : Fin 1 → V => E' (c 0)) (hT : ∀ x, x ∈ X → E x ⊆ T)
    (hπ : ∀ x, x ∈ X' → π x ∈ X) (hs : ∀ x, x ∈ X → ∃ y, y ∈ X' ∧ π y = x)
    (h : ∀ x, x ∈ X' → ∀ s, s ∈ T → (s ∈ E (π x) ↔ TrC (E' x) (app F s)))
    (hw : IsCodeOn T w) (hv : IsCodeOn T v) :
    sep X (fun x => TrC (E x) w) = sep X (fun x => TrC (E x) v) ↔
      sep X' (fun x => TrC (E' x) (subC F w)) = sep X' fun x => TrC (E' x) (subC F v) := by
  have hE₁ : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => E (f c) := fun hf =>
    hE.subst (t := fun _ => _) fun _ => hf
  have hE₂ : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => E' (f c) := fun hf =>
    hE'.subst (t := fun _ => _) fun _ => hf
  have h1 : ∀ x, x ∈ X' → (sep T fun s => TrC (E' x) (app F s)) = E (π x) := fun x hx =>
    SetModel.ext fun s => by
      rw [mem_sep]
      exact ⟨fun h2 => (h x hx s h2.1).2 h2.2, fun h2 => ⟨hT _ (hπ x hx) s h2,
        (h x hx s (hT _ (hπ x hx) s h2)).1 h2⟩⟩
  have h2 : ∀ x, x ∈ X' → ∀ u, IsCodeOn T u → (TrC (E' x) (subC F u) ↔ TrC (E (π x)) u) :=
    fun x hx u hu => by rw [trC_subC hu, h1 x hx]
  constructor
  · refine fun h3 => SetModel.ext fun x => ?_
    rw [mem_sep, mem_sep]
    refine and_congr_right fun hx => ?_
    have h4 : π x ∈ _ ↔ π x ∈ _ := iff_of_eq (congrArg (fun a => π x ∈ a) h3)
    rw [mem_sep, mem_sep, and_iff_right (hπ x hx), and_iff_right (hπ x hx)] at h4
    rw [h2 x hx w hw, h2 x hx v hv, h4]
  · refine fun h3 => SetModel.ext fun x => ?_
    rw [mem_sep, mem_sep]
    refine and_congr_right fun hx => ?_
    obtain ⟨y, hy, rfl⟩ := hs x hx
    have h4 : y ∈ _ ↔ y ∈ _ := iff_of_eq (congrArg (fun a => y ∈ a) h3)
    rw [mem_sep, mem_sep, and_iff_right hy, and_iff_right hy] at h4
    rw [← h2 y hy w hw, ← h2 y hy v hv, h4]

/-- **Transfer of closedness** along a surjection `π : X' → X` for which codes in `N` express the
atoms of the target: `F(s)` is a code of the set of the `x ∈ X'` such that `s` is true at `π(x)`. -/
theorem IsClosedFor.of_red (hc : IsClosedFor N T' X' E') (hN : IsInnerModel N) {F : V} {π : V → V}
    (hNT : N T) (hNF : N F) (hF : ∀ s, s ∈ T → IsCodeOn T' (app F s))
    (hE : DT fun c : Fin 1 → V => E (c 0)) (hE' : DT fun c : Fin 1 → V => E' (c 0))
    (hT : ∀ x, x ∈ X → E x ⊆ T) (hπ : ∀ x, x ∈ X' → π x ∈ X)
    (hs : ∀ x, x ∈ X → ∃ y, y ∈ X' ∧ π y = x)
    (h : ∀ x, x ∈ X' → ∀ s, s ∈ T → (s ∈ E (π x) ↔ TrC (E' x) (app F s))) :
    IsClosedFor N T X E := fun α hα => by
  have := hN.zfc
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hE₁ : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => E (f c) := fun hf =>
    hE.subst (t := fun _ => _) fun _ => hf
  have hE₂ : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => E' (f c) := fun hf =>
    hE'.subst (t := fun _ => _) fun _ => hf
  obtain ⟨l, hl, hβl, -⟩ := exists_add_omega (isOrd_rk (repl (Vs α) (subC F)))
  have hrl : ∀ {w : V}, w ∈ Vs α → subC F w ∈ Vs l := fun {w} hw =>
    (mem_Vs hl.1).2 (hl.1.trans (rk_mem (mem_repl_of_mem hw)) hβl)
  let S : V := sep (Vs l) fun p => N p ∧ ∃ w v, p = opair w v ∧ IsCodeOn T' w ∧ IsCodeOn T' v ∧
    sep X' (fun x => TrC (E' x) w) = sep X' fun x => TrC (E' x) v
  have hS : N S := hc l hl.1
  have hop : ∀ w v : classSub N, opair (w : V) (v : V) = hN.emb (opair w v) := fun w v =>
    (hN.emb.map_opair w v).symm
  have hsb : ∀ w : classSub N, subC F (w : V) = hN.emb (subC ⟨F, hNF⟩ w) := fun w =>
    (map_subC hN.emb ⟨F, hNF⟩ w).symm
  have hcd : ∀ w : classSub N, IsCodeOn T (w : V) ↔ IsCodeOn (⟨T, hNT⟩ : classSub N) w := fun w =>
    isCodeOn_emb hN.emb (T := ⟨T, hNT⟩)
  have h1 : (sep (Vs α) fun p => N p ∧ ∃ w v, p = opair w v ∧ IsCodeOn T w ∧ IsCodeOn T v ∧
      sep X (fun x => TrC (E x) w) = sep X fun x => TrC (E x) v) = sep (sep (Vs α) N) fun p =>
        ∃ w v, p = opair w v ∧ IsCodeOn T w ∧ IsCodeOn T v ∧ opair (subC F w) (subC F v) ∈ S := by
    refine SetModel.ext fun p => ?_
    rw [mem_sep, mem_sep, mem_sep, and_assoc]
    refine and_congr_right fun hp => and_congr_right fun hpN => exists_congr fun w =>
      exists_congr fun v => and_congr_right fun hpe => and_congr_right fun hw =>
        and_congr_right fun hv => ?_
    subst hpe
    have hwv := hN.of_opair hpN
    have h2 := isTrans_Vs hα _ hp _ (mem_upair.2 (.inr rfl) : upair w v ∈ opair w v)
    have hwα : w ∈ Vs α := isTrans_Vs hα _ h2 _ (by simp)
    have hvα : v ∈ Vs α := isTrans_Vs hα _ h2 _ (by simp)
    rw [mem_sep, ib_red hE hE' hT hπ hs h hw hv]
    constructor
    · refine fun h3 => ⟨opair_mem_Vs hl (hrl hwα) (hrl hvα), ?_, _, _, rfl, isCodeOn_subC hF hw,
        isCodeOn_subC hF hv, h3⟩
      rw [hsb ⟨w, hwv.1⟩, hsb ⟨v, hwv.2⟩]
      exact hN.opair (Subtype.property _) (Subtype.property _)
    · rintro ⟨-, -, w', v', h3, -, -, h4⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
      exact h4
  rw [h1]
  refine hN.sep_mem (hN.Vs_mem hα) ?_
  refine (by prove_def : DP fun d : Fin 1 → classSub N => ∃ w v, d 0 = opair w v ∧
    IsCodeOn (⟨T, hNT⟩ : classSub N) w ∧ IsCodeOn (⟨T, hNT⟩ : classSub N) v ∧
      opair (subC ⟨F, hNF⟩ w) (subC ⟨F, hNF⟩ v) ∈ (⟨S, hS⟩ : classSub N)).congr fun d => ?_
  refine Iff.symm ⟨?_, ?_⟩
  · rintro ⟨w, v, h2, h3, h4, h5⟩
    refine ⟨w, v, by rw [h2]; exact (hop w v).symm, (hcd w).2 h3, (hcd v).2 h4, ?_⟩
    rw [hsb, hsb, ← hN.emb.map_opair]; exact hN.emb.mem_iff.2 h5
  · rintro ⟨w, v, h2, h3, h4, h5⟩
    have hwv : N w ∧ N v := hN.of_opair (h2 ▸ (d 0).property)
    obtain ⟨w, rfl⟩ : ∃ w' : classSub N, (w' : V) = w := ⟨⟨w, hwv.1⟩, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v' : classSub N, (v' : V) = v := ⟨⟨v, hwv.2⟩, rfl⟩
    refine ⟨w, v, hN.emb.inj (h2.trans (hop w v)), (hcd w).1 h3, (hcd v).1 h4, ?_⟩
    rw [hsb, hsb, ← hN.emb.map_opair] at h5; exact hN.emb.mem_iff.1 h5

/-! ### Codes for conditions on the digits -/

section Digits

open Classical

/-- A code of the intersection of the sets with the codes `G(i)`, `i ∈ η`. -/
noncomputable def anC (η : V) (G : V → V) : V := cNg (cUn (lam η fun i => cNg (G i)))

/-- A code of the empty set, for the atoms from `ω^{<ω}`. -/
noncomputable def falC : V := cNg (cAt ∅)

/-- A code of the set `{x ∈ ω^ω | x(m) = j}`: the union of the sets `[en(n)]` for the `n < ω` such
that `en(n)` has the digit `j` at the place `m`, where `en` is an enumeration of `ω^{<ω}`. -/
noncomputable def dgC (en m j : V) : V :=
  cUn (lam omega fun n =>
    if m ∈ dom (app en n) ∧ app (app en n) m = j then cAt (app en n) else falC)

variable {T E η m j en k s x : V} {G : V → V}

@[defn] protected theorem DT.anC {f : (Fin n → V) → V} {G : (Fin n → V) → V → V} (hf : DT f)
    (hG : DT fun c : Fin (n + 1) → V => G (Fin.init c) (c (Fin.last n))) :
    DT fun c => anC (f c) (G c) := by
  have hG' := @DT.closed₁ _ _ _ G hG
  unfold Woodin2019.anC; prove_def

@[defn] protected theorem DT.dgC {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => dgC (f c) (g c) (h c) := by
  unfold Woodin2019.dgC Woodin2019.falC; prove_def

theorem isCodeOn_anC (hη : IsOrd η) (h0 : η ≠ ∅) (h : ∀ i, i ∈ η → IsCodeOn T (G i))
    (hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def) : IsCodeOn T (anC η G) := by
  have hG' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  exact isCodeOn_cNg.2 (isCodeOn_cUn.2 ⟨η, hη, h0, isFn_lam η, fun i hi => by
    rw [app_lam hi]; exact isCodeOn_cNg.2 (h i hi)⟩)

theorem trC_anC (hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def) :
    TrC E (anC η G) ↔ ∀ i, i ∈ η → TrC E (G i) := by
  have hG' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  rw [anC, trC_cNg, trC_cUn (isFn_lam η)]
  constructor
  · exact fun h i hi => by_contra fun h1 => h ⟨i, hi, by rw [app_lam hi, trC_cNg]; exact h1⟩
  · rintro h ⟨i, hi, h1⟩
    rw [app_lam hi, trC_cNg] at h1
    exact h1 (h i hi)

/-- The function `en` lists the finite sequences of natural numbers. -/
def IsEnum (en : V) : Prop :=
  IsFunc en omega (FinSeq omega) ∧ ∀ s, s ∈ FinSeq (omega : V) → ∃ n, n ∈ (omega : V) ∧ app en n = s

variable (V) in
theorem exists_isEnum : ∃ en : V, IsEnum en := by
  obtain ⟨g, hg, hi⟩ := FinSeq_omega_leC (V := V)
  have h1 : ∀ s, s ∈ FinSeq (omega : V) →
      sUnion (sep (FinSeq omega) fun t => app g t = app g s) = s := fun s hs => by
    refine SetModel.ext fun z => ?_
    rw [mem_sUnion]
    constructor
    · rintro ⟨t, ht, hz⟩
      obtain ⟨ht, h2⟩ := (mem_sep).1 ht
      exact hi t s ht hs h2 ▸ hz
    · exact fun hz => ⟨s, (mem_sep).2 ⟨hs, rfl⟩, hz⟩
  refine ⟨lam omega fun n => sUnion (sep (FinSeq omega) fun s => app g s = n),
    (isFn_lam _).isFunc fun n hn => ?_, fun s hs => ⟨app g s, hg.app_mem hs, ?_⟩⟩
  · rw [app_lam hn]
    by_cases h : ∃ s, s ∈ FinSeq (omega : V) ∧ app g s = n
    · obtain ⟨s, hs, rfl⟩ := h; rw [h1 s hs]; exact hs
    · have h2 : sUnion (sep (FinSeq omega) fun s => app g s = n) = ∅ := by
        refine SetModel.ext fun z => iff_of_false (fun hz => ?_) (notMem_empty z)
        obtain ⟨t, ht, -⟩ := mem_sUnion.1 hz
        exact h ⟨t, (mem_sep).1 ht⟩
      rw [h2]; exact empty_mem_FinSeq _
  · rw [app_lam (hg.app_mem hs), h1 s hs]

/-- The set of the atoms from `ω^{<ω}` that are true at the real `x`. -/
noncomputable def atR (x : V) : V := sep (FinSeq omega) fun s => s ⊆ x

@[defn] protected theorem DT.atR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => atR (f c) := by
  unfold Woodin2019.atR; prove_def

theorem mem_atR : s ∈ atR x ↔ s ∈ FinSeq (omega : V) ∧ s ⊆ x := mem_sep

theorem not_trC_falC : ¬ TrC (atR x) falC := by
  rw [falC, trC_cNg, trC_cAt, not_not, mem_atR]
  exact ⟨empty_mem_FinSeq _, fun _ h => (notMem_empty _ h).elim⟩

theorem isBC_dgC (hen : IsEnum en) : IsBC (dgC en m j) := by
  refine isBC_cUn.2 ⟨omega, isOrd_omega, nonempty_iff.2 ⟨_, empty_mem_omega⟩, isFn_lam _,
    fun n hn => ?_⟩
  rw [app_lam hn]
  split_ifs with h
  · exact isBC_cAt.2 (hen.1.app_mem hn)
  · exact isBC_cNg.2 (isBC_cAt.2 (empty_mem_FinSeq _))

/-- The meaning of the code `dgC en m j`. -/
theorem trC_dgC (hen : IsEnum en) (hx : x ∈ Rl V) (hm : m ∈ (omega : V)) :
    TrC (atR x) (dgC en m j) ↔ app x m = j := by
  rw [dgC, trC_cUn (isFn_lam _)]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [app_lam hn] at h
    split_ifs at h with h1
    · obtain ⟨h2, h3⟩ := mem_atR.1 (trC_cAt.1 h)
      obtain ⟨l, hl, hs⟩ := mem_FinSeq.1 h2
      rw [hs.dom_eq] at h1
      have h4 := h3 _ (hs.opair_app_mem h1.1)
      rw [← h1.2]
      exact (((mem_Rl.1 hx).opair_mem_iff hm).1 h4).symm
    · exact (not_trC_falC h).elim
  · intro h
    have h1 : rst x (succ m) ∈ FinSeq (omega : V) :=
      (mem_Rl.1 hx).rst_mem_FinSeq (succ_mem_omega hm)
    obtain ⟨n, hn, h2⟩ := hen.2 _ h1
    have h3 := (mem_Rl.1 hx).rst (mem_omega_subset (succ_mem_omega hm))
    have h4 : m ∈ succ m := mem_succ.2 (.inr rfl)
    refine ⟨n, hn, ?_⟩
    rw [app_lam hn, h2, ite_eq_left ⟨by rwa [h3.dom_eq], by
      rw [(mem_Rl.1 hx).app_rst (mem_omega_subset (succ_mem_omega hm)) h4]; exact h⟩]
    exact trC_cAt.2 (mem_atR.2 ⟨h1, rst_subset⟩)

theorem map_dgC {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (en m j : W) : e (dgC en m j) = dgC (e en) (e m) (e j) := by
  rw [dgC, map_cUn, dgC, ← e.map_omega]
  congr 1
  refine e.map_lam fun w _ => ?_
  rw [apply_ite e, map_cAt, falC, map_cNg, map_cAt, e.map_empty, e.map_app]
  simp only [← e.eq_iff (x := app (app en w) m), ← e.mem_iff (x := m), e.map_app, e.map_dom]
  rfl

/-! ### The product spaces -/

/-- The point of `(ω^ω)^k` with the coordinates `n ↦ x(pr i n)`, for a real `x`. -/
noncomputable def sect (k x : V) : V := lam k fun i => lam omega fun n => app x (pr i n)

/-- A code of the set `{x ∈ ω^ω | x(pr i n) = s_i(n)}` if `n` is in the domain of `s_i`, and of
`ω^ω` otherwise. -/
noncomputable def boxD (en s i n : V) : V :=
  if n ∈ dom (app s i) then dgC en (pr i n) (app (app s i) n) else cAt ∅

@[defn] protected theorem DT.boxD {f g h l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hl : DT l) : DT fun c => boxD (f c) (g c) (h c) (l c) := by
  unfold Woodin2019.boxD; prove_def

/-- A code of the set of the `x ∈ ω^ω` such that the atom `s : k → ω^{<ω}` is true at `sect k x`. -/
noncomputable def boxC (en k s : V) : V := anC k fun i => anC omega (boxD en s i)

@[defn] protected theorem DT.sect {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => sect (f c) (g c) := by unfold Woodin2019.sect; prove_def

@[defn] protected theorem DT.boxC {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => boxC (f c) (g c) (h c) := by
  unfold Woodin2019.boxC; prove_def

theorem sect_mem (hk : k ∈ (omega : V)) (hx : x ∈ Rl V) : sect k x ∈ RlPow k :=
  mem_funcs.2 ((isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]
    refine mem_Rl.2 ((isFn_lam _).isFunc fun n hn => ?_)
    rw [app_lam hn]
    exact (mem_Rl.1 hx).app_mem (pr_mem (mem_omega_subset hk _ hi) hn))

/-- Every point of `(ω^ω)^k` is `sect k x` for some real `x`. -/
theorem exists_sect (hk : k ∈ (omega : V)) {y : V} (hy : y ∈ RlPow k) :
    ∃ x, x ∈ Rl V ∧ sect k x = y := by
  have hy := mem_funcs.1 hy
  let G : V → V := fun m => if prl m ∈ k then app (app y (prl m)) (prr m) else ∅
  have hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def
  have h1 : lam omega G ∈ Rl V := mem_Rl.2 ((isFn_lam _ hG).isFunc fun m hm => by
    rw [app_lam hm hG]
    by_cases h : prl m ∈ k
    · rw [show G m = _ from ite_eq_left h]
      exact (mem_Rl.1 (hy.app_mem h)).app_mem (prr_mem m)
    · rw [show G m = _ from ite_eq_right h]; exact empty_mem_omega)
  refine ⟨lam omega G, h1, (mem_funcs.1 (sect_mem hk h1)).ext hy fun i hi => ?_⟩
  have hiω := mem_omega_subset hk _ hi
  rw [sect, app_lam hi]
  refine IsFunc.ext (y := omega) ((isFn_lam _).isFunc fun n hn => ?_) (mem_Rl.1 (hy.app_mem hi))
    fun n hn => ?_
  · rw [app_lam hn]; exact (mem_Rl.1 h1).app_mem (pr_mem hiω hn)
  · rw [app_lam hn, app_lam (pr_mem hiω hn) hG]
    change (if prl (pr i n) ∈ k then _ else _) = _
    rw [prl_pr hiω hn, prr_pr hiω hn, ite_eq_left hi]

theorem isBC_boxC (hen : IsEnum en) (hk : k ∈ (omega : V)) (h0 : k ≠ ∅) : IsBC (boxC en k s) := by
  refine isCodeOn_anC (isOrd_omega.mem hk) h0 fun i _ => ?_
  refine isCodeOn_anC isOrd_omega (nonempty_iff.2 ⟨_, empty_mem_omega⟩) fun n _ => ?_
  unfold boxD
  split_ifs
  · exact isBC_dgC hen
  · exact isBC_cAt.2 (empty_mem_FinSeq _)

/-- The meaning of the code `boxC en k s`. -/
theorem trC_boxC (hen : IsEnum en) (hk : k ∈ (omega : V)) (hs : s ∈ funcs k (FinSeq omega))
    (hx : x ∈ Rl V) : TrC (atR x) (boxC en k s) ↔ BoxAt k s (sect k x) := by
  have hs := mem_funcs.1 hs
  rw [boxC, trC_anC]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  have hiω := mem_omega_subset hk _ hi
  obtain ⟨l, hl, hsi⟩ := mem_FinSeq.1 (hs.app_mem hi)
  rw [trC_anC, sect, app_lam hi]
  unfold boxD
  rw [hsi.dom_eq]
  constructor
  · intro h p hp
    obtain ⟨n, j, hn, -, rfl⟩ := mem_prod.1 (hsi.1 p hp)
    have hnω := mem_omega_subset hl _ hn
    have h1 := h n hnω
    rw [ite_eq_left hn, trC_dgC hen hx (pr_mem hiω hnω)] at h1
    rw [(hsi.opair_mem_iff hn).1 hp, ← h1]
    exact (mem_lam).2 ⟨n, hnω, rfl⟩
  · intro h n hnω
    by_cases hn : n ∈ l
    · rw [ite_eq_left hn, trC_dgC hen hx (pr_mem hiω hnω)]
      obtain ⟨n', -, h1⟩ := (mem_lam).1 (h _ (hsi.opair_app_mem hn))
      obtain ⟨rfl, h2⟩ := opair_inj.1 h1
      exact h2.symm
    · rw [ite_eq_right hn, trC_cAt]
      exact mem_atR.2 ⟨empty_mem_FinSeq _, fun _ h => (notMem_empty _ h).elim⟩

theorem map_anC {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) {η : W} {G : W → W} {G' : U → U} (h : ∀ i, i ∈ η → e (G i) = G' (e i))
    (hG : DT fun c : Fin 1 → W => G (c 0)) (hG' : DT fun c : Fin 1 → U => G' (c 0)) :
    e (anC η G) = anC (e η) G' := by
  have h1 : ∀ {m : ℕ} {f : (Fin m → W) → W}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  have h2 : ∀ {m : ℕ} {f : (Fin m → U) → U}, DT f → DT fun c => G' (f c) := fun hf =>
    hG'.subst (t := fun _ => _) fun _ => hf
  rw [anC, map_cNg, map_cUn, e.map_lam (F' := fun i => cNg (G' i)) fun i hi => by
    rw [map_cNg, h i hi] ]
  rfl

theorem map_boxC {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (en k s : W) : e (boxC en k s) = boxC (e en) (e k) (e s) := by
  refine map_anC e (fun i _ => ?_) (by prove_def) (by prove_def)
  rw [← e.map_omega]
  refine map_anC e (fun n _ => ?_) (by prove_def) (by prove_def)
  rw [boxD, boxD, apply_ite e, map_dgC, map_cAt, e.map_empty, e.map_pr, e.map_app, e.map_app]
  simp only [← e.mem_iff (x := n), e.map_dom, e.map_app]

end Digits

/-- The finite sequences of elements of a set of `N` belong to `N`, and so does their set. -/
theorem ib_finSeq_mem (hN : IsInnerModel N) {M : V} (hM : N M) :
    N (FinSeq M) ∧ ∀ s, s ∈ FinSeq M → N s := by
  have := hN.zfc
  have h1 : hN.emb (FinSeq ⟨M, hM⟩) = FinSeq M := hN.emb.map_FinSeq _
  exact ⟨h1 ▸ Subtype.property _, fun s hs => hN.trans _ _ (h1 ▸ Subtype.property _) hs⟩

/-- The set of the functions from `k ∈ ω` to a set of `N` belongs to `N`. -/
theorem ib_funcs_mem (hN : IsInnerModel N) {k M : V} (hk : k ∈ (omega : V)) (hM : N M) :
    N (funcs k M) := by
  have := hN.zfc
  have hkN : N k := hN.trans _ _ hN.omega hk
  have h1 : funcs k M = sep (FinSeq M) fun s => IsFunc s k M := SetModel.ext fun s => by
    rw [mem_funcs, mem_sep, mem_FinSeq]
    exact ⟨fun h => ⟨⟨k, hk, h⟩, h⟩, fun h => h.2⟩
  rw [h1]
  refine hN.sep_mem (ib_finSeq_mem hN hM).1 ((by prove_def : DP fun d : Fin 1 → classSub N =>
    IsFunc (d 0) ⟨k, hkN⟩ ⟨M, hM⟩).congr fun d => ?_)
  exact hN.emb.isFunc_iff (f := d 0) (x := ⟨k, hkN⟩) (y := ⟨M, hM⟩)

/-- An enumeration of `ω^{<ω}` in the inner model `N`. -/
theorem ib_exists_enum (hN : IsInnerModel N) : ∃ en, N en ∧ IsEnum en := by
  have := hN.zfc
  obtain ⟨en, h1, h2⟩ := exists_isEnum (classSub N)
  have h3 : hN.emb (FinSeq omega) = FinSeq omega := by rw [hN.emb.map_FinSeq, hN.emb.map_omega]
  refine ⟨en, en.property, ?_, fun s hs => ?_⟩
  · have h4 := hN.emb.isFunc_iff.2 h1
    rwa [hN.emb.map_omega, h3] at h4
  · rw [← h3] at hs
    obtain ⟨s, hs, rfl⟩ := hN.emb.mem_map.1 hs
    obtain ⟨n, hn, rfl⟩ := h2 s (hN.emb.mem_iff.1 hs)
    refine ⟨hN.emb n, hN.emb.map_omega ▸ hN.emb.mem_iff.2 hn, (hN.emb.map_app en n).symm⟩

/-- **Lemma 1.54** (`lem:1.54`). An inner model `N` of ZFC is `(∼_∞)`-closed if and only if it is
`(∼_∞^(k))`-closed for all `0 < k < ω`. -/
theorem lemma1_54 (hN : IsInnerModel N) : IsSimClosed N ↔
    ∀ k, k ∈ (omega : V) → k ≠ ∅ → IsSimClosedK N k := by
  have := hN.zfc
  have hω : N (FinSeq omega) := by
    have h1 := (FinSeq (omega : classSub N)).property
    have h2 : hN.emb (FinSeq omega) = FinSeq omega := by
      rw [hN.emb.map_FinSeq, hN.emb.map_omega]
    exact h2 ▸ h1
  constructor
  · intro h k hk h0
    obtain ⟨en, henN, hen⟩ := ib_exists_enum hN
    have hT := ib_funcs_mem hN hk hω
    have hkN : N k := hN.trans _ _ hN.omega hk
    -- the function `s ↦ boxC en k s`
    have hF : N (lam (funcs k (FinSeq omega)) (boxC en k)) := by
      have h1 : hN.emb (lam (⟨_, hT⟩ : classSub N) (boxC ⟨en, henN⟩ ⟨k, hkN⟩)) =
          lam (funcs k (FinSeq omega)) (boxC en k) :=
        hN.emb.map_lam fun s _ => map_boxC hN.emb ⟨en, henN⟩ ⟨k, hkN⟩ s
      exact h1 ▸ Subtype.property _
    refine isSimClosedK_iff.2 ((isSimClosed_iff.1 h).of_red hN (π := sect k) hT hF (fun s hs => ?_)
      (by prove_def) (by prove_def) (fun x _ s hs => ((mem_sep).1 hs).1)
        (fun x hx => sect_mem hk hx)
        (fun y hy => exists_sect hk hy) fun x hx s hs => ?_)
    · rw [app_lam hs]; exact isBC_boxC hen hk h0
    · rw [app_lam hs, mem_sep, and_iff_right hs]; exact (trC_boxC hen hk hs hx).symm
  · intro h
    have h1 : (succ ∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
    have h01 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
    have hF : N (lam (FinSeq omega) fun s => cAt (upair (opair ∅ s) (opair ∅ s))) := by
      have h2 : hN.emb (lam (FinSeq omega) fun s => cAt (upair (opair ∅ s) (opair ∅ s))) =
          lam (FinSeq omega) fun s => cAt (upair (opair ∅ s) (opair ∅ s)) := by
        rw [hN.emb.map_lam (F' := fun s => cAt (upair (opair ∅ s) (opair ∅ s))) fun s _ =>
            (map_cAt hN.emb _).trans (by rw [hN.emb.map_upair, hN.emb.map_opair, hN.emb.map_empty]),
          hN.emb.map_FinSeq, hN.emb.map_omega]
      exact h2 ▸ Subtype.property _
    have hf : ∀ {s M : V}, s ∈ M → IsFunc (upair (opair ∅ s) (opair ∅ s)) (succ ∅) M ∧
        app (upair (opair ∅ s) (opair ∅ s)) ∅ = s := fun {s M} hs => by
      have h2 : IsFunc (upair (opair ∅ s) (opair ∅ s)) (succ ∅) M := by
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · obtain rfl : p = opair ∅ s := by simpa using hp
          exact opair_mem_prod.2 ⟨h01, hs⟩
        · obtain rfl : i = ∅ := by simpa [mem_succ] using hi
          exact ⟨s, by simp, fun b hb => by simpa using hb⟩
      exact ⟨h2, ((h2.opair_mem_iff h01).1 (by simp)).symm⟩
    refine isSimClosed_iff.2 ((isSimClosedK_iff.1 (h _ h1 (succ_ne_empty _))).of_red hN
      (π := fun x => app x ∅) hω hF (fun s hs => ?_) (by prove_def) (by prove_def)
        (fun x _ s hs => ((mem_sep).1 hs).1) (fun x hx => (mem_funcs.1 hx).app_mem h01)
          (fun y hy => ⟨_, mem_funcs.2 (hf hy).1, (hf hy).2⟩) fun x hx s hs => ?_)
    · rw [app_lam hs]; exact isCodeOn_cAt.2 (mem_funcs.2 (hf hs).1)
    · rw [app_lam hs, trC_cAt, mem_sep, mem_sep, and_iff_right hs,
        and_iff_right (mem_funcs.2 (hf hs).1)]
      constructor
      · intro h2 i hi
        obtain rfl : i = ∅ := by simpa [mem_succ] using hi
        rw [(hf hs).2]; exact h2
      · intro h2
        have h3 := h2 ∅ h01
        rwa [(hf hs).2] at h3

/-! ### Absoluteness of the codes for subsets of finite powers -/

@[defn] theorem DT.ib_sq₂ {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => sq ![f c, g c] := by
  change DT fun c => snoc (snoc ∅ (f c)) (g c)
  prove_def

theorem ib_map_sq₂ {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (x y : W) : e (sq ![x, y]) = sq ![e x, e y] := by
  change e (snoc (snoc ∅ x) y) = snoc (snoc ∅ (e x)) (e y)
  rw [e.map_snoc, e.map_snoc, e.map_empty]

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem mem_rlPow_emb {k x : W} : e x ∈ RlPow (e k) ↔ x ∈ RlPow k := by
  have h1 : ∀ {x : W}, e x ∈ Rl U ↔ x ∈ Rl W := fun {x} => by
    rw [mem_Rl, mem_Rl, ← e.isFunc_iff, e.map_omega]
  rw [RlPow, RlPow, mem_funcs, mem_funcs]
  constructor
  · intro h
    have h2 : IsFn x k := e.isFn_iff.1 h.isFn
    refine h2.isFunc fun i hi => ?_
    rw [← h1, e.map_app]; exact h.app_mem (e.mem_iff.2 hi)
  · intro h
    have h2 : IsFn (e x) (e k) := e.isFn_iff.2 h.isFn
    refine h2.isFunc fun i hi => ?_
    obtain ⟨i, hi, rfl⟩ := e.mem_map.1 hi
    rw [← e.map_app, h1]; exact h.app_mem (e.mem_iff.1 hi)

/-- The set of the functions from `k < ω` to a set is absolute. -/
theorem ib_map_funcs {k : W} (hk : k ∈ (omega : W)) (M : W) :
    e (funcs k M) = funcs (e k) (e M) := by
  have h1 : ∀ {A : Type u} [L.Structure A] [IsZF A] {k M : A}, k ∈ (omega : A) →
      funcs k M = sep (FinSeq M) fun s => IsFunc s k M := fun {A} _ _ {k M} hk =>
    SetModel.ext fun s => by
      rw [mem_sep, mem_funcs, mem_FinSeq]
      exact ⟨fun h => ⟨⟨k, hk, h⟩, h⟩, fun h => h.2⟩
  have hk' : e k ∈ (omega : U) := by rw [← e.map_omega]; exact e.mem_iff.2 hk
  rw [h1 hk, h1 hk', e.map_sep (P' := fun s => IsFunc s (e k) (e M)) fun s _ => e.isFunc_iff,
    e.map_FinSeq]

theorem map_boxes {k : W} (hk : k ∈ (omega : W)) (x : W) :
    e (sep (funcs k (FinSeq omega)) fun s => BoxAt k s x) =
      sep (funcs (e k) (FinSeq omega)) fun s => BoxAt (e k) s (e x) := by
  rw [e.map_sep (P' := fun s => BoxAt (e k) s (e x)) fun s _ => ?_, ib_map_funcs e hk, e.map_FinSeq,
    e.map_omega]
  unfold BoxAt
  rw [e.forall_mem]
  exact forall₂_congr fun i _ => by rw [← e.map_app, ← e.map_app, e.subset_iff]

theorem isBCk_emb {k w : W} (hk : k ∈ (omega : W)) : IsBCk (e k) (e w) ↔ IsBCk k w := by
  rw [IsBCk, IsBCk, ← isCodeOn_emb e, ib_map_funcs e hk, e.map_FinSeq, e.map_omega]

theorem mem_bSetk_emb {k x w : W} (hk : k ∈ (omega : W)) :
    e x ∈ bSetk (e k) (e w) ↔ x ∈ bSetk k w := by
  rw [mem_bSetk, mem_bSetk, mem_rlPow_emb e, ← map_boxes e hk, trC_emb e]

end Absolute

/-! ### Inner models that contain all reals -/

section RealsIn

variable {N : V → Prop} (hN : IsInnerModel N) (hR : ∀ x, x ∈ Rl V → N x)

include hN hR

theorem ib_map_Rl : haveI := hN.zfc; hN.emb (Rl (classSub N)) = Rl V := by
  have := hN.zfc
  refine hN.emb.eq_of fun x => ⟨fun h => ?_, ?_⟩
  · refine ⟨⟨x, hR x h⟩, ?_, rfl⟩
    rw [mem_Rl, ← hN.emb.isFunc_iff, hN.emb.map_omega]; exact mem_Rl.1 h
  · rintro ⟨x, hx, rfl⟩
    rw [mem_Rl, ← hN.emb.map_omega, hN.emb.isFunc_iff]; exact mem_Rl.1 hx

/-- If `N` contains all reals, then the interpretation of codes is absolute for `N`. -/
theorem ib_map_bSet : haveI := hN.zfc; ∀ w : classSub N, hN.emb (bSet w) = bSet (w : V) := by
  have := hN.zfc
  intro w
  refine hN.emb.eq_of fun x => ⟨fun h => ?_, ?_⟩
  · exact ⟨⟨x, hR x (bSet_subset _ h)⟩, (mem_bSet_emb hN.emb).1 h, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (mem_bSet_emb hN.emb).2 hx

/-- If `N` contains all reals, then every set of reals in `N` has a code in `N`. -/
theorem ib_exists_code_of_reals {A : V} (hA : A ⊆ Rl V) (hAN : N A) :
    ∃ w, N w ∧ IsBC w ∧ A = bSet w := by
  have := hN.zfc
  obtain ⟨A, rfl⟩ : ∃ A' : classSub N, (A' : V) = A := ⟨⟨A, hAN⟩, rfl⟩
  obtain ⟨w, h1, h2⟩ := isInftyBorel_of_choice (A := A) (hN.emb.subset_iff.1 (by
    rw [ib_map_Rl hN hR]; exact hA))
  exact ⟨w, w.property, (isBC_emb hN.emb).2 h1, by rw [← ib_map_bSet hN hR, ← h2]; rfl⟩

end RealsIn

/-- **Remark 1.56** (`rem:1.56`). An inner model `N` of ZFC with `ω^ω ⊆ N` is strongly
`(∼_∞)`-closed. -/
theorem remark1_56 (hN : IsInnerModel N) (hR : ∀ x, x ∈ Rl V → N x) : IsStrongSimClosed N := by
  have := hN.zfc
  refine ⟨fun α hα => ?_, fun w hw hB => ?_⟩
  · have h1 : N (sep (sep (Vs α) N) fun p => ∃ w v, p = opair w v ∧ SimB w v) := by
      refine hN.sep_mem (hN.Vs_mem hα) ((by prove_def : DP fun d : Fin 1 → classSub N =>
        ∃ w v, d 0 = opair w v ∧ SimB w v).congr fun d => ?_)
      have h2 : ∀ w v : classSub N, SimB (w : V) v ↔ SimB w v := fun w v => by
        unfold SimB
        rw [← ib_map_bSet hN hR, ← ib_map_bSet hN hR, hN.emb.eq_iff]
        exact and_congr (isBC_emb hN.emb) (and_congr (isBC_emb hN.emb) Iff.rfl)
      constructor
      · rintro ⟨w, v, h3, h4⟩
        obtain ⟨hw, hv⟩ := hN.of_opair (h3 ▸ (d 0).property)
        exact ⟨⟨w, hw⟩, ⟨v, hv⟩, hN.emb.eq_iff.1 (h3.trans (hN.emb.map_opair ⟨w, hw⟩ ⟨v, hv⟩).symm),
          (h2 _ _).1 h4⟩
      · rintro ⟨w, v, h3, h4⟩
        exact ⟨w, v, by rw [h3]; exact hN.emb.map_opair w v, (h2 _ _).2 h4⟩
    have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
    rwa [show sep (sep (Vs α) N) (fun p => ∃ w v, p = opair w v ∧ SimB w v) =
      sep (Vs α) fun p => N p ∧ ∃ w v, p = opair w v ∧ SimB w v from SetModel.ext fun p => by
        rw [mem_sep, mem_sep, mem_sep]; tauto] at h1
  · have h1 := ib_exists_code_of_reals hN hR
      (A := sep (Rl V) fun x : V => ∃ y : V, y ∈ Rl V ∧ sq ![x, y] ∈ bSetk (num 2) w)
      (fun _ h => ((mem_sep).1 h).1) ?_
    · obtain ⟨u, h1, h2, h3⟩ := h1
      exact ⟨u, h1, h2, h3.symm⟩
    · have h2 := ib_map_Rl hN hR
      have h3 : hN.emb (sep (Rl (classSub N)) fun x => ∃ y, y ∈ Rl (classSub N) ∧
          sq ![x, y] ∈ bSetk (num 2) (⟨w, hw⟩ : classSub N)) =
          sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ sq ![x, y] ∈ bSetk (num 2) w := by
        rw [hN.emb.map_sep (P' := fun x : V => ∃ y : V, y ∈ Rl V ∧ sq ![x, y] ∈ bSetk (num 2) w)
          fun x _ => ?_, h2]
        rw [← h2, hN.emb.exists_mem]
        refine exists_congr fun y => and_congr_right fun _ => ?_
        rw [← mem_bSetk_emb hN.emb (num_mem_omega 2), ib_map_sq₂, hN.emb.map_num]; rfl
      exact h3 ▸ Subtype.property _

end Woodin2019
