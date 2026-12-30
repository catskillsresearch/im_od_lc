module

public import Woodin2019.Section1.InftyBorelClasses

/-!
# Names for codes and the forcing notion of pairs (Section 1.6)

Let `N` be a strongly `(∼_∞)`-closed inner model, and let `τ ∈ N` be a name for the algebra
`B_∞^N`. The pairs of reals are coded by reals, so that the forcing notion of the pairs, which is
`B_∞^(2) ∩ N` in the notes, is `B_∞^N` as well.

* `gnOf B x`: the filter `G_x`, as an absolute term.
* `ExP`, `ExQ`: the properties of pairs and triples for the proof of Theorem 1.57.
* `QtC`: a condition of the forcing notion of the pairs is compatible with a filter `G₀` for the
  first coordinate. `qtC_iff`: for `G₀ = G_x` such a condition contains a pair `(x, y)`.
* `forces_mem_iff`: the equivalence of (2.1) and (2.2) in the proof of Theorem 1.57.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {N : V → Prop}

/-! ### The filter of a real in the extensions -/

open Classical in
@[defnu] protected theorem UT.ib_evStep {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) : UT fun A c => evStep (f A c) (g A c) (h A c) := by
  unfold SetModel.evStep
  exact UT.ite (by prove_up) (by prove_up) (UT.ite (by prove_up) (by prove_up) (by prove_up))

@[defnu] protected theorem UT.ib_ev {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => ev (f A c) (g A c) := by unfold SetModel.ev; prove_up

@[defnu] theorem UT.ib_sq₂ {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => sq ![f A c, g A c] := by
  change UT fun A c => snoc (snoc ∅ (f A c)) (g A c)
  prove_up

/-- The set of the `b ∈ B` with an element `w` such that `x ∈ A_w`. For `B = B_∞^N` this is the
filter `G_x`. -/
noncomputable def gnOf (B x : V) : V := sep B fun b => ∃ w, w ∈ b ∧ x ∈ bSet w

@[defn] protected theorem DT.gnOf {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => gnOf (f c) (g c) := by unfold Woodin2019.gnOf; prove_def

@[defnu] protected theorem UT.gnOf {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => gnOf (f A c) (g A c) := by unfold Woodin2019.gnOf; prove_up

theorem map_gnOf {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (B x : W) : e (gnOf B x) = gnOf (e B) (e x) :=
  e.map_sep (P' := fun b => ∃ w, w ∈ b ∧ e x ∈ bSet w) fun b _ => by
    rw [e.exists_mem]
    exact exists_congr fun w => and_congr_right fun _ => mem_bSet_emb e

/-- The first property for Theorem 1.57, of the real `z` that codes the pair `(x, y)`: the value of
the name `τ` at the filter `G_x` is an `∞`-Borel code `w` with `y ∈ A_w`. -/
def ExP (z τ B : V) : Prop :=
  IsBC (ev (gnOf B (vj0 z)) τ) ∧ vj1 z ∈ bSet (ev (gnOf B (vj0 z)) τ)

/-- The second property for Theorem 1.57, of the real `z` that codes the triple `((x, y), t)`: the
value of the name `τ` at the filter `G_x` is a code `w ∈ B_∞^(2)` with `(y, t) ∈ A_w`. -/
def ExQ (z τ B : V) : Prop :=
  IsBCk (num 2) (ev (gnOf B (vj0 (vj0 z))) τ) ∧
    sq ![vj1 (vj0 z), vj1 z] ∈ bSetk (num 2) (ev (gnOf B (vj0 (vj0 z))) τ)

theorem UP.exP : UP.{u} fun A (c : Fin 3 → A) => ExP (c 0) (c 1) (c 2) := by
  unfold ExP; prove_up

theorem UP.exQ : UP.{u} fun A (c : Fin 3 → A) => ExQ (c 0) (c 1) (c 2) := by
  unfold ExQ; prove_up

theorem exP_emb {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (z τ B : W) : ExP (e z) (e τ) (e B) ↔ ExP z τ B := by
  unfold ExP
  rw [← map_vj0, ← map_vj1, ← map_gnOf, ← e.map_ev, isBC_emb e, mem_bSet_emb e]

theorem exQ_emb {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (z τ B : W) : ExQ (e z) (e τ) (e B) ↔ ExQ z τ B := by
  unfold ExQ
  rw [← map_vj0, ← map_vj1, ← map_vj1, ← map_vj0, ← map_gnOf, ← e.map_ev, ← ib_map_sq₂,
    ← e.map_num, isBCk_emb e (num_mem_omega 2), mem_bSetk_emb e (num_mem_omega 2)]

/-! ### The conditions that are compatible with a filter for the first coordinate -/

/-- The condition `d` of the forcing notion `(P, R)` of the pairs is compatible with the filter `g`
for the first coordinate: for every `b ∈ g`, some condition lies below `d` and below the condition
`C(b)` of the pairs with a first coordinate in the set of `b`. -/
def QtC (g P R C d : V) : Prop :=
  ∀ b, b ∈ g → ∃ c, c ∈ P ∧ opair c d ∈ R ∧ opair c (app C b) ∈ R

@[defn] protected theorem DP.qtC {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => QtC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold Woodin2019.QtC; prove_def

@[defnu] protected theorem UP.qtC {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => QtC (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold Woodin2019.QtC; prove_up

theorem qtC_emb {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (g P R C d : W) : QtC (e g) (e P) (e R) (e C) (e d) ↔ QtC g P R C d := by
  unfold QtC
  rw [e.forall_mem]
  refine forall₂_congr fun b _ => ?_
  rw [e.exists_mem]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [← e.map_app, ← e.map_opair, ← e.map_opair, e.mem_iff, e.mem_iff]

section Algebra

variable {b d p x y z C S : V} (hN : IsInnerModel N) (hs : IsStrongSimClosed N)

include hN

omit hN in
theorem mem_bGen' (hb : b ∈ bAlg N) : b ∈ bGen N x ↔ x ∈ aS b := by
  rw [bGen, mem_sep, and_iff_right hb, mem_aS']

/-- `N` contains the function that sends `b ∈ B_∞^N` to the condition of the pairs with a first
coordinate in the set of `b`. -/
theorem exists_cyl (hc : IsSimClosed N) : ∃ C, N C ∧ IsFunc C (bAlg N) (bAlg N) ∧
    ∀ b, b ∈ bAlg N → ∀ z, z ∈ aS (app C b) ↔ z ∈ Rl V ∧ vj0 z ∈ aS b := by
  obtain ⟨C, h1, h2, h3⟩ := exists_clsFun hN hc (bAlg_mem hN hc)
    (isRep_of_abs (Φ := fun A x b _ => ∃ u, u ∈ b ∧ TrC (atR (vj0 x)) u)
      (by have h : ∀ {m : ℕ} {f : ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f →
            UT fun A c => atR (f A c) := fun hf => by unfold atR; prove_up
          prove_up) hN hc (bAlg_mem hN hc) hN.empty
        fun A B e x b _ => by
          rw [e.exists_mem]
          exact exists_congr fun u => and_congr_right fun _ => by
            rw [← map_vj0, show atR (e (vj0 x)) = e (atR (vj0 x)) from ?_, trC_emb]
            rw [atR, atR, e.map_sep (P' := fun s => s ⊆ e (vj0 x)) fun s _ => e.subset_iff,
              e.map_FinSeq, e.map_omega])
  refine ⟨C, h1, h2, fun b hb z => ?_⟩
  rw [h3 b hb, mem_aS]
  exact and_congr_right fun hz => (and_iff_right (vj0_mem hz)).symm

include hs in
/-- **The conditions that are compatible with `G_x`.** Let `d` be a condition of the pairs: the
elements of the set of `d` are codes `vjn x y` of pairs. Then `d` is compatible with the filter
`G_x` for the first coordinate exactly if it contains a pair `(x, y)`. If it contains no such pair,
then `x` belongs to the complement of the projection of `d`. By the strong closure of `N` this
complement is given by an element of `B_∞^N`, which belongs to `G_x` and is not compatible
with `d`. -/
theorem qtC_iff (hC : ∀ b, b ∈ bAlg N → ∀ z, z ∈ aS (app C b) ↔ z ∈ Rl V ∧ vj0 z ∈ aS b)
    (hCB : IsFunc C (bAlg N) (bAlg N)) (hx : x ∈ Rl V) (hd : d ∈ bPos N)
    (hdV : ∀ z, z ∈ aS d → vjn (vj0 z) (vj1 z) = z) :
    QtC (bGen N x) (bPos N) (bLe N) C d ↔ ∃ y, y ∈ Rl V ∧ vjn x y ∈ aS d := by
  have hdB := ((mem_bPos' hN).1 hd).1
  constructor
  · intro h
    by_contra hno
    have h1 : HasC N (sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ vjn x y ∈ aS d) := by
      obtain ⟨w, hw, hwB, h2⟩ := hasC_aS hN hdB
      refine HasC.proj hN hs (Φ := fun A z w => z ∈ bSet w) (by prove_up) hw
        (fun A B e z w => mem_bSet_emb e) fun x => ?_
      rw [mem_sep, ← h2]
    have h3 := (h1.compl hN)
    have h4 : bCls N (Rl V \ sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ vjn x y ∈ aS d) ∈ bAlg N :=
      (mem_bAlg' hN).2 ⟨_, h3, rfl⟩
    obtain ⟨c, hc, hcd, hcC⟩ := h _ ((mem_bGen' h4).2 (by
      rw [aS_bCls hN h3]; exact mem_sdiff.2 ⟨hx, fun h5 => hno ((mem_sep).1 h5).2⟩))
    obtain ⟨hcB, z, hz⟩ := (mem_bPos' hN).1 hc
    have h5 := (mem_bLe' hN hcB hdB).1 hcd z hz
    have h6 := (mem_bLe' hN hcB (hCB.app_mem h4)).1 hcC z hz
    rw [hC _ h4, aS_bCls hN h3, mem_sdiff] at h6
    refine h6.2.2 ((mem_sep).2 ⟨h6.2.1, vj1 z, vj1_mem h6.1, ?_⟩)
    rwa [hdV z h5]
  · rintro ⟨y, hy, h1⟩ b hb
    have hbB := ((mem_sep).1 hb).1
    have h2 := hasC_aS hN hdB
    have h3 := hasC_aS hN (hCB.app_mem hbB)
    have h4 := h2.inter hN h3
    have h5 : bCls N (aS d ∩ aS (app C b)) ∈ bAlg N := (mem_bAlg' hN).2 ⟨_, h4, rfl⟩
    refine ⟨_, (mem_bPos' hN).2 ⟨h5, vjn x y, ?_⟩, (mem_bLe' hN h5 hdB).2 ?_,
      (mem_bLe' hN h5 (hCB.app_mem hbB)).2 ?_⟩
    · rw [aS_bCls hN h4, mem_inter, hC b hbB, vj0_vjn hx hy]
      exact ⟨h1, vjn_mem hx hy, (mem_bGen' hbB).1 hb⟩
    · rw [aS_bCls hN h4]; exact fun z hz => (mem_inter.1 hz).1
    · rw [aS_bCls hN h4]; exact fun z hz => (mem_inter.1 hz).2

end Algebra

/-! ### Forcing with `B_∞^N` -/

/-- A formula is forced by the condition `p` of `B_∞^N` if it is true in the extensions of `N` by
the filters `G_x` of the reals `x` in the set of `p`. -/
theorem forces_of_real (hN : IsInnerModel N) (hc : IsSimClosed N) [IsZFC (classSub N)]
    {φ : L.BoundedFormula Empty n} {p : classSub N} {v : Fin n → classSub N}
    (hp : (p : V) ∈ bPos N)
    (h1 : ∀ x (hx : x ∈ Rl V), x ∈ aS (p : V) →
      φ.Realize Empty.elim fun i => (genData_bGen hN hc hx).filter.val (v i)) :
    Forces ⟨bPos N, bPos_mem hN hc⟩ ⟨bLe N, bLe_mem hN hc⟩ φ p v := by
  let P : classSub N := ⟨bPos N, bPos_mem hN hc⟩
  let R : classSub N := ⟨bLe N, bLe_mem hN hc⟩
  have hpos : IsPoset P R := (hN.emb.isPoset_iff (P := P) (R := R)).1 (isPoset_bPos hN)
  refine Forces.of_dense hpos (coe_mem_coe.1 hp) fun q hq => ?_
  obtain ⟨r, hr, h2 | h2⟩ := exists_decides hpos φ v hq.1
  · exact ⟨r, hr, h2⟩
  · have hrP : (r : V) ∈ bPos N := coe_mem_coe.2 hr.1
    obtain ⟨hrB, x, hx⟩ := (mem_bPos' hN).1 hrP
    have hxR := (mem_aS.1 hx).1
    have h3 : Le (bPos N) (bLe N) (r : V) (p : V) := hN.emb.le_iff.2 (hpos.trans hr hq)
    have h4 := (mem_bLe' hN hrB ((mem_bPos' hN).1 hp).1).1 h3.2.2 x hx
    exact ((((genData_bGen hN hc hxR).filter.realize_iff ∼φ v).2 ⟨r, (mem_bGen' hrB).2 hx, h2⟩)
      (h1 x hxR h4)).elim

/-! ### The equivalence of (2.1) and (2.2) -/

/-- The statement on the filter `g` of a pair that is forced by the conditions in (2.2): the real
`z` of `g` codes a pair `(x, y)`, and the value of the name `τ` at `G_x` is an `∞`-Borel code `w`
with `y ∈ A_w`. The parameter `a` is the pair of a set `S`, from which the real of a filter is
computed, and the algebra `B`. -/
def PsP (g τ a : V) : Prop :=
  vjn (vj0 (rlOf g (pfst a))) (vj1 (rlOf g (pfst a))) = rlOf g (pfst a) ∧
    ExP (rlOf g (pfst a)) τ (psnd a)

theorem UP.psP : UP.{u} fun A (c : Fin 3 → A) => PsP (c 0) (c 1) (c 2) := by
  have h : UP.{u} fun A (c : Fin 3 → A) => ExP (rlOf (c 0) (pfst (c 2))) (c 1) (psnd (c 2)) :=
    UP.exP.subst (t := ![fun A c => rlOf (c 0) (pfst (c 2)), fun A c => c 1, fun A c => psnd (c 2)])
      fun i => by
        fin_cases i
        · exact (by prove_up : UT fun A (c : Fin 3 → A) => rlOf (c 0) (pfst (c 2)))
        · exact .var 1
        · exact .psnd (.var 2)
  unfold PsP
  exact .and (by prove_up) h

theorem map_vjn {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (x y : W) : e (vjn x y) = vjn (e x) (e y) := by
  rw [vjn, e.map_lam (F' := fun n => pr (app (e x) n) (app (e y) n)) fun n _ => by
    rw [e.map_pr, e.map_app, e.map_app], e.map_omega]; rfl

theorem psP_emb {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (g τ a : W) : PsP (e g) (e τ) (e a) ↔ PsP g τ a := by
  unfold PsP
  rw [← e.map_pfst, ← e.map_psnd, ← map_rlOf, exP_emb, ← map_vj0, ← map_vj1, ← map_vjn, e.eq_iff]

/-- The statement (2.2) on the filter `g`: some condition `d ∈ D` of the pairs is compatible with
`g`. Here `D` is the set of the conditions that force `PsP`, and `q` is the triple of the forcing
notion `(P, R)` and the function `C`. -/
def PrP (g D q : V) : Prop := ∃ d, d ∈ D ∧ QtC g (pfst q) (pfst (psnd q)) (psnd (psnd q)) d

theorem UP.prP : UP.{u} fun A (c : Fin 3 → A) => PrP (c 0) (c 1) (c 2) := by
  unfold PrP; prove_up

theorem prP_emb {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (g D q : W) : PrP (e g) (e D) (e q) ↔ PrP g D q := by
  unfold PrP
  rw [e.exists_mem]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  rw [← e.map_pfst, ← e.map_psnd, ← e.map_pfst, ← e.map_psnd, qtC_emb]

/-! ### The equivalence for the generic filters of reals -/

section Equivalence

variable (hN : IsInnerModel N) (hs : IsStrongSimClosed N) [IsZFC (classSub N)]

/-- The forcing notion `B_∞^N` of `N`: its conditions and its order. -/
noncomputable def pbP : classSub N := ⟨bPos N, bPos_mem hN hs.1⟩

noncomputable def pbR : classSub N := ⟨bLe N, bLe_mem hN hs.1⟩

/-- **Generic filters of pairs.** Let `S` be a set in `N` from which the reals can be computed, let
`C` be the function that sends `b` to the condition of the pairs with a first coordinate in the set
of `b`, and let `D ∈ N` be the set of the conditions that force `PsP`. For every real `x`, the
statement (2.2) holds for the filter `G_x` exactly if `A_w ≠ ∅` for the value `w` of `τ` at `G_x`.

If `y ∈ A_w`, then the filter of the pair `(x, y)` is `N`-generic by Lemma 1.52(2), so that it
contains a condition that forces `PsP`, and this condition is compatible with `G_x`. Conversely, a
condition that is compatible with `G_x` contains a pair `(x, y)`, and it belongs to the `N`-generic
filter of this pair. -/
theorem prP_iff {ψ : L.BoundedFormula Empty 3} (hψ : ∀ (A : ZModel.{u}) (c : Fin 3 → A),
    PsP (c 0) (c 1) (c 2) ↔ ψ.Realize Empty.elim c) {S C τ D : classSub N}
    (hS : ∀ z, z ∈ Rl V → rlOf (bGen N z) (S : V) = z)
    (hC : ∀ b, b ∈ bAlg N → ∀ z, z ∈ aS (app (C : V) b) ↔ z ∈ Rl V ∧ vj0 z ∈ aS b)
    (hCB : IsFunc (C : V) (bAlg N) (bAlg N))
    (hD : ∀ d, d ∈ D ↔ d ∈ pbP hN hs ∧ Forces (pbP hN hs) (pbR hN hs) ψ d
      ![genN (pbP hN hs), chk τ, chk (opair S ⟨bAlg N, bAlg_mem hN hs.1⟩)]) {x : V}
    (hx : x ∈ Rl V) :
    PrP (bGen N x) (D : V) (opair (bPos N) (opair (bLe N) (C : V))) ↔
      ∃ y, y ∈ Rl V ∧ ExP (vjn x y) (τ : V) (bAlg N) := by
  -- the truth of `PsP` for the filter of a real
  have key : ∀ z (hz : z ∈ Rl V), (ψ.Realize Empty.elim fun i =>
      (genData_bGen hN hs.1 hz).filter.val ((![genN (pbP hN hs), chk τ,
        chk (opair S ⟨bAlg N, bAlg_mem hN hs.1⟩)] : Fin 3 → classSub N) i)) ↔
          vjn (vj0 z) (vj1 z) = z ∧ ExP z (τ : V) (bAlg N) := fun z hz => by
    let h := genData_bGen hN hs.1 hz
    refine (hψ ⟨h.filter.Ext⟩ _).symm.trans ?_
    change PsP h.filter.gen (h.filter.chkEmb τ)
      (h.filter.chkEmb (opair S ⟨bAlg N, bAlg_mem hN hs.1⟩)) ↔ _
    rw [← psP_emb h.emb, h.emb_gen, h.emb_chk, h.emb_chk,
      show ((opair S ⟨bAlg N, bAlg_mem hN hs.1⟩ : classSub N) : V) = opair (S : V) (bAlg N) from
        hN.emb.map_opair _ _, PsP, pfst_opair, psnd_opair, hS z hz]
  have hDs : ∀ d, d ∈ (D : V) → d ∈ bPos N ∧ ∀ z (_ : z ∈ aS d),
      vjn (vj0 z) (vj1 z) = z ∧ ExP z (τ : V) (bAlg N) := fun d hd => by
    let d' : classSub N := ⟨d, hN.trans _ _ D.property hd⟩
    obtain ⟨h1, h2⟩ := (hD d').1 (coe_mem_coe.1 hd)
    have h3 : d ∈ bPos N := coe_mem_coe.2 h1
    refine ⟨h3, fun z hz => ?_⟩
    have hzR := (mem_aS.1 hz).1
    exact (key z hzR).1 (((genData_bGen hN hs.1 hzR).filter.realize_iff ψ _).2
      ⟨d', (mem_bGen' ((mem_bPos' hN).1 h3).1).2 hz, h2⟩)
  unfold PrP
  simp only [pfst_opair, psnd_opair]
  constructor
  · rintro ⟨d, hd, h1⟩
    obtain ⟨h2, h3⟩ := hDs d hd
    obtain ⟨y, hy, h4⟩ := (qtC_iff hN hs hC hCB hx h2 fun z hz => (h3 z hz).1).1 h1
    exact ⟨y, hy, (h3 _ h4).2⟩
  · rintro ⟨y, hy, h1⟩
    have hz := vjn_mem hx hy
    obtain ⟨d, hd, h2⟩ := ((genData_bGen hN hs.1 hz).filter.realize_iff ψ _).1
      ((key _ hz).2 ⟨by rw [vj0_vjn hx hy, vj1_vjn hx hy], h1⟩)
    have hdD : d ∈ D := (hD d).2 ⟨h2.mem, h2⟩
    obtain ⟨h3, h4⟩ := hDs d (coe_mem_coe.2 hdD)
    exact ⟨d, coe_mem_coe.2 hdD, (qtC_iff hN hs hC hCB hx h3 fun z hz => (h4 z hz).1).2
      ⟨y, hy, (mem_bGen' ((mem_bPos' hN).1 h3).1).1 hd⟩⟩

/-- The truth of the equivalence of (2.1) and (2.2) in the extension by the filter `G_x`. -/
theorem realize_prP_iff {χ : L.BoundedFormula Empty 3} (hχ : ∀ (A : ZModel.{u}) (c : Fin 3 → A),
    (c 1 ∈ c 0 ↔ PrP (c 0) (pfst (c 2)) (psnd (c 2))) ↔ χ.Realize Empty.elim c)
    {b D C : classSub N} {x : V} (hx : x ∈ Rl V) :
    (χ.Realize Empty.elim fun i => (genData_bGen hN hs.1 hx).filter.val
      ((![genN (pbP hN hs), chk b, chk (opair D (opair (pbP hN hs) (opair (pbR hN hs) C)))] :
        Fin 3 → classSub N) i)) ↔
      ((b : V) ∈ bGen N x ↔
        PrP (bGen N x) (D : V) (opair (bPos N) (opair (bLe N) (C : V)))) := by
  let h := genData_bGen hN hs.1 hx
  refine (hχ ⟨h.filter.Ext⟩ _).symm.trans ?_
  change (h.filter.chkEmb _ ∈ h.filter.gen ↔ PrP h.filter.gen (pfst (h.filter.chkEmb _))
    (psnd (h.filter.chkEmb _))) ↔ _
  rw [← h.emb.mem_iff, ← prP_emb h.emb, h.emb.map_pfst, h.emb.map_psnd, h.emb_gen, h.emb_chk,
    h.emb_chk]
  have h4 : ((opair D (opair (pbP hN hs) (opair (pbR hN hs) C)) : classSub N) : V) =
      opair (D : V) (opair (bPos N) (opair (bLe N) (C : V))) :=
    (hN.emb.map_opair _ _).trans (congrArg _ ((hN.emb.map_opair _ _).trans
      (congrArg _ (hN.emb.map_opair _ _))))
  rw [h4, pfst_opair, psnd_opair]

/-- **The equivalences (1.1) ⟺ (1.2) and (2.1) ⟺ (2.2) in the proof of Theorem 1.57.** Let `τ ∈ N`
be a name. By strong closure some code `u₁ ∈ N` has the value `{x | A_w ≠ ∅}`, where `w` is the
value of `τ` at `G_x`; let `b = [u₁]`. For all reals `x` it follows that `b ∈ G_x` exactly if
`A_w ≠ ∅`.

The second claim is a first-order statement in `N`: every condition of `B_∞^N` forces for the
generic filter `G₀` that `b ∈ G₀` exactly if some condition that forces `PsP` for the generic filter
`G` of a pair is compatible with `G₀`, that is, exactly if `G₀` is the filter of the first
coordinate of some generic filter `G` of a pair `(x, y)` with `y ∈ A_w`. If this fails, then some
condition `p` forces its failure. The set of `p` contains a real `x`, and the statement holds for
the `N`-generic filter `G_x` by the choice of `u₁` (`prP_iff`). -/
theorem forces_mem_iff {ψ χ : L.BoundedFormula Empty 3} (hψ : ∀ (A : ZModel.{u}) (c : Fin 3 → A),
    PsP (c 0) (c 1) (c 2) ↔ ψ.Realize Empty.elim c)
    (hχ : ∀ (A : ZModel.{u}) (c : Fin 3 → A),
      (c 1 ∈ c 0 ↔ PrP (c 0) (pfst (c 2)) (psnd (c 2))) ↔ χ.Realize Empty.elim c)
    {S C τ D : classSub N} (hS : ∀ z, z ∈ Rl V → rlOf (bGen N z) (S : V) = z)
    (hC : ∀ b, b ∈ bAlg N → ∀ z, z ∈ aS (app (C : V) b) ↔ z ∈ Rl V ∧ vj0 z ∈ aS b)
    (hCB : IsFunc (C : V) (bAlg N) (bAlg N))
    (hD : ∀ d, d ∈ D ↔ d ∈ pbP hN hs ∧ Forces (pbP hN hs) (pbR hN hs) ψ d
      ![genN (pbP hN hs), chk τ, chk (opair S ⟨bAlg N, bAlg_mem hN hs.1⟩)]) :
    ∃ b : classSub N, (b : V) ∈ bAlg N ∧
      (∀ x, x ∈ Rl V → ((b : V) ∈ bGen N x ↔ ∃ y, y ∈ Rl V ∧ ExP (vjn x y) (τ : V) (bAlg N))) ∧
      ∀ p, p ∈ pbP hN hs → Forces (pbP hN hs) (pbR hN hs) χ p ![genN (pbP hN hs), chk b,
        chk (opair D (opair (pbP hN hs) (opair (pbR hN hs) C)))] := by
  -- the code `u₁`
  have h1 : HasC N (sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ ExP (vjn x y) (τ : V) (bAlg N)) := by
    refine HasC.proj hN hs (Φ := fun A z a => ExP z (pfst a) (psnd a)) ?_
      (a := opair (τ : V) (bAlg N)) (hN.opair τ.property (bAlg_mem hN hs.1)) (fun A B e z a => by
        rw [← e.map_pfst, ← e.map_psnd, exP_emb]) fun x => ?_
    · exact UP.exP.subst (t := ![fun A c => c 0, fun A c => pfst (c 1), fun A c => psnd (c 1)])
        fun i => by fin_cases i <;> [exact .var 0; exact .pfst (.var 1); exact .psnd (.var 1)]
    · rw [mem_sep (by unfold ExP; prove_def), pfst_opair, psnd_opair]
  have h2 := (mem_bAlg' hN).2 ⟨_, h1, rfl⟩
  have h3 : ∀ x, x ∈ Rl V → (bCls N (sep (Rl V) fun x =>
      ∃ y, y ∈ Rl V ∧ ExP (vjn x y) (τ : V) (bAlg N)) ∈ bGen N x ↔
        ∃ y, y ∈ Rl V ∧ ExP (vjn x y) (τ : V) (bAlg N)) := fun x hx => by
    rw [mem_bGen' h2, aS_bCls hN h1, mem_sep (by unfold ExP; prove_def), and_iff_right hx]
  refine ⟨⟨_, hN.trans _ _ (bAlg_mem hN hs.1) h2⟩, h2, h3, fun p hp => ?_⟩
  exact forces_of_real hN hs.1 (coe_mem_coe.2 hp) fun x hx _ =>
    (realize_prP_iff hN hs hχ hx).2 ((h3 x hx).trans (prP_iff hN hs hψ hS hC hCB hD hx).symm)

/-- The equivalence of (2.1) and (2.2) for the filter `G_x` of a real, from the forced statement. -/
theorem mem_iff_of_forces {χ : L.BoundedFormula Empty 3} (hχ : ∀ (A : ZModel.{u}) (c : Fin 3 → A),
    (c 1 ∈ c 0 ↔ PrP (c 0) (pfst (c 2)) (psnd (c 2))) ↔ χ.Realize Empty.elim c)
    {b D C : classSub N} (h : ∀ p, p ∈ pbP hN hs → Forces (pbP hN hs) (pbR hN hs) χ p
      ![genN (pbP hN hs), chk b, chk (opair D (opair (pbP hN hs) (opair (pbR hN hs) C)))])
    {x : V} (hx : x ∈ Rl V) : (b : V) ∈ bGen N x ↔
      PrP (bGen N x) (D : V) (opair (bPos N) (opair (bLe N) (C : V))) := by
  let H := (genData_bGen hN hs.1 hx).filter
  obtain ⟨p, hp⟩ := H.exists_mem
  exact (realize_prP_iff hN hs hχ hx).1 ((H.realize_iff χ _).2 ⟨p, hp, h p (H.mem_P hp)⟩)

end Equivalence

end Woodin2019
