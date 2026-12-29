module
public import ImOdLc.Berkeley.Statements
public import ImOdLc.AbsoluteConstructibility

/-!
# Constructions inside models of ZF
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

section
variable {W : ZFClass.{u}} (hW : ModelsZFClass W)
include hW

theorem zf_inter {x y : ZFSet.{u}} (hx : x ∈ W) (hy : y ∈ W) : x ∩ y ∈ W :=
  have := hW.transitiveCollection
  hW.sepEq _ (par1 hy) hx (fun v => v none ∈ v (some 0)) (by definability)
    (fun _ h => ⟨fun k => ZFSet.mem_inter.2 ⟨h, k⟩, fun k => (ZFSet.mem_inter.1 k).2⟩)
    fun _ k => (ZFSet.mem_inter.1 k).1

theorem zf_diff {x y : ZFSet.{u}} (hx : x ∈ W) (hy : y ∈ W) : x \ y ∈ W :=
  have := hW.transitiveCollection
  hW.sepEq _ (par1 hy) hx (fun v => v none ∉ v (some 0)) (by definability)
    (fun _ h => ⟨fun k => ZFSet.mem_sdiff.2 ⟨h, k⟩, fun k => (ZFSet.mem_sdiff.1 k).2⟩)
    fun _ k => (ZFSet.mem_sdiff.1 k).1

theorem zf_single {x : ZFSet.{u}} (hx : x ∈ W) : ({x} : ZFSet.{u}) ∈ W := by
  simpa using hW.pairing _ hx _ hx

theorem zf_pow {x : ZFSet.{u}} (hx : x ∈ W) : powerIn W x ∈ W := by
  obtain ⟨p, hp, m⟩ := hW.powerset x hx
  convert hp using 1
  ext z; rw [m, powerIn, ZFSet.mem_sep, ZFSet.mem_powerset, and_comm]

end

theorem rel_graph {x : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}} {a b : ZFSet.{u}} :
    Rel (funcGraph x f) a b ↔ a ∈ x ∧ f a = b := graphMem_funcGraph

theorem UltraOn.nonempty {W : ZFClass.{u}} {κ : Ordinal.{u}} {U A : ZFSet.{u}}
    (h : UltraOn W κ U) (hA : A ∈ U) : ∃ x, x ∈ A := by
  by_contra n
  have e : κ.toZFSet \ A = κ.toZFSet := ZFSet.ext fun x =>
    ⟨fun m => (ZFSet.mem_sdiff.1 m).1, fun m => ZFSet.mem_sdiff.2 ⟨m, fun k => n ⟨x, k⟩⟩⟩
  have := (h.ultra A (h.sub A hA).1 (h.sub A hA).2).1 hA
  rw [e] at this; exact this h.top

theorem UltraOn.not_single {W : ZFClass.{u}} {κ : Ordinal.{u}} {U A x : ZFSet.{u}}
    (h : UltraOn W κ U) (np : ∀ α < κ, ({α.toZFSet} : ZFSet.{u}) ∉ U) (hA : A ∈ U) (hx : x ∈ A)
    (one : ∀ y ∈ A, y = x) : False := by
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ((h.sub A hA).2 hx)
  have e : A = {α.toZFSet} := ZFSet.ext fun y =>
    ⟨fun m => ZFSet.mem_singleton.2 (one y m), fun m => (ZFSet.mem_singleton.1 m) ▸ hx⟩
  exact np α hα (e ▸ hA)

/-- `BT` is the set of `α ∈ μ` whose `g`-value contains `ξ`. -/
def PosSide (g μ ξ T : ZFSet.{u}) : Prop :=
  ∀ α, α ∈ T ↔ α ∈ μ ∧ ∃ x, GraphMem g α x ∧ ξ ∈ x

/-- `T` is the side of the split of `μ` at `ξ` that lies in `U`. -/
def GoodSide (g μ U ξ T : ZFSet.{u}) : Prop :=
  T ∈ U ∧ ∃ S, PosSide g μ ξ S ∧ (T = S ∨ T = μ \ S)

end

end ImOdLc.Berkeley

namespace ImOdLc.UniformDef
variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem posSide (g μ ξ T : α) : UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) =>
    Berkeley.PosSide (a g) (a μ) (a ξ) (a T)) := by
  apply UniformDef.congr (P := fun D a => ∀ b ∈ D, b ∈ a T ↔ b ∈ a μ ∧ ∃ x ∈ D, GraphMem (a g) b x ∧ a ξ ∈ x)
  · definability
  · intro D hD a ha
    have hT := TransitiveCollection.transitive hD
    have k : ∀ b, (∃ x ∈ D, GraphMem (a g) b x ∧ a ξ ∈ x) ↔ ∃ x, GraphMem (a g) b x ∧ a ξ ∈ x :=
      fun b => ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, (pair_components_mem hT (ha g) h.1).2, h⟩⟩
    refine ⟨fun h b => ?_, fun h b hb => (h b).trans (and_congr_right fun _ => (k b).symm)⟩
    by_cases hb : b ∈ D
    · exact (h b hb).trans (and_congr_right fun _ => k b)
    · exact iff_of_false (fun m => hb (hT _ (ha T) _ m)) (fun m => hb (hT _ (ha μ) _ m.1))

theorem goodSide (g μ U ξ T : α) : UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) =>
    Berkeley.GoodSide (a g) (a μ) (a U) (a ξ) (a T)) := by
  apply UniformDef.congr (P := fun D a => a T ∈ a U ∧
    ((∀ b ∈ D, b ∈ a T ↔ b ∈ a μ ∧ ∃ x ∈ D, GraphMem (a g) b x ∧ a ξ ∈ x) ∨
     (∀ b ∈ D, b ∈ a T ↔ b ∈ a μ ∧ ¬ ∃ x ∈ D, GraphMem (a g) b x ∧ a ξ ∈ x)))
  · definability
  · intro D hD a ha
    have hT := TransitiveCollection.transitive hD
    let Q : ZFSet.{u} → Prop := fun b => ∃ x, GraphMem (a g) b x ∧ a ξ ∈ x
    have k : ∀ b, (∃ x ∈ D, GraphMem (a g) b x ∧ a ξ ∈ x) ↔ Q b :=
      fun b => ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, (pair_components_mem hT (ha g) h.1).2, h⟩⟩
    have lift' : ∀ R : ZFSet.{u} → Prop, (∀ b ∈ D, b ∈ a T ↔ b ∈ a μ ∧ R b) ↔ ∀ b, b ∈ a T ↔ b ∈ a μ ∧ R b :=
      fun R => ⟨fun h b => by
        by_cases hb : b ∈ D
        · exact h b hb
        · exact iff_of_false (fun m => hb (hT _ (ha T) _ m)) (fun m => hb (hT _ (ha μ) _ m.1)),
        fun h b _ => h b⟩
    simp only [k]
    rw [lift' Q, lift' fun b => ¬ Q b]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨a T, h, Or.inl rfl⟩
      · refine ⟨ZFSet.sep Q (a μ), fun b => ZFSet.mem_sep, Or.inr (ZFSet.ext fun b => ?_)⟩
        rw [h, ZFSet.mem_sdiff, ZFSet.mem_sep]
        exact and_congr_right fun m => not_congr ⟨fun q => ⟨m, q⟩, And.right⟩
    · rintro ⟨S, hS, rfl | e⟩
      · exact Or.inl hS
      · refine Or.inr fun b => ?_
        rw [e, ZFSet.mem_sdiff, hS]
        exact and_congr_right fun m => not_congr ⟨And.right, fun q => ⟨m, q⟩⟩

end ImOdLc.UniformDef

namespace ImOdLc.Berkeley
noncomputable section
open Classical

/-- In ZF, a measurable cardinal `μ` does not inject into `P(λ)` for `λ < μ`. -/
theorem no_inj {W : ZFClass.{u}} (hW : ModelsZFClass W) {lam μ : Ordinal.{u}} (hl : OIn W lam)
    (lt' : lam < μ) (hm : MeasIn W μ) : ¬ InjPowIn W μ lam := by
  rintro ⟨g, hg, fn, tot, inj⟩
  obtain ⟨_, U, hU, ult, comp, np⟩ := hm
  have := hW.transitiveCollection
  have hμ : OIn W μ := (ult.sub _ ult.top).1
  let pos : ZFSet.{u} → ZFSet.{u} := fun ξ => ZFSet.sep (fun α => ∃ x, GraphMem g α x ∧ ξ ∈ x) μ.toZFSet
  have posW : ∀ ξ ∈ lam.toZFSet, pos ξ ∈ W := fun ξ hξ =>
    hW.sep _ (par2 hg (hW.transitive _ hl _ hξ)) hμ _
      (fun v => ∃ x ∈ W, GraphMem (v (some 0)) (v none) x ∧ v (some 1) ∈ x)
      (by
        refine UniformDef.congr (P := fun D v => ∃ x ∈ D, GraphMem (v (some 0)) (v none) x ∧ v (some 1) ∈ x)
          (by definability) ?_
        rintro D (rfl : D = W) _ _; rfl)
      (fun _ _ => ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, (pair_components_mem hW.transitive hg h.1).2, h⟩⟩)
  let side : ZFSet.{u} → ZFSet.{u} := fun ξ => if pos ξ ∈ U then pos ξ else μ.toZFSet \ pos ξ
  have sideU : ∀ ξ ∈ lam.toZFSet, side ξ ∈ U := fun ξ hξ => by
    simp only [side]; split_ifs with h
    · exact h
    · by_contra n; exact h ((ult.ultra _ (posW ξ hξ) ZFSet.sep_subset).2 n)
  have uniq : ∀ ξ S, PosSide g μ.toZFSet ξ S → S = pos ξ := fun ξ S h =>
    ZFSet.ext fun b => (h b).trans (ZFSet.mem_sep (p := fun α => ∃ x, GraphMem g α x ∧ ξ ∈ x)).symm
  have gr : funcGraph lam.toZFSet side ∈ W := by
    refine hW.graphP _ (par3 hg hμ hU) hl side (fun ξ hξ => (ult.sub _ (sideU ξ hξ)).1)
      (fun _ v => GoodSide (v (some 1)) (v (some 2)) (v (some 3)) (v none) (v (some 0)))
      (by definability) fun ξ hξ w _ => ?_
    change GoodSide g μ.toZFSet U ξ w ↔ _
    constructor
    · rintro ⟨m, S, hS, e | e⟩ <;> rw [uniq ξ S hS] at e <;> subst e
      · simp [side, m]
      · have : pos ξ ∉ U := fun p => (ult.ultra _ (posW ξ hξ) ZFSet.sep_subset).1 p m
        simp [side, this]
    · rintro rfl
      refine ⟨sideU ξ hξ, pos ξ, fun _ => ZFSet.mem_sep, ?_⟩
      simp only [side]; split_ifs <;> simp
  let B := ZFSet.sep (fun α => ∀ ξ ∈ lam.toZFSet, ∃ T ∈ U, GraphMem (funcGraph lam.toZFSet side) ξ T ∧ α ∈ T) μ.toZFSet
  have hB : B ∈ W := hW.sep _ (par3 hl hU gr) hμ _
    (fun v => ∀ ξ ∈ v (some 0), ∃ T ∈ v (some 1), GraphMem (v (some 2)) ξ T ∧ v none ∈ T)
    (by definability) fun _ _ => Iff.rfl
  have BU : B ∈ U := by
    rcases eq_or_ne lam 0 with rfl | h0
    · refine ult.up _ ult.top B hB (fun x hx => ZFSet.mem_sep.2 ⟨hx, fun ξ hξ => ?_⟩) ZFSet.sep_subset
      obtain ⟨γ, hγ, _⟩ := Ordinal.mem_toZFSet_iff.1 hξ; exact absurd hγ (not_lt_zero)
    · refine comp lam lt' _ gr (fun _ _ _ a b => (rel_graph.1 a).2.symm.trans (rel_graph.1 b).2)
        (fun γ hγ => ⟨_, sideU _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hγ),
          rel_graph.2 ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 hγ, rfl⟩⟩) B hB fun x hx => ?_
      have z : (0 : Ordinal.{u}) < lam := pos_iff_ne_zero.2 h0
      have zm := Ordinal.toZFSet_mem_toZFSet_iff.2 z
      refine ZFSet.mem_sep.2 ⟨(ult.sub _ (sideU _ zm)).2 (hx 0 z _ (rel_graph.2 ⟨zm, rfl⟩)), fun ξ hξ => ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hξ
      exact ⟨_, sideU _ hξ, rel_graph.2 ⟨hξ, rfl⟩, hx γ hγ _ (rel_graph.2 ⟨hξ, rfl⟩)⟩
  have inS : ∀ ξ ∈ lam.toZFSet, ∀ x ∈ B, x ∈ side ξ := fun ξ hξ x hx => by
    obtain ⟨T, _, r, m⟩ := (ZFSet.mem_sep.1 hx).2 ξ hξ
    rwa [(rel_graph.1 r).2]
  have agree : ∀ ξ ∈ lam.toZFSet, ∀ x ∈ B, ∀ y ∈ B, x ∈ pos ξ → y ∈ pos ξ := fun ξ hξ x hx y hy p => by
    have a := inS ξ hξ x hx; have b := inS ξ hξ y hy
    simp only [side] at a b; split_ifs at a b
    · exact b
    · exact absurd p (ZFSet.mem_sdiff.1 a).2
  obtain ⟨x, hx⟩ := ult.nonempty BU
  refine ult.not_single np BU hx fun y hy => ?_
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (ZFSet.sep_subset hx)
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (ZFSet.sep_subset hy)
  obtain ⟨s, hs, rs⟩ := tot α hα
  obtain ⟨t, ht, rt⟩ := tot β hβ
  have dir : ∀ {a b s t : ZFSet.{u}}, a ∈ B → b ∈ B → s ⊆ lam.toZFSet → Rel g a s → Rel g b t → s ⊆ t :=
    fun ha hb hs ra rb ξ m => by
      obtain ⟨w, rw', mw⟩ := (ZFSet.mem_sep.1 (agree ξ (hs m) _ ha _ hb
        (ZFSet.mem_sep.2 ⟨ZFSet.sep_subset ha, _, ra, m⟩))).2
      rwa [fn _ _ _ rb rw']
  obtain rfl : s = t := ZFSet.ext fun _ => ⟨fun m => dir hx hy hs rs rt m, fun m => dir hy hx ht rt rs m⟩
  rw [inj β hβ α hα s rt rs]

end

end ImOdLc.Berkeley
