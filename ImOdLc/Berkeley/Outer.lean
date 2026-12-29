module
public import ImOdLc.Berkeley.Internal

/-!
# Room for an outer model

A generic extension of a proper class of `V` need not exist inside `V`. The outer model `W`
of the proof of Theorem 3.11 is therefore placed in the next universe, where `V` is a set.
This file lifts sets and ordinals there and transports the notions used in that proof.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- The copy of a set in the next universe. -/
def up (x : ZFSet.{u}) : ZFSet.{u+1} := mostowski.{u+1, u+1} ZFSet.mem_wf x

/-- The copy of an ordinal in the next universe. -/
abbrev upO (α : Ordinal.{u}) : Ordinal.{u+1} := Ordinal.lift.{u+1} α

theorem mem_up {x : ZFSet.{u}} {z : ZFSet.{u+1}} : z ∈ up x ↔ ∃ y ∈ x, up y = z := mem_mostowski _

theorem up_ext : IsExtensional (fun a b : ZFSet.{u} => a ∈ b) := fun _ _ h => ZFSet.ext h

theorem up_inj : Function.Injective (up : ZFSet.{u} → ZFSet.{u+1}) := mostowski_injective _ up_ext

@[simp] theorem up_mem_up {x y : ZFSet.{u}} : up x ∈ up y ↔ x ∈ y := mostowski_mem_iff.{u+1, u+1} _ up_ext

theorem up_pair1 (x : ZFSet.{u}) : up {x} = {up x} := ZFSet.ext fun z => by
  rw [mem_up, ZFSet.mem_singleton]; simp [eq_comm]

theorem up_pair2 (x y : ZFSet.{u}) : up {x, y} = {up x, up y} := ZFSet.ext fun z => by
  rw [mem_up, ZFSet.mem_pair]
  constructor
  · rintro ⟨w, hw, rfl⟩; rcases ZFSet.mem_pair.1 hw with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

theorem up_kpair (x y : ZFSet.{u}) : up (ZFSet.pair x y) = ZFSet.pair (up x) (up y) := by
  simp only [ZFSet.pair, up_pair1, up_pair2]

theorem up_ord (α : Ordinal.{u}) : up α.toZFSet = (upO α).toZFSet := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    refine ZFSet.ext fun z => ?_
    rw [mem_up, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hw
      exact ⟨_, Ordinal.lift_lt.2 hβ, (ih β hβ).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨β, hβ, rfl⟩ := Ordinal.lt_lift_iff.1 hb
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.2 hβ, ih β hβ⟩

/-- The copy of a class in the next universe. -/
def upC (M : ZFClass.{u}) : ZFClass.{u+1} := {z | ∃ x ∈ M, up x = z}

theorem up_mem_upC {M : ZFClass.{u}} {x : ZFSet.{u}} : up x ∈ upC M ↔ x ∈ M :=
  ⟨fun ⟨_, h, e⟩ => up_inj e ▸ h, fun h => ⟨x, h, rfl⟩⟩

theorem orel_up (g : ZFSet.{u}) (α β : Ordinal.{u}) : ORel (up g) (upO α) (upO β) ↔ ORel g α β := by
  rw [ORel, ← up_ord, ← up_ord, Rel, ← up_kpair, up_mem_up]


theorem forall_up {α : Ordinal.{u}} {P : Ordinal.{u+1} → Prop} :
    (∀ b < upO α, P b) ↔ ∀ β < α, P (upO β) :=
  ⟨fun h _ k => h _ (Ordinal.lift_lt.2 k), fun h _ k => let ⟨β, l, e⟩ := Ordinal.lt_lift_iff.1 k; e ▸ h β l⟩

theorem exists_up {α : Ordinal.{u}} {P : Ordinal.{u+1} → Prop} :
    (∃ b < upO α, P b) ↔ ∃ β < α, P (upO β) :=
  ⟨fun ⟨_, k, p⟩ => let ⟨β, l, e⟩ := Ordinal.lt_lift_iff.1 k; ⟨β, l, cast (congrArg P e.symm) p⟩,
    fun ⟨_, k, p⟩ => ⟨_, Ordinal.lift_lt.2 k, p⟩⟩

theorem surj_up (g : ZFSet.{u}) (α β : Ordinal.{u}) : Surj (ORel (up g)) (upO α) (upO β) ↔ Surj (ORel g) α β := by
  simp only [Surj, Funl, forall_up, exists_up, orel_up, Ordinal.lift_inj]

theorem cof_up (g : ZFSet.{u}) (α β : Ordinal.{u}) : Cof (ORel (up g)) (upO α) (upO β) ↔ Cof (ORel g) α β := by
  simp only [Cof, Funl, forall_up, exists_up, orel_up, Ordinal.lift_inj, Ordinal.lift_le]

theorem surjIn_up {M : ZFClass.{u}} {α β : Ordinal.{u}} : SurjIn (upC M) (upO α) (upO β) ↔ SurjIn M α β :=
  ⟨fun ⟨_, ⟨g, h, e⟩, k⟩ => ⟨g, h, (surj_up g α β).1 (e ▸ k)⟩,
    fun ⟨g, h, k⟩ => ⟨_, ⟨g, h, rfl⟩, (surj_up g α β).2 k⟩⟩

theorem cofIn_up {M : ZFClass.{u}} {α β : Ordinal.{u}} : CofIn (upC M) (upO α) (upO β) ↔ CofIn M α β :=
  ⟨fun ⟨_, ⟨g, h, e⟩, k⟩ => ⟨g, h, (cof_up g α β).1 (e ▸ k)⟩,
    fun ⟨g, h, k⟩ => ⟨_, ⟨g, h, rfl⟩, (cof_up g α β).2 k⟩⟩

theorem down_of_sub {x : ZFSet.{u}} {z : ZFSet.{u+1}} (h : z ⊆ up x) : ∃ y ⊆ x, up y = z :=
  ⟨ZFSet.sep (fun y => up y ∈ z) x, ZFSet.sep_subset, ZFSet.ext fun w => by
    rw [mem_up]
    exact ⟨fun ⟨_, m, e⟩ => e ▸ (ZFSet.mem_sep.1 m).2,
      fun m => let ⟨y, hy, e⟩ := mem_up.1 (h m); ⟨y, ZFSet.mem_sep.2 ⟨hy, e ▸ m⟩, e⟩⟩⟩

theorem rel_up (g x y : ZFSet.{u}) : Rel (up g) (up x) (up y) ↔ Rel g x y := by
  rw [Rel, ← up_kpair, up_mem_up]

theorem injPowIn_down {M : ZFClass.{u}} {μ lam : Ordinal.{u}}
    (h : InjPowIn (upC M) (upO μ) (upO lam)) : InjPowIn M μ lam := by
  obtain ⟨_, ⟨g, hg, rfl⟩, tot, inj⟩ := h
  refine ⟨g, hg, fun α hα => ?_, fun α hα β hβ x a b => ?_⟩
  · obtain ⟨z, hz, r⟩ := tot _ (Ordinal.lift_lt.2 hα)
    rw [← up_ord] at hz r
    obtain ⟨y, hy, rfl⟩ := down_of_sub hz
    exact ⟨y, hy, (rel_up _ _ _).1 r⟩
  · refine Ordinal.lift_inj.{u+1}.1 (inj _ (Ordinal.lift_lt.2 hα) _ (Ordinal.lift_lt.2 hβ) (up x) ?_ ?_)
    · rw [← up_ord]; exact (rel_up _ _ _).2 a
    · rw [← up_ord]; exact (rel_up _ _ _).2 b

end

end ImOdLc.Berkeley
