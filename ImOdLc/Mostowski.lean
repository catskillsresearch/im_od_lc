module

public import ImOdLc.CumulativeHierarchy

/-!
# Mostowski collapse

An extensional well-founded relation on a type is isomorphic to membership on a unique
transitive set.
-/

@[expose] public section

universe u v

namespace ImOdLc

/-- A relation is extensional when elements with the same predecessors are equal. -/
def IsExtensional {α : Type v} (r : α → α → Prop) : Prop :=
  ∀ x y : α, (∀ z, r z x ↔ r z y) → x = y

/-- The Mostowski collapse: π(x) = {π(y) | y r x}. -/
noncomputable def mostowski {α : Type v} [Small.{u} α] {r : α → α → Prop} (hwf : WellFounded r) :
    α → ZFSet.{u} :=
  hwf.fix (fun x ih => ZFSet.range (fun y : {y // r y x} => ih y.1 y.2))

variable {α : Type v} [Small.{u} α] {r : α → α → Prop}

theorem mostowski_eq (hwf : WellFounded r) (x : α) :
    mostowski hwf x = ZFSet.range (fun y : {y // r y x} => mostowski hwf y.1) :=
  hwf.fix_eq _ x

@[simp]
theorem mem_mostowski (hwf : WellFounded r) {x : α} {z : ZFSet.{u}} :
    z ∈ mostowski hwf x ↔ ∃ y, r y x ∧ mostowski hwf y = z := by
  rw [mostowski_eq hwf x, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

theorem mostowski_mem (hwf : WellFounded r) {x y : α} (h : r y x) :
    mostowski hwf y ∈ mostowski hwf x :=
  (mem_mostowski hwf).2 ⟨y, h, rfl⟩

/-- The collapse of an extensional well-founded relation is injective. -/
theorem mostowski_injective (hwf : WellFounded r) (hext : IsExtensional r) :
    Function.Injective (mostowski hwf) := by
  intro x
  induction x using hwf.induction with
  | h x ih =>
    intro y hxy
    apply hext x y
    intro z
    constructor
    · intro hz
      have hm : mostowski hwf z ∈ mostowski hwf y := hxy ▸ mostowski_mem hwf hz
      obtain ⟨w, hw, he⟩ := (mem_mostowski hwf).1 hm
      have : z = w := ih z hz he.symm
      exact this ▸ hw
    · intro hz
      have hm : mostowski hwf z ∈ mostowski hwf x := hxy.symm ▸ mostowski_mem hwf hz
      obtain ⟨w, hw, he⟩ := (mem_mostowski hwf).1 hm
      have : w = z := ih w hw he
      exact this ▸ hw

/-- The collapse preserves and reflects the relation. -/
theorem mostowski_mem_iff (hwf : WellFounded r) (hext : IsExtensional r) {x y : α} :
    mostowski hwf y ∈ mostowski hwf x ↔ r y x := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := (mem_mostowski hwf).1 h
    exact (mostowski_injective hwf hext he) ▸ hz
  · exact mostowski_mem hwf

/-- The image of the Mostowski collapse. -/
noncomputable def mostowskiImage (hwf : WellFounded r) : ZFSet.{u} :=
  ZFSet.range (mostowski hwf)

@[simp]
theorem mem_mostowskiImage (hwf : WellFounded r) {z : ZFSet.{u}} :
    z ∈ mostowskiImage hwf ↔ ∃ x, mostowski hwf x = z :=
  ZFSet.mem_range

theorem mostowskiImage_transitive (hwf : WellFounded r) :
    (mostowskiImage hwf).IsTransitive := by
  intro z hz w hw
  obtain ⟨x, rfl⟩ := (mem_mostowskiImage hwf).1 hz
  obtain ⟨y, _, rfl⟩ := (mem_mostowski hwf).1 hw
  exact (mem_mostowskiImage hwf).2 ⟨y, rfl⟩

/-- Any map satisfying the recursive equation of the collapse equals the collapse. -/
theorem mostowski_unique (hwf : WellFounded r) (f : α → ZFSet.{u})
    (hf : ∀ x z, z ∈ f x ↔ ∃ y, r y x ∧ f y = z) : f = mostowski hwf := by
  funext x
  induction x using hwf.induction with
  | h x ih =>
    ext z
    rw [hf, mem_mostowski]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (ih y hy).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, ih y hy⟩

/-- An isomorphism onto a transitive set coincides with the Mostowski collapse. -/
theorem mostowski_unique_iso (hwf : WellFounded r) {M : ZFSet.{u}}
    (hM : M.IsTransitive) (f : α → ZFSet.{u})
    (hsurj : ∀ z, z ∈ M ↔ ∃ x, f x = z)
    (hiso : ∀ x y, f y ∈ f x ↔ r y x) : f = mostowski hwf := by
  apply mostowski_unique hwf f
  intro x z
  constructor
  · intro hz
    have hx : f x ∈ M := (hsurj _).2 ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (hsurj z).1 (hM _ hx hz)
    exact ⟨y, (hiso x y).1 hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hiso x y).2 hy

/-- Mostowski collapse lemma: an extensional well-founded relation is uniquely isomorphic
to a transitive set. -/
theorem mostowski_collapse (hwf : WellFounded r) (hext : IsExtensional r) :
    ∃! M : ZFSet.{u}, M.IsTransitive ∧
      ∃ f : α → ZFSet.{u}, Function.Injective f ∧
        (∀ z, z ∈ M ↔ ∃ x, f x = z) ∧
        (∀ x y, f y ∈ f x ↔ r y x) := by
  refine ⟨mostowskiImage hwf, ⟨mostowskiImage_transitive hwf, mostowski hwf,
    mostowski_injective hwf hext, fun _ => mem_mostowskiImage hwf,
    fun _ _ => mostowski_mem_iff hwf hext⟩, ?_⟩
  rintro M ⟨hM, f, _, hsurj, hiso⟩
  have hf := mostowski_unique_iso hwf hM f hsurj hiso
  ext z
  rw [hsurj, mem_mostowskiImage, hf]

/-- On a transitive set, the collapse of membership is the identity. -/
theorem mostowski_transitive {M : ZFSet.{u}} (hM : M.IsTransitive) (x : M) :
    mostowski (r := fun a b : M => a.1 ∈ b.1)
      (InvImage.wf Subtype.val ZFSet.mem_wf) x = x.1 := by
  have h := mostowski_unique
    (r := fun a b : M => a.1 ∈ b.1)
    (InvImage.wf Subtype.val ZFSet.mem_wf)
    (fun y : M => y.1) (by
      intro y z
      constructor
      · intro hz
        exact ⟨⟨z, hM y.1 y.2 hz⟩, hz, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw)
  exact (congrFun h x).symm

end ImOdLc
