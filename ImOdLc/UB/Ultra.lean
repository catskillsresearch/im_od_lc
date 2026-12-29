module
public import ImOdLc.UB.Trees
public import ImOdLc.Poveda.Reps

/-!
# Reals and sets of reals in a generic ultrapower

Elements of the generic ultrapower `M = Ult(V, J)` are represented by functions on tower
conditions. A representative of a real, of a set of reals, or of a family of sets of reals
determines the corresponding object of the ambient extension `V[J]`. These readings identify
an element of `M` with its image under the transitive collapse.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.UB

noncomputable section

open Tower Forcing Forcing.Poset Poveda
open Classical

/-- A function on the tower condition `dom` with values in `β`. -/
structure URep (k : Kind) (δ : Ordinal.{u}) (β : Type u) where
  dom : (tower k δ).C
  fn : El (Cond.get dom) → β

abbrev Rl := ULift.{u} BaireReal
abbrev RSet := ULift.{u} (Set BaireReal)

namespace URep
variable {k : Kind} {δ : Ordinal.{u}} {β : Type u}

/-- `Q` holds of the represented element. -/
def holds (r : URep k δ β) (Q : β → Prop) : (tower k δ).Val :=
  reg fun c => (tower k δ).le c r.dom ∧ ∀ (z : El (Cond.get r.dom)),
    (∃ w ∈ Cond.get c, w ∩ supp (Cond.get r.dom) = z.get) → Q (r.fn z)

/-- The relation `Q` holds between two represented elements. -/
def rel {γ : Type u} (r : URep k δ β) (s : URep k δ γ) (Q : β → γ → Prop) : (tower k δ).Val :=
  reg fun c => (tower k δ).le c r.dom ∧ (tower k δ).le c s.dom ∧
    ∀ (z : El (Cond.get r.dom)) (y : El (Cond.get s.dom)),
      (∃ w ∈ Cond.get c, w ∩ supp (Cond.get r.dom) = z.get ∧ w ∩ supp (Cond.get s.dom) = y.get) →
        Q (r.fn z) (s.fn y)

/-- The representative of a real, read in `V[J]`. Outside its domain it is read as `0`. -/
def raw (r : URep k δ Rl) (n m : ℕ) : (tower k δ).Val :=
  disj (r.holds fun a => a.down n = m) (conj (neg (inGen r.dom)) (ofProp (m = 0)))

theorem raw_dec (r : URep k δ Rl) (n : ℕ) (c : (tower k δ).C) :
    ∃ d, (tower k δ).le d c ∧ ∃ m, r.raw n m d := by
  by_cases h : ∃ d, (tower k δ).le d c ∧ (tower k δ).le d r.dom
  · obtain ⟨d, l, l'⟩ := h
    let Q : ℕ → ZFSet.{u} → Prop := fun m w => ∃ hw : w ∩ supp (Cond.get r.dom) ∈ Cond.get r.dom,
      (r.fn (El.put hw)).down n = m
    have hd : ∀ m, Det (supp (Cond.get d)) (Q m) := fun m w => by
      simp only [Q, inter_inter_of_sub (le_supp l')]
    -- some value occurs on a stationary part
    have : ∃ m, Part (Cond.get d) (Q m) := by
      by_contra hn
      push Not at hn
      have sub : ∀ m, res (Cond.get d) (Q m) ⊆ ZFSet.powerset (supp (Cond.get d)) := fun _ => res_sub
      obtain ⟨x0, hx0⟩ := nonempty_of_supp (tcond d).2.1.1
      obtain ⟨w, hw, _, hc⟩ := (tcond d).2.1.2.exists_closed hx0
        (fun m => avoid (supp (Cond.get d)) (res (Cond.get d) (Q m))) fun m => (avoid_spec (sub m) (hn m)).1
      have hm := (tle.1 l').2 w hw
      exact (avoid_spec (sub _) (hn ((r.fn (El.put hm)).down n))).2 ⟨w, ZFSet.mem_sep.2 ⟨hw, hm, rfl⟩, hc _⟩
    obtain ⟨m, hp⟩ := this
    obtain ⟨e, le, _, he⟩ := select (hd m) hp
    refine ⟨e, (tower k δ).trans le l, m, disj_left (reg_reg _) (Rep.pt_mk ?_ ⟨(tower k δ).trans le l', ?_⟩)⟩
    · exact fun _ _ a o => ⟨(tower k δ).trans o a.1, fun z ⟨w, hw, ez⟩ =>
        a.2 z ⟨_, (tle.1 o).2 w hw, by rw [inter_inter_of_sub (le_supp a.1), ez]⟩⟩
    · rintro z ⟨w, hw, ez⟩
      obtain ⟨hm, hq⟩ := (he w hw).2
      rwa [Rep.el_ext ((El.get_put hm).trans ez)] at hq
  · exact ⟨c, (tower k δ).refl c, 0, disj_right (Reg.conj' (Reg.neg' (reg_reg _)) (Reg.ofProp' _))
      ⟨fun d l g => let ⟨e, o, o'⟩ := g d ((tower k δ).refl d); h ⟨e, (tower k δ).trans o l, o'⟩, rfl⟩⟩

theorem raw_disj (r : URep k δ Rl) (n i j : ℕ) (c : (tower k δ).C) (a : r.raw n i c) (b : r.raw n j c) :
    i = j := by
  obtain ⟨d, l, x⟩ := a c ((tower k δ).refl c)
  obtain ⟨e, o, y⟩ := b d l
  have clash : ∀ {i j} {e}, r.holds (fun a => a.down n = i) e → r.holds (fun a => a.down n = j) e → i = j := by
    intro i j e x y
    obtain ⟨f, n', l, hx⟩ := x e ((tower k δ).refl e)
    obtain ⟨g, o, l', hy⟩ := y f n'
    obtain ⟨w, hw⟩ := (tcond g).2.1.nonempty
    let z := El.put ((tle.1 l').2 w hw)
    exact (hx z ⟨_, (tle.1 o).2 w hw, by rw [inter_inter_of_sub (le_supp l), El.get_put]⟩).symm.trans
      (hy z ⟨w, hw, (El.get_put _).symm⟩)
  have inc : ∀ {i} {e}, r.holds (fun a => a.down n = i) e → neg (inGen r.dom) e → False := by
    intro i e x y
    obtain ⟨f, o, l, _⟩ := x e ((tower k δ).refl e)
    exact y f o ((reg_reg _).mono (inGen_self r.dom) l)
  rcases x with x | x <;> rcases y with y | y
  · exact clash ((reg_reg _).mono x o) y
  · exact (inc ((reg_reg _).mono x o) y.1).elim
  · exact (inc y fun f l => x.1 f ((tower k δ).trans l o)).elim
  · exact x.2.trans y.2.symm

def real (r : URep k δ Rl) : RName (tower k δ) where
  val := r.raw
  reg _ _ := reg_reg _
  disj := r.raw_disj
  tot n _ c _ := r.raw_dec n c

/-- The representative of a set of reals, read in `V[J]`. -/
def set (r : URep k δ RSet) : SName (tower k δ) :=
  SName.sat fun x => ex fun s : URep k δ Rl => conj (x.eq s.real) (s.rel r fun a A => a.down ∈ A.down)

/-- `ℝ^M`: the reals of `V[J]` that lie in the ultrapower. -/
def reals (k : Kind) (δ : Ordinal.{u}) : SName (tower k δ) :=
  SName.sat fun x => ex fun s : URep k δ Rl => conj (inGen s.dom) (x.eq s.real)

/-- A family of sets of reals of the ultrapower, represented on `c`, read in `V[J]`. -/
def fam (c : (tower k δ).C) (F : ZFSet.{u} → Set (Set BaireReal)) : FName (tower k δ) :=
  FName.sat fun A => ex fun r : URep k δ RSet => conj (A.eq r.set)
    (r.rel (⟨c, fun z => ⟨F z.get⟩⟩ : URep k δ (ULift (Set (Set BaireReal)))) fun a G => a.down ∈ G.down)

theorem fam_intro {c : (tower k δ).C} {F : ZFSet.{u} → Set (Set BaireReal)} (r : URep k δ RSet)
    {d : (tower k δ).C} (h : r.rel (⟨c, fun z => ⟨F z.get⟩⟩ : URep k δ (ULift (Set (Set BaireReal))))
      (fun a G => a.down ∈ G.down) d) : (fam c F).mem r.set d :=
  fun e m => ⟨e, (tower k δ).refl e, r.set, SName.eq_refl _ e, fun e' m' =>
    ⟨e', (tower k δ).refl e', fun e'' m'' => ⟨e'', (tower k δ).refl e'', r, SName.eq_refl _ e'',
      (reg_reg _).mono h ((tower k δ).trans m'' ((tower k δ).trans m' m))⟩⟩⟩

end URep

end

end ImOdLc.UB
