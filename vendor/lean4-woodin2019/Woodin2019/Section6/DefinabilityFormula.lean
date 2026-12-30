module

public import Woodin2019.Basic.InternalHulls
public import Woodin2019.Basic.OrdinalPairing
public import Woodin2019.Section6.CoverClasses
public import SetModel.HODWoodin.LevelFacts

/-!
# The formula of the definability theorem

The bounded part of the formula that defines an inner model `N` with the `δ`-cover and the
`δ`-approximation property from the parameter `p = N ∩ H(δ⁺)`. It lists the closure properties of a
transitive set `A` that the proof of Lemma 6.12 uses.

* `GoodW A d i o W F Q T S x p`: the formula. The set `d` is a witness for `δ`, the set `i` contains
  injections of the ordinals of `p` into `d`, the sets `o`, `W`, `F` and `Q` are `ω`, `V_ω`, the finite
  sequences of elements of `A` and the satisfaction relation of `A`, and the formula is used for all `T` and
  `S`.
* `D0.goodW`: its quantifiers are bounded.
* `injW_iff`, `smallW_iff`, `collW_iff`, `otpW_iff`, `pairW_iff`, `imW_iff`, `satFW_iff`, `elemW_iff`: the
  meaning of its parts.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- `g` is a one-to-one function from `x` to `y`. -/
def InjW (g x y : V) : Prop :=
  IsFunc g x y ∧ ∀ a, a ∈ x → ∀ b, b ∈ x → ∀ w, w ∈ y → opair a w ∈ g → opair b w ∈ g → a = b

/-- `A` contains a one-to-one function from `u` to an element of `d`. -/
def SmallW (A u d : V) : Prop := ∃ ν, ν ∈ d ∧ ∃ g, g ∈ A ∧ InjW g u ν

/-- The function `e` from `θ` to `A` is the collapse of the relation `E`. -/
def CollW (A θ E e : V) : Prop :=
  IsFunc e θ A ∧ ∀ α, α ∈ θ → ∀ u, u ∈ A → opair α u ∈ e →
    (∀ z, z ∈ u → ∃ β, β ∈ θ ∧ opair β α ∈ E ∧ opair β z ∈ e) ∧
      ∀ β, β ∈ θ → opair β α ∈ E → ∃ z, z ∈ u ∧ opair β z ∈ e

/-- The function `c` from `τ` to `A` is the transitive collapse of `τ`. -/
def OtpW (A τ c : V) : Prop :=
  IsFunc c τ A ∧ ∀ a, a ∈ τ → ∀ u, u ∈ A → opair a u ∈ c →
    (∀ z, z ∈ u → ∃ b, b ∈ a ∧ b ∈ τ ∧ opair b z ∈ c) ∧
      ∀ b, b ∈ a → b ∈ τ → ∃ z, z ∈ u ∧ opair b z ∈ c

/-- `q` is the pairing function on the ordinal `θ`: `D` is the set `θ × θ`, the relation `L` is the
lexicographic order on `D`, and `q` is the collapse of `L`. -/
def PairW (A θ D L q : V) : Prop :=
  (∀ w, w ∈ D → ∃ a, a ∈ θ ∧ ∃ b, b ∈ θ ∧ w = opair a b) ∧
  (∀ a, a ∈ θ → ∀ b, b ∈ θ → ∃ w, w ∈ D ∧ w = opair a b) ∧
  (∀ a, a ∈ θ → ∀ b, b ∈ θ → ∀ c, c ∈ θ → ∀ d, d ∈ θ → ∀ v, v ∈ D → ∀ w, w ∈ D → v = opair a b →
    w = opair c d → (opair v w ∈ L ↔ a ∈ c ∨ a = c ∧ b ∈ d)) ∧ CollW A D L q

/-- `F` is the image of `E` under the function `q`, and a subset of the ordinal `κ`. -/
def ImW (A E q F κ : V) : Prop :=
  IsOrd κ ∧ (∀ z, z ∈ F → z ∈ κ) ∧ (∀ z, z ∈ F → ∃ w, w ∈ E ∧ opair w z ∈ q) ∧
    ∀ w, w ∈ E → ∀ z, z ∈ A → opair w z ∈ q → z ∈ F

/-- `o` is the set `ω`, and `W` is the set `V_ω` of the hereditarily finite sets. -/
def VomW (o W : V) : Prop :=
  o = omega ∧ (∀ x, x ∈ W → ∀ y, y ∈ x → y ∈ W) ∧ (∃ e, e ∈ W ∧ ∀ y, y ∈ e → ¬ y ∈ e) ∧
  (∀ x, x ∈ W → ∀ y, y ∈ W → ∃ z, z ∈ W ∧ (∀ u, u ∈ z → u ∈ x ∨ u = y) ∧ (∀ u, u ∈ x → u ∈ z) ∧ y ∈ z) ∧
  ∀ x, x ∈ W → ∃ s, s ∈ W ∧ ∃ k, k ∈ o ∧ IsFunc s k W ∧ ∀ y, y ∈ x → ∃ i, i ∈ k ∧ opair i y ∈ s

/-- `o` is `ω`, the set `W` of the codes of formulas is `V_ω`, the set `F` consists of the finite sequences of
elements of `A`, and `Q` is the satisfaction relation of `A`. -/
def SatFW (A o W F Q : V) : Prop :=
  VomW o W ∧ SeqW o A F ∧ ∃ n₀, n₀ ∈ o ∧ ∃ n₁, n₁ ∈ o ∧ ∃ n₂, n₂ ∈ o ∧ ∃ n₃, n₃ ∈ o ∧
    NumW n₀ n₁ n₂ n₃ ∧ SatW n₀ n₁ n₂ n₃ o W A F Q

/-- `τ` is an elementary substructure of `A`, by the criterion of Tarski and Vaught, where `F` is the set of
the finite sequences and `Q` the satisfaction relation of `A`. -/
def ElemW (A o W F Q τ : V) : Prop :=
  (∀ y, y ∈ τ → y ∈ A) ∧ ∀ c, c ∈ W → ∀ s, s ∈ F →
    (∀ w, w ∈ s → ∃ k, k ∈ o ∧ ∃ a, a ∈ τ ∧ w = opair k a) →
      (∃ x, x ∈ A ∧ ∃ t, t ∈ F ∧ SnocW o t s x ∧ ¬ t ∈ app Q c) →
        ∃ x, x ∈ τ ∧ ∃ t, t ∈ F ∧ SnocW o t s x ∧ ¬ t ∈ app Q c

/-- `x` belongs to the transitive set `A`, the ordinal `d` belongs to `p` and to `A`, and `i` contains
injections of the ordinals of `p` into `d`. -/
def BaseW (A d i x p : V) : Prop :=
  x ∈ A ∧ (∀ y, y ∈ A → ∀ z, z ∈ y → z ∈ A) ∧ IsOrd d ∧ d ∈ p ∧ d ∈ A ∧
    ∀ α, α ∈ p → IsOrd α → ∃ g, g ∈ i ∧ InjW g α d

/-- Every element of `A` is coded by a set `F ∈ A` of ordinals: it is a value of the collapse of a relation
`E` on an ordinal `θ`, and `F` is the image of `E` under the pairing function on `θ`. -/
def CodeW (A : V) : Prop :=
  ∀ y, y ∈ A → ∃ θ, θ ∈ A ∧ ∃ E, E ∈ A ∧ ∃ e, e ∈ A ∧ IsOrd θ ∧
    (∀ w, w ∈ E → ∃ a, a ∈ θ ∧ ∃ b, b ∈ θ ∧ w = opair a b) ∧ CollW A θ E e ∧
      (∃ α, α ∈ θ ∧ opair α y ∈ e) ∧
        ∃ D, D ∈ A ∧ ∃ L, L ∈ A ∧ ∃ q, q ∈ A ∧ PairW A θ D L q ∧
          ∃ F, F ∈ A ∧ ∃ κ, κ ∈ A ∧ ImW A E q F κ

/-- If `T` is a one-to-one function from `S ⊆ A` to an element of `d`, then `S` has a small cover in `A` that is
an elementary substructure of `A`. -/
def CoverW (A d o W F Q T S : V) : Prop :=
  (∀ y, y ∈ S → y ∈ A) → (∃ μ, μ ∈ d ∧ InjW T S μ) →
    ∃ τ, τ ∈ A ∧ (∀ y, y ∈ S → y ∈ τ) ∧ SmallW A τ d ∧ ElemW A o W F Q τ

/-- If `T` is an increasing sequence of length `d` of elements of `A`, then its union belongs to `A`. -/
def ChainW (A d T : V) : Prop :=
  IsFunc T d A →
    (∀ η, η ∈ d → ∀ ξ, ξ ∈ η → ∀ u, u ∈ A → ∀ v, v ∈ A → opair ξ u ∈ T → opair η v ∈ T →
      ∀ y, y ∈ u → y ∈ v) →
    ∃ b, b ∈ A ∧ (∀ y, y ∈ b → ∃ ξ, ξ ∈ d ∧ ∃ u, u ∈ A ∧ opair ξ u ∈ T ∧ y ∈ u) ∧
      ∀ ξ, ξ ∈ d → ∀ u, u ∈ A → opair ξ u ∈ T → ∀ y, y ∈ u → y ∈ b

/-- `A` contains the transitive collapses of its elements. -/
def CollapseW (A : V) : Prop := ∀ τ, τ ∈ A → ∃ c, c ∈ A ∧ OtpW A τ c

/-- `A` is closed under intersections. -/
def InterW (A : V) : Prop :=
  ∀ X, X ∈ A → ∀ β, β ∈ A → ∃ y, y ∈ A ∧ (∀ z, z ∈ y → z ∈ X ∧ z ∈ β) ∧
    ∀ z, z ∈ X → z ∈ β → z ∈ y

/-- The elements of `A` that are subsets of an ordinal of `p` belong to `p`. -/
def SubsetW (A p : V) : Prop :=
  ∀ β, β ∈ p → IsOrd β → ∀ F, F ∈ A → (∀ z, z ∈ F → z ∈ β) → F ∈ p

/-- The bounded part of the formula that defines `N` from `p = N ∩ H(δ⁺)`. -/
def GoodW (A d i o W F Q T S x p : V) : Prop :=
  BaseW A d i x p ∧ (¬ ∃ α, α ∈ d ∧ InjW T d α) ∧ SatFW A o W F Q ∧ CodeW A ∧ CoverW A d o W F Q T S ∧
    ChainW A d T ∧ CollapseW A ∧ InterW A ∧ SubsetW A p

end Defs

section Bounded

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

/-- One step of `prove_dw`. -/
local macro "dw_step" : tactic => `(tactic| first
  | with_reducible refine D0.not ?_
  | with_reducible refine D0.isOmega ?_
  | with_reducible refine D0.seqW ?_ ?_ ?_
  | with_reducible refine D0.numW ?_ ?_ ?_ ?_
  | with_reducible refine D0.satW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  | with_reducible refine D0.snocW ?_ ?_ ?_ ?_
  | with_reducible refine D0.memApp ?_ ?_ ?_
  | with_reducible refine D0.isFunc ?_ ?_ ?_
  | with_reducible refine D0.isOrd ?_
  | with_reducible refine D0.ball ?_ ?_
  | with_reducible refine D0.bex ?_ ?_
  | with_reducible refine D0.opairMem ?_ ?_ ?_
  | with_reducible refine D0.isOpair ?_ ?_ ?_
  | with_reducible refine D0.mem ?_ ?_
  | with_reducible refine D0.eq ?_ ?_
  | with_reducible refine D0.and ?_ ?_
  | with_reducible refine D0.or ?_ ?_
  | with_reducible refine D0.iff ?_ ?_
  | with_reducible refine D0.imp ?_ ?_
  | exact ⟨_, fun _ _ => rfl⟩)

/-- Proves goals `D0 P` for predicates that are written with bounded quantifiers. -/
local macro "prove_dw" : tactic => `(tactic| repeat' dw_step)

theorem D0.injW (hf : Vr f) (hg : Vr g) (hh : Vr h) :
    D0 fun A c => InjW (f A c) (g A c) (h A c) := by
  obtain ⟨i₀, hf⟩ := hf
  obtain ⟨i₁, hg⟩ := hg
  obtain ⟨i₂, hh⟩ := hh
  simp only [hf, hg, hh, InjW]
  prove_dw

local macro_rules | `(tactic| dw_step) => `(tactic| with_reducible refine D0.injW ?_ ?_ ?_)

theorem D0.smallW (hf : Vr f) (hg : Vr g) (hh : Vr h) :
    D0 fun A c => SmallW (f A c) (g A c) (h A c) := by
  obtain ⟨i₀, hf⟩ := hf
  obtain ⟨i₁, hg⟩ := hg
  obtain ⟨i₂, hh⟩ := hh
  simp only [hf, hg, hh, SmallW]
  prove_dw

local macro_rules | `(tactic| dw_step) => `(tactic| with_reducible refine D0.smallW ?_ ?_ ?_)

theorem D0.collW (hf : Vr f) (hg : Vr g) (hh : Vr h) (hk : Vr k) :
    D0 fun A c => CollW (f A c) (g A c) (h A c) (k A c) := by
  obtain ⟨i₀, hf⟩ := hf
  obtain ⟨i₁, hg⟩ := hg
  obtain ⟨i₂, hh⟩ := hh
  obtain ⟨i₃, hk⟩ := hk
  simp only [hf, hg, hh, hk, CollW]
  prove_dw

local macro_rules | `(tactic| dw_step) => `(tactic| with_reducible refine D0.collW ?_ ?_ ?_ ?_)

theorem D0.otpW (hf : Vr f) (hg : Vr g) (hh : Vr h) :
    D0 fun A c => OtpW (f A c) (g A c) (h A c) := by
  obtain ⟨i₀, hf⟩ := hf
  obtain ⟨i₁, hg⟩ := hg
  obtain ⟨i₂, hh⟩ := hh
  simp only [hf, hg, hh, OtpW]
  prove_dw

local macro_rules | `(tactic| dw_step) => `(tactic| with_reducible refine D0.otpW ?_ ?_ ?_)

theorem D0.pairW {m : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) (hh : Vr h)
    (hk : Vr k) (hm : Vr m) : D0 fun A c => PairW (f A c) (g A c) (h A c) (k A c) (m A c) := by
  obtain ⟨i₀, hf⟩ := hf
  obtain ⟨i₁, hg⟩ := hg
  obtain ⟨i₂, hh⟩ := hh
  obtain ⟨i₃, hk⟩ := hk
  obtain ⟨i₄, hm⟩ := hm
  simp only [hf, hg, hh, hk, hm, PairW]
  prove_dw

local macro_rules | `(tactic| dw_step) => `(tactic| with_reducible refine D0.pairW ?_ ?_ ?_ ?_ ?_)

theorem D0.imW {m : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) (hh : Vr h)
    (hk : Vr k) (hm : Vr m) : D0 fun A c => ImW (f A c) (g A c) (h A c) (k A c) (m A c) := by
  obtain ⟨i₀, hf⟩ := hf
  obtain ⟨i₁, hg⟩ := hg
  obtain ⟨i₂, hh⟩ := hh
  obtain ⟨i₃, hk⟩ := hk
  obtain ⟨i₄, hm⟩ := hm
  simp only [hf, hg, hh, hk, hm, ImW]
  prove_dw

local macro_rules | `(tactic| dw_step) => `(tactic| with_reducible refine D0.imW ?_ ?_ ?_ ?_ ?_)

theorem D0.satFW {m : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) (hh : Vr h)
    (hk : Vr k) (hm : Vr m) : D0 fun A c => SatFW (f A c) (g A c) (h A c) (k A c) (m A c) := by
  obtain ⟨i₀, hf⟩ := hf
  obtain ⟨i₁, hg⟩ := hg
  obtain ⟨i₂, hh⟩ := hh
  obtain ⟨i₃, hk⟩ := hk
  obtain ⟨i₄, hm⟩ := hm
  simp only [hf, hg, hh, hk, hm, SatFW, VomW]
  prove_dw

local macro_rules | `(tactic| dw_step) => `(tactic| with_reducible refine D0.satFW ?_ ?_ ?_ ?_ ?_)

theorem D0.elemW {m l : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) (hh : Vr h)
    (hk : Vr k) (hm : Vr m) (hl : Vr l) :
    D0 fun A c => ElemW (f A c) (g A c) (h A c) (k A c) (m A c) (l A c) := by
  obtain ⟨i₀, hf⟩ := hf
  obtain ⟨i₁, hg⟩ := hg
  obtain ⟨i₂, hh⟩ := hh
  obtain ⟨i₃, hk⟩ := hk
  obtain ⟨i₄, hm⟩ := hm
  obtain ⟨i₅, hl⟩ := hl
  simp only [hf, hg, hh, hk, hm, hl, ElemW]
  prove_dw

local macro_rules | `(tactic| dw_step) => `(tactic| with_reducible refine D0.elemW ?_ ?_ ?_ ?_ ?_ ?_)

theorem D0.goodW : D0 fun (A : ZModel.{u}) (c : Fin 11 → A) =>
    GoodW (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 0) (c 1) := by
  simp only [GoodW, BaseW, CodeW, CoverW, ChainW, CollapseW, InterW, SubsetW]
  prove_dw

end Bounded

section Meaning

variable {V : Type u} [L.Structure V] [IsZF V]

theorem injW_iff {g x y : V} : InjW g x y ↔ IsInj g x y := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b ha hb h => h2 a ha b hb _ (h1.app_mem ha) (h1.opair_app_mem ha)
      (h ▸ h1.opair_app_mem hb)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha b hb w _ h3 h4 => h2 a b ha hb
      (((h1.opair_mem_iff ha).1 h3).symm.trans ((h1.opair_mem_iff hb).1 h4))⟩

theorem smallW_iff {A u d : V} : SmallW A u d ↔ ∃ ν, ν ∈ d ∧ ∃ g, g ∈ A ∧ IsInj g u ν := by
  simp only [SmallW, injW_iff]

theorem SmallW.sizeLt {A u d : V} (h : SmallW A u d) : SizeLt u d := by
  obtain ⟨ν, hν, g, -, hg⟩ := smallW_iff.1 h
  exact ⟨ν, hν, g, hg⟩

theorem collW_iff {A θ E e : V} :
    CollW A θ E e ↔ IsFunc e θ A ∧ IsRelCollapse θ E e := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h1.isFn, fun α hα z => ⟨fun hz => ?_, ?_⟩⟩
    · obtain ⟨β, hβ, h3, h4⟩ := (h2 α hα _ (h1.app_mem hα) (h1.opair_app_mem hα)).1 z hz
      exact ⟨β, hβ, h3, (h1.opair_mem_iff hβ).1 h4⟩
    · rintro ⟨β, hβ, h3, rfl⟩
      obtain ⟨z, hz, h4⟩ := (h2 α hα _ (h1.app_mem hα) (h1.opair_app_mem hα)).2 β hβ h3
      exact (h1.opair_mem_iff hβ).1 h4 ▸ hz
  · rintro ⟨h1, -, h2⟩
    refine ⟨h1, fun α hα u hu h3 => ?_⟩
    rw [(h1.opair_mem_iff hα).1 h3]
    refine ⟨fun z hz => ?_, fun β hβ h4 => ⟨_, (h2 α hα _).2 ⟨β, hβ, h4, rfl⟩, h1.opair_app_mem hβ⟩⟩
    obtain ⟨β, hβ, h4, rfl⟩ := (h2 α hα z).1 hz
    exact ⟨β, hβ, h4, h1.opair_app_mem hβ⟩

theorem otpW_iff {A τ c : V} :
    OtpW A τ c ↔ IsFunc c τ A ∧ ∀ a, a ∈ τ → app c a = col τ a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, mem_induction (P := fun a => a ∈ τ → app c a = col τ a) (by prove_def)
      fun a ih ha => SetModel.ext fun z => ?_⟩
    have h3 := h2 a ha _ (h1.app_mem ha) (h1.opair_app_mem ha)
    rw [mem_col]
    constructor
    · intro hz
      obtain ⟨b, hb, hbτ, h4⟩ := h3.1 z hz
      exact ⟨b, hb, hbτ, ((h1.opair_mem_iff hbτ).1 h4).trans (ih b hb hbτ)⟩
    · rintro ⟨b, hb, hbτ, rfl⟩
      obtain ⟨z, hz, h4⟩ := h3.2 b hb hbτ
      exact ih b hb hbτ ▸ (h1.opair_mem_iff hbτ).1 h4 ▸ hz
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha u _ h3 => ?_⟩
    rw [(h1.opair_mem_iff ha).1 h3, h2 a ha]
    refine ⟨fun z hz => ?_, fun b hb hbτ => ⟨_, col_mem_col hb hbτ, h2 b hbτ ▸ h1.opair_app_mem hbτ⟩⟩
    obtain ⟨b, hb, hbτ, rfl⟩ := mem_col.1 hz
    exact ⟨b, hb, hbτ, h2 b hbτ ▸ h1.opair_app_mem hbτ⟩

theorem imW_iff {A E q D κ F : V} (hq : IsFunc q D A) (hE : E ⊆ D) :
    ImW A E q F κ ↔ IsOrd κ ∧ F ⊆ κ ∧ F = repl E (app q) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · refine SetModel.ext fun z => ?_
    rw [mem_repl]
    constructor
    · intro hz
      obtain ⟨w, hw, h3⟩ := h1 z hz
      exact ⟨w, hw, (hq.opair_mem_iff (hE w hw)).1 h3⟩
    · rintro ⟨w, hw, rfl⟩
      exact h2 w hw _ (hq.app_mem (hE w hw)) (hq.opair_app_mem (hE w hw))
  · rintro rfl
    refine ⟨fun z hz => ?_, fun w hw z _ h => (mem_repl).2 ⟨w, hw, (hq.opair_mem_iff (hE w hw)).1 h⟩⟩
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
    exact ⟨w, hw, hq.opair_app_mem (hE w hw)⟩

theorem subset_prod_iff {E θ : V} :
    (∀ w, w ∈ E → ∃ a, a ∈ θ ∧ ∃ b, b ∈ θ ∧ w = opair a b) ↔ E ⊆ prod θ θ := by
  constructor
  · intro h w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := h w hw
    exact opair_mem_prod.2 ⟨ha, hb⟩
  · intro h w hw
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h w hw)
    exact ⟨a, ha, b, hb, rfl⟩

/-- The collapse of the lexicographic order on `θ × θ` is the pairing function on `θ`. -/
theorem pairW_iff {A θ D L q : V} (hθ : IsOrd θ) : PairW A θ D L q ↔
    IsFunc q D A ∧ D = prod θ θ ∧ q = pairOrd θ ∧ ∀ v, v ∈ D → ∀ w, w ∈ D →
      (opair v w ∈ L ↔ opair v w ∈ lexR (memR θ) θ (memR θ) θ) := by
  have hW := isWellOn_pair hθ
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := collW_iff.1 h4
    have h7 : D = prod θ θ := by
      refine SetModel.ext fun w => ⟨subset_prod_iff.1 h1 w, fun hw => ?_⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hw
      obtain ⟨w, hw, rfl⟩ := h2 a ha b hb
      exact hw
    have h8 : ∀ v, v ∈ D → ∀ w, w ∈ D →
        (opair v w ∈ L ↔ opair v w ∈ lexR (memR θ) θ (memR θ) θ) := fun v hv w hw => by
      obtain ⟨a, ha, b, hb, rfl⟩ := h1 v hv
      obtain ⟨c, hc, d, hd, rfl⟩ := h1 w hw
      rw [h3 a ha b hb c hc d hd _ hv _ hw rfl rfl, opair_mem_lexR, opair_mem_memR, opair_mem_memR]
      simp [ha, hb, hc, hd]
    refine ⟨h5, h7, hW.eq_wrk ⟨h7 ▸ h6.1, fun x hx => SetModel.ext fun z => ?_⟩, h8⟩
    rw [← h7] at hx ⊢
    rw [h6.2 x hx, mem_repl]
    refine exists_congr fun y => ?_
    rw [mem_sep, and_assoc]
    exact and_congr_right fun hy => and_congr_left' (h8 y hy x hx)
  · rintro ⟨h1, rfl, rfl, h2⟩
    refine ⟨subset_prod_iff.2 (Subset.refl _), fun a ha b hb => ⟨_, opair_mem_prod.2 ⟨ha, hb⟩, rfl⟩,
      fun a ha b hb c hc d hd v hv w hw => ?_, collW_iff.2 ⟨h1, h1.isFn, fun x hx z => ?_⟩⟩
    · rintro rfl rfl
      rw [h2 _ hv _ hw, opair_mem_lexR, opair_mem_memR, opair_mem_memR]
      simp [ha, hb, hc, hd]
    · refine (hW.isRkOn_wrk.mem_iff hx).trans (exists_congr fun y => and_congr_right fun hy =>
        and_congr_left' (h2 y hy x hx).symm)

theorem vomW_iff {o W : V} : VomW o W ↔ o = omega ∧ W = Vs omega := by
  constructor
  · rintro ⟨rfl, h1, ⟨e, he, he'⟩, h3, h4⟩
    refine ⟨rfl, eq_Vs_omega_iff.2 ⟨h1, ?_, fun x hx y hy => ?_, fun x hx => ?_⟩⟩
    · exact (eq_empty_iff.2 fun y hy => he' y hy hy : e = ∅) ▸ he
    · obtain ⟨z, hz, h5, h6, h7⟩ := h3 x hx y hy
      refine (SetModel.ext fun u => ?_ : z = x ∪ upair y y) ▸ hz
      rw [mem_union, mem_upair, or_self]
      exact ⟨h5 u, fun h => h.elim (h6 u) fun h => h ▸ h7⟩
    · obtain ⟨s, -, k, hk, hs, h5⟩ := h4 x hx
      refine ⟨s, mem_FinSeq.2 ⟨k, hk, hs⟩, fun y hy => ?_⟩
      obtain ⟨i, hi, h6⟩ := h5 y hy
      exact ⟨i, hs.dom_eq ▸ hi, (hs.opair_mem_iff hi).1 h6⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := eq_Vs_omega_iff.1 (rfl : (Vs omega : V) = Vs omega)
    refine ⟨rfl, h1, ⟨_, h2, fun y hy => (notMem_empty y hy).elim⟩, fun x hx y hy =>
      ⟨_, h3 x hx y hy, fun u hu => ?_, fun u hu => mem_union.2 (.inl hu),
        mem_union.2 (.inr (mem_upair.2 (.inl rfl)))⟩, fun x hx => ?_⟩
    · rw [mem_union, mem_upair, or_self] at hu
      exact hu
    · obtain ⟨s, hs, h5⟩ := h4 x hx
      obtain ⟨k, hk, hs'⟩ := mem_FinSeq.1 hs
      refine ⟨s, FinSeq_subset_Vs_omega hs, k, hk, hs', fun y hy => ?_⟩
      obtain ⟨i, hi, rfl⟩ := h5 y hy
      have hi' := hs'.dom_eq ▸ hi
      exact ⟨i, hi', hs'.opair_app_mem hi'⟩

theorem satFW_iff {A o W F Q : V} (h0 : ∅ ∈ A) : SatFW A o W F Q ↔
    o = omega ∧ W = Vs omega ∧ F = FinSeq A ∧ Q = lam (Vs omega) (Sat A) := by
  constructor
  · rintro ⟨h1, h2, n₀, -, n₁, -, n₂, -, n₃, -, h3, h4⟩
    obtain ⟨rfl, rfl⟩ := vomW_iff.1 h1
    obtain rfl := seqW_iff.1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := numW_iff.1 h3
    exact ⟨rfl, rfl, rfl, (satW_iff h0).1 h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have h1 := succ_mem_omega (empty_mem_omega (V := V))
    have h2 := succ_mem_omega h1
    exact ⟨vomW_iff.2 ⟨rfl, rfl⟩, seqW_iff.2 rfl, _, empty_mem_omega, _, h1, _, h2, _, succ_mem_omega h2,
      numW_iff.2 ⟨rfl, rfl, rfl, rfl⟩, (satW_iff h0).2 rfl⟩

theorem elemW_iff {A τ : V} :
    ElemW A omega (Vs omega) (FinSeq A) (lam (Vs omega) (Sat A)) τ ↔ IsElemSub τ A := by
  -- the finite sequences of elements of `τ`
  have hseq : ∀ s, s ∈ FinSeq A →
      ((∀ w, w ∈ s → ∃ k, k ∈ (omega : V) ∧ ∃ a, a ∈ τ ∧ w = opair k a) ↔ s ∈ FinSeq τ) := fun s hs => by
    obtain ⟨k, hk, hf⟩ := mem_FinSeq.1 hs
    constructor
    · refine fun h => mem_FinSeq.2 ⟨k, hk, hf.isFn.isFunc fun i hi => ?_⟩
      obtain ⟨j, -, a, ha, h1⟩ := h _ (hf.opair_app_mem hi)
      exact (opair_inj.1 h1).2 ▸ ha
    · intro h w hw
      obtain ⟨m, hm, hf'⟩ := mem_FinSeq.1 h
      obtain ⟨i, a, hi, ha, rfl⟩ := mem_prod.1 (hf'.1 w hw)
      exact ⟨i, isOrd_omega.1 m hm i hi, a, ha, rfl⟩
  -- the counterexamples
  have hsn : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq A → ∀ x, x ∈ A →
      ((∃ t, t ∈ FinSeq A ∧ SnocW omega t s x ∧ ¬ t ∈ app (lam (Vs omega) (Sat A)) c) ↔
        snoc s x ∉ Sat A c) := fun c hc s hs x hx => by
    rw [app_lam hc]
    constructor
    · rintro ⟨t, -, h1, h2⟩
      exact (snocW_iff hs).1 h1 ▸ h2
    · exact fun h => ⟨_, snoc_mem_FinSeq hs hx, (snocW_iff hs).2 rfl, h⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, mem_Sat_iff_of_witness h1 fun c hc s hs ⟨y, hy, h3⟩ => ?_⟩
    have hs' := FinSeq_mono h1 s hs
    obtain ⟨x, hx, h4⟩ := h2 c hc s hs' ((hseq s hs').2 hs) ⟨y, hy, (hsn c hc s hs' y hy).2 h3⟩
    exact ⟨x, hx, (hsn c hc s hs' x (h1 x hx)).1 h4⟩
  · intro h
    refine ⟨h.1, fun c hc s hs hsτ ⟨y, hy, h3⟩ => ?_⟩
    have hs' := (hseq s hs).1 hsτ
    by_contra hcon
    push Not at hcon
    -- the code of the universal formula
    have ha : opair (succ (succ (succ ∅))) c ∈ Vs (omega : V) := opair_mem_Vs isLim_omega
      (ord_mem_Vs isLim_omega (succ_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega)))) hc
    refine (hsn c hc s hs y hy).1 h3 ((mem_Sat_all hs).1 ((h.2 _ ha s hs').1
      ((mem_Sat_all hs').2 fun x hx => (h.2 c hc _ (snoc_mem_FinSeq hs' hx)).2 ?_)) y hy)
    by_contra h4
    obtain ⟨t, h5, h6, h7⟩ := (hsn c hc s hs x (h.1 x hx)).2 h4
    exact h7 (hcon x hx t h5 h6)

end Meaning

end Woodin2019
