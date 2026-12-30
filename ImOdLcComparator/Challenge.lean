module
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Order.Cofinal
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.ZFC.Rank
public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Semantics
@[expose] public section
universe u v
namespace SetModel
section
open FirstOrder FirstOrder.Language
inductive Rel : ℕ → Type
  | mem : Rel 2
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩
def memF {α : Type} {n : ℕ} (s t : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := L) Rel.mem s t
scoped infix:88 " ∈' " => memF
def DP {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  (Set.univ : Set V).Definable L {c | P c}
class IsZ (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x
class IsZF (V : Type u) [L.Structure V] : Prop extends IsZ V where
  replacement : ∀ F : V → V → Prop, DP (fun c : Fin 2 → V => F (c 0) (c 1)) → ∀ a : V,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y
class IsZFC (V : Type u) [L.Structure V] : Prop extends IsZF V where
  choice : ∀ a : V, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : V, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y
instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V]
open Classical in
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a
noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose
noncomputable def power (x : V) : V := (IsZ.power x).choose
noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩
noncomputable instance instInter : Inter V := ⟨fun x y => sep x (· ∈ y)⟩
noncomputable instance instSDiff : SDiff V := ⟨fun x y => sep x (· ∉ y)⟩
def IsTrans (t : V) : Prop := ∀ y, y ∈ t → y ⊆ t
noncomputable def opair (x y : V) : V := upair (upair x x) (upair x y)
noncomputable def prod (x y : V) : V :=
  sep (power (power (x ∪ y))) fun p => ∃ a, ∃ b, a ∈ x ∧ b ∈ y ∧ p = opair a b
noncomputable def dom (r : V) : V := sep (sUnion (sUnion r)) fun a => ∃ b, opair a b ∈ r
noncomputable def ran (r : V) : V := sep (sUnion (sUnion r)) fun b => ∃ a, opair a b ∈ r
noncomputable def app (f x : V) : V := sUnion (sep (ran f) fun y => opair x y ∈ f)
def IsFunc (f x y : V) : Prop :=
  f ⊆ prod x y ∧ ∀ a, a ∈ x → ∃ b, opair a b ∈ f ∧ ∀ b', opair a b' ∈ f → b' = b
end
section
variable {V : Type u} [L.Structure V]
variable [IsZ V]
noncomputable def succ (x : V) : V := x ∪ upair x x
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]
def IsFn (g x : V) : Prop := IsFunc g x (ran g)
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
open Classical in
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅
noncomputable def lam (x : V) (F : V → V) : V := repl x fun y => opair y (F y)
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
variable (H : V → V → V)
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
open Classical in
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]
def IsInj (f x y : V) : Prop :=
  IsFunc f x y ∧ ∀ a b, a ∈ x → b ∈ x → app f a = app f b → a = b
def LeC (x y : V) : Prop := ∃ f, IsInj f x y
scoped infix:50 " ≼ᶜ " => LeC
def SizeLt (x κ : V) : Prop := ∃ α, α ∈ κ ∧ x ≼ᶜ α
def IsCard (κ : V) : Prop := IsOrd κ ∧ ∀ α, α ∈ κ → ¬ κ ≼ᶜ α
def IsReg (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β
def IsInacc (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ α, α ∈ κ → SizeLt (power α) κ
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C
end
section
variable {V : Type u} [L.Structure V] [IsZ V] {n : ℕ}
noncomputable def Pk (δ X : V) : V := sep (power X) fun s => SizeLt s δ
structure IsNormalMeasure (U δ X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ Pk δ X
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ Pk δ X → B ∈ U
  ultra : ∀ A, A ⊆ Pk δ X → A ∈ U ∨ Pk δ X \ A ∈ U
  complete : ∀ α f, α ∈ δ → IsFunc f α U → sep (Pk δ X) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U
  fine : ∀ x, x ∈ X → sep (Pk δ X) (fun s => x ∈ s) ∈ U
  normal : ∀ f, IsFunc f (Pk δ X) X → sep (Pk δ X) (fun s => app f s ∈ s) ∈ U →
    ∃ x, sep (Pk δ X) (fun s => app f s = x) ∈ U
def IsSupercompact (δ : V) : Prop :=
  IsOrd δ ∧ omega ∈ δ ∧ ∀ l, IsOrd l → δ ⊆ l → ∃ U, IsNormalMeasure U δ l
end
section
open FirstOrder FirstOrder.Language
inductive IsDelta0 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | falsum {n : ℕ} : IsDelta0 (⊥ : L.BoundedFormula Empty n)
  | equal {n : ℕ} (s t : L.Term (Empty ⊕ Fin n)) : IsDelta0 (s =' t)
  | mem {n : ℕ} (s t : L.Term (Empty ⊕ Fin n)) : IsDelta0 (s ∈' t)
  | imp {n : ℕ} {φ ψ : L.BoundedFormula Empty n} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (φ ⟹ ψ)
  | ball {n : ℕ} (i : Fin n) {φ : L.BoundedFormula Empty (n + 1)} : IsDelta0 φ →
      IsDelta0 (∀' ((Term.var (Sum.inr (Fin.last n)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ φ))
inductive IsPi1 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | delta0 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsDelta0 φ → IsPi1 φ
  | all {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsPi1 φ → IsPi1 (∀' φ)
inductive IsSigma2 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | pi1 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsPi1 φ → IsSigma2 φ
  | ex {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsSigma2 φ → IsSigma2 (∃' φ)
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
noncomputable def col (m x : V) : V := recV (fun x g => repl (x ∩ m) (app g)) x
noncomputable def tc (x : V) : V := recV (fun x g => x ∪ bigU x (app g)) x
noncomputable def recU (H : V → V → V) (x : V) : V :=
  bigU x (recV fun x g =>
    bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g)))))
noncomputable def recT (H : V → V → V) (x : V) : V := H x (recU H x)
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
def classSub (N : V → Prop) : L.Substructure V := ⟨{x | N x}, fun f => f.elim⟩
end
section
variable {V : Type u} [L.Structure V] [IsZ V]
noncomputable def chk (x : V) : V := opair ∅ x
noncomputable def nm (τ : V) : V := opair (succ ∅) τ
def Le (P R q p : V) : Prop := q ∈ P ∧ p ∈ P ∧ opair q p ∈ R
def IsPoset (P R : V) : Prop :=
  (∃ p, p ∈ P) ∧ (∀ p, p ∈ P → Le P R p p) ∧ ∀ p q r, Le P R p q → Le P R q r → Le P R p r
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {W : Type v} [L.Structure W]
variable [IsZF V]
open Classical in
noncomputable def lst (P : V → Prop) : V :=
  if h : ∃ β, IsOrd β ∧ P β ∧ ∀ γ, γ ∈ β → ¬ P γ then h.choose else ∅
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
noncomputable def psnd (x : V) : V := sUnion (sep (sUnion x) fun b => ∃ a, x = opair a b)
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
noncomputable def FinSeq (M : V) : V :=
  sep (fins (prod omega M)) fun s => ∃ n, n ∈ (omega : V) ∧ IsFunc s n M
noncomputable def snoc (s x : V) : V := s ∪ upair (opair (dom s) x) (opair (dom s) x)
def SatStep (M c g s : V) : Prop :=
  (∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
  (∃ i j, c = opair (succ ∅) (opair i j) ∧ app s i ∈ app s j) ∨
  (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ app g a → s ∈ app g b)) ∨
  ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ M → snoc s x ∈ app g a
noncomputable def Sat (M c : V) : V := recT (fun c g => sep (FinSeq M) (SatStep M c g)) c
noncomputable def sq : ∀ {n : ℕ}, (Fin n → V) → V
  | 0, _ => ∅
  | n + 1, c => snoc (sq fun i : Fin n => c i.castSucc) (c (Fin.last n))
noncomputable def PDef (M : V) : V :=
  sep (power M) fun y =>
    ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq M ∧ ∀ x, x ∈ M → (x ∈ y ↔ snoc s x ∈ Sat M c)
noncomputable def Lv (X α : V) : V :=
  recV (fun α g => tc (upair X X) ∪ bigU α fun β => PDef (app g β)) α
def InL (X x : V) : Prop := ∃ α, IsOrd α ∧ x ∈ Lv X α
def IsODL (X z : V) : Prop :=
  ∃ α, IsOrd α ∧ z ∈ sep (Vs α) (InL X) ∧
    ∃ c, c ∈ Vs (omega : V) ∧
      ∃ s, s ∈ FinSeq α ∧ ∀ y,
        y ∈ sep (Vs α) (InL X) → (y = z ↔ snoc s y ∈ Sat (sep (Vs α) (InL X)) c)
def IsHODL (X x : V) : Prop := ∀ z, z ∈ tc (upair x x) → IsODL X z
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
def AEs (U δ X : V) (P : V → Prop) : Prop := sep (Pk δ X) P ∈ U
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
noncomputable def cmp (j s : V) : V := lam (dom s) fun i => app j (app s i)
def IsElemEmb (j M N : V) : Prop :=
  IsFunc j M N ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ cmp j s ∈ Sat N c)
def IsCrit (j κ : V) : Prop := (∀ α, α ∈ κ → app j α = α) ∧ κ ∈ app j κ
def IsWoodin (δ : V) : Prop :=
  IsInacc δ ∧ ∀ A, A ⊆ Vs δ →
    ∃ κ, κ ∈ δ ∧ ∀ l, l ∈ δ →
      ∃ θ, θ ∈ δ ∧ ¬ θ ≼ᶜ κ ∧
        ∃ N, ∃ j, IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧ Vs l ⊆ N ∧
          app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l
def IsExtendible (κ : V) : Prop := IsReg κ ∧ omega ∈ κ ∧ ∀ l, IsOrd l → κ ∈ l →
  ∃ j, IsElemEmb j (Vs (succ l)) (Vs (succ (app j l))) ∧ IsCrit j κ ∧ l ∈ app j κ
variable (V) in
def ManyWoodin : Prop := ∀ α : V, IsOrd α → ∃ δ : V, α ∈ δ ∧ IsWoodin δ
open Classical in
noncomputable def evStep (g t h : V) : V :=
  if t = chk (psnd t) then psnd t else if t = nm (psnd t) then
    repl (sep (dom (psnd t)) fun c => ∃ s, s ∈ g ∧ opair c s ∈ psnd t) (app h) else ∅
noncomputable def ev (g t : V) : V := recT (evStep g) t
end
section
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
noncomputable def rst (f a : V) : V := sep f fun p => ∃ x, x ∈ a ∧ ∃ y, p = opair x y
noncomputable def funcs (x y : V) : V := sep (power (prod x y)) fun f => IsFunc f x y
variable (V) in
noncomputable def Rl : V := funcs omega omega
end
section
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
def IsTop (X τ : V) : Prop :=
  (∀ U, U ∈ τ → U ⊆ X) ∧ X ∈ τ ∧ (∀ U W, U ∈ τ → W ∈ τ → U ∩ W ∈ τ) ∧ ∀ S, S ⊆ τ → sUnion S ∈ τ
def IsOpenR (O : V) : Prop :=
  O ⊆ Rl V ∧ ∀ x, x ∈ O → ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y n = rst x n → y ∈ O
noncomputable def pre (X f A : V) : V := sep X fun x => app f x ∈ A
def IsContR (X τ f : V) : Prop := IsFunc f X (Rl V) ∧ ∀ O, IsOpenR O → pre X f O ∈ τ
def IsNwd (τ N : V) : Prop :=
  ∀ U, U ∈ τ → (∃ x, x ∈ U) → ∃ W, W ∈ τ ∧ (∃ x, x ∈ W) ∧ W ⊆ U ∧ ∀ x, x ∈ W → x ∉ N
def HasBP (X τ B : V) : Prop :=
  ∃ U, U ∈ τ ∧ ∃ N, IsFn N omega ∧ (∀ k, k ∈ (omega : V) → IsNwd τ (app N k)) ∧
    ∀ x, x ∈ X → (∀ k, k ∈ (omega : V) → x ∉ app N k) → (x ∈ B ↔ x ∈ U)
def IsUB (A : V) : Prop :=
  A ⊆ Rl V ∧ ∀ X τ f, IsTop X τ → IsContR X τ f → HasBP X τ (pre X f A)
end
end SetModel
namespace Woodin2019
section
open FirstOrder FirstOrder.Language
open SetModel
variable (V : Type u) [L.Structure V] [IsZF V]
variable {V}
def HODL (A : V) : L.Substructure V := classSub (IsHODL (opair A (Rl V)))
end
section
open FirstOrder FirstOrder.Language
open SetModel
variable (V : Type u) [L.Structure V] [IsZF V]
variable {V}
variable (V)
structure IsUltimateL : Prop where
  manyWoodin : ManyWoodin V
  reflects : ∀ φ : L.Sentence, IsSigma2 φ → V ⊨ φ → ∃ A : V, IsUB A ∧ HODL A ⊨ φ
end
section
open FirstOrder FirstOrder.Language
open SetModel
variable (V : Type u) [L.Structure V] [IsZF V]
variable {V}
variable (V)
variable {V}
structure IsInnerModel (N : V → Prop) : Prop where
  definable : DP fun c : Fin 1 → V => N (c 0)
  trans : ∀ x y, N x → y ∈ x → N y
  ord : ∀ α, IsOrd α → N α
  zfc : IsZFC (classSub N)
structure IsWeakExtenderModel (N : V → Prop) (δ : V) : Prop extends IsInnerModel N where
  supercompact : IsSupercompact δ
  exists_measure : ∀ l, IsOrd l → δ ∈ l → ∃ U, IsNormalMeasure U δ l ∧ sep (Pk δ l) N ∈ U ∧ N (sep U N)
structure IsGenericOver (N : V → Prop) (P R g : V) : Prop where
  subset : g ⊆ P
  up : ∀ p q, p ∈ g → Le P R p q → q ∈ g
  dir : ∀ p q, p ∈ g → q ∈ g → ∃ r, r ∈ g ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D, N D → D ⊆ P → (∀ p, p ∈ P → ∃ q, q ∈ D ∧ Le P R q p) → ∃ p, p ∈ g ∧ p ∈ D
def HasGenericity (N : V → Prop) (δ : V) : Prop := ∀ σ, σ ⊆ δ → SizeLt σ δ →
  ∃ P R g : V, N P ∧ N R ∧ IsPoset P R ∧ SizeLt P δ ∧ IsGenericOver N P R g ∧ ∃ τ, N τ ∧ σ = ev g τ
end
section
open FirstOrder FirstOrder.Language
open SetModel
def UltimateLConjecture : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], (∃ κ : V, IsExtendible κ) →
    ∃ (N : V → Prop) (δ : V) (h : IsWeakExtenderModel N δ),
      (haveI := h.zfc; IsUltimateL (classSub N)) ∧ HasGenericity N δ
end
end Woodin2019
namespace SetModel
section
variable {V : Type u} [L.Structure V] [IsZF V]
open Classical in
noncomputable def natRec (a : V) (H : V → V → V) (n : V) : V :=
  recV (fun n g => if n = ∅ then a else H (sUnion n) (app g (sUnion n))) n
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
noncomputable def dbl (k : V) : V := natRec ∅ (fun _ r => succ (succ r)) k
noncomputable def cardSucc (x : V) : V := lst fun μ => ¬ μ ≼ᶜ x
def IsSing (θ : V) : Prop := IsCard θ ∧ omega ⊆ θ ∧ ¬ IsReg θ
def IsClubIn (C δ : V) : Prop :=
  C ⊆ δ ∧ (∀ α, α ∈ δ → ∃ β, β ∈ C ∧ α ∈ β) ∧
    ∀ α, α ∈ δ → ∅ ∈ α → (∀ β, β ∈ α → ∃ η, η ∈ C ∧ η ∈ α ∧ β ∈ η) → α ∈ C
def IsStationary (S δ : V) : Prop := ∀ C, IsClubIn C δ → ∃ α, α ∈ S ∧ α ∈ C
noncomputable def cofOmega (δ : V) : V :=
  sep δ fun α => ∅ ∈ α ∧ ∃ a, a ≼ᶜ omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η
noncomputable def pr (m n : V) : V := natRec (succ (dbl n)) (fun _ r => dbl r) m
noncomputable def hfe (n : V) : V := recV (fun n g => sep (ran g ∪ sUnion (ran g)) fun x =>
  ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ n = pr m k ∧ (x = app g m ∨ x ∈ app g k)) n
def IsDefAt (α β n P z : V) : Prop :=
  P ∈ Vs α ∧ z ∈ Vs α ∧ β ∈ Vs α ∧ ∀ y, y ∈ Vs α → (y = z ↔ sq ![P, β, y] ∈ Sat (Vs α) (hfe n))
def IsOD (P z : V) : Prop := ∃ α β n, IsOrd α ∧ IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n P z
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
def HD (P z : V) : Prop := ∀ u, u ∈ tc (upair z z) → IsOD P u
end
section
open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
def SizeLtIn (N : V → Prop) (x κ : V) : Prop := ∃ α, α ∈ κ ∧ ∃ f, N f ∧ IsInj f x α
noncomputable def cardSuccIn (N : V → Prop) (x : V) : V := lst fun μ => ¬ ∃ f, N f ∧ IsInj f μ x
end
end SetModel
namespace Woodin2019
section
open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
noncomputable def interIn (X Z : V) : V := sep X fun x => ∀ A, A ∈ Z → x ∈ A
structure IsUF (U X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ X
  empty_notMem : ∅ ∉ U
  inter : ∀ A B, A ∈ U → B ∈ U → A ∩ B ∈ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ X → B ∈ U
  ultra : ∀ A, A ⊆ X → A ∈ U ∨ X \ A ∈ U
def IsNonprincipal (U X : V) : Prop := ∀ a, a ∈ X → upair a a ∉ U
def IsCompl (U X δ : V) : Prop := ∀ Z, Z ⊆ U → SizeLt Z δ → interIn X Z ∈ U
def IsMeasurable (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∃ U, IsUF U κ ∧ IsNonprincipal U κ ∧ IsCompl U κ κ
end
end Woodin2019
namespace ImOdLc.Berkeley
section
open FirstOrder FirstOrder.Language
open SetModel Woodin2019
variable {V : Type u} [L.Structure V]
structure IsZFInner (N : V → Prop) : Prop where
  definable : DP fun c : Fin 1 → V => N (c ⟨0, Nat.zero_lt_one⟩)
  trans : ∀ x y, N x → y ∈ x → N y
  ord : ∀ α, IsOrd α → N α
  zf : IsZF (classSub N)
def IsRegInN (N : V → Prop) [IsZF (classSub N)] (κ : V) : Prop :=
  ∃ h : N κ, IsReg (⟨κ, h⟩ : classSub N)
def IsMeasurableInN (N : V → Prop) [IsZF (classSub N)] (κ : V) : Prop :=
  ∃ h : N κ, IsMeasurable (⟨κ, h⟩ : classSub N)
def IsExtendibleInN (N : V → Prop) [IsZF (classSub N)] (κ : V) : Prop :=
  ∃ h : N κ, IsExtendible (⟨κ, h⟩ : classSub N)
noncomputable def succN [IsZF V] (N : V → Prop) (lam : V) : V :=
  cardSuccIn N lam
noncomputable def rankN [IsZF V] (N : V → Prop)
    (_hN : DP fun c : Fin 1 → V => N (c ⟨0, Nat.zero_lt_one⟩)) (α : V) : V :=
  sep (Vs α) N
noncomputable def collapse [IsZF V] (σ : V) : V :=
  col σ σ
structure IsChoicelessWeakExtender [IsZF V] (N : V → Prop) (δ : V) : Prop where
  inner : IsZFInner N
  supercompact : IsSupercompact δ
  measure : ∀ α, IsOrd α →
    ∃ U, IsNormalMeasure U δ (rankN N inner.definable α) ∧
      sep (Pk δ (rankN N inner.definable α)) N ∈ U ∧
      N (sep U N) ∧
      AEs U δ (rankN N inner.definable α) fun σ =>
        ∃ β, IsOrd β ∧ collapse σ = rankN N inner.definable β
def ClassOfExt (V : Type u) [L.Structure V] [IsZF V] : Prop :=
  ∀ α : V, IsOrd α → ∃ κ : V, α ∈ κ ∧ IsExtendible κ
def SingLimExt [IsZF V] (μ : V) : Prop :=
  IsSing μ ∧ ∀ α, α ∈ μ → ∃ δ, α ∈ δ ∧ δ ∈ μ ∧ IsExtendible δ
end
end ImOdLc.Berkeley
namespace Woodin2019
section
open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
structure IsStatPart (T lam κ S : V) : Prop where
  isFn : IsFn T lam
  subset : ∀ α, α ∈ lam → app T α ⊆ S
  stationary : ∀ α, α ∈ lam → IsStationary (app T α) κ
  disjoint : ∀ α β, α ∈ lam → β ∈ lam → α ≠ β → app T α ∩ app T β = ∅
  cover : ∀ x, x ∈ S → ∃ α, α ∈ lam ∧ x ∈ app T α
def IsOmegaStronglyMeasurable (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∃ lam, lam ∈ κ ∧ ∅ ∈ lam ∧
    SizeLtIn (HD ∅) (sep (power lam) (HD ∅)) κ ∧
    ¬ ∃ T, HD ∅ T ∧ IsStatPart T lam κ (cofOmega κ)
end
section
open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
variable (V)
def HODHypothesis : Prop :=
  ∀ α : V, IsOrd α → ∃ κ : V, α ∈ κ ∧ IsReg κ ∧ ¬ IsOmegaStronglyMeasurable κ
end
section
open FirstOrder FirstOrder.Language SetModel
def HODConjecture : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], (∃ δ : V, IsSupercompact δ) → HODHypothesis V
end
end Woodin2019
namespace ImOdLc.Berkeley
section
open FirstOrder FirstOrder.Language
open SetModel Woodin2019
variable {V : Type u} [L.Structure V] [IsZF V]
structure OrdinalIso (W : Type u) [L.Structure W] [IsZF W] where
  toW : V → W
  toV : W → V
  ord_toW : ∀ α, IsOrd α → IsOrd (toW α)
  ord_toV : ∀ α, IsOrd α → IsOrd (toV α)
  left_inv : ∀ α, IsOrd α → toV (toW α) = α
  right_inv : ∀ α, IsOrd α → toW (toV α) = α
  mem_iff : ∀ α β, IsOrd α → IsOrd β → (toW α ∈ toW β ↔ α ∈ β)
structure HODInto (W : Type u) [L.Structure W] [IsZF W] (N : V → Prop)
    (ι : OrdinalIso (V := V) W) where
  emb : W → V
  image : W → V
  maps : ∀ x, HD (∅ : W) x → N (emb x)
  image_mem : ∀ x, HD (∅ : W) x → N (image x)
  image_spec : ∀ x, HD (∅ : W) x → ∀ z, z ∈ image x ↔ ∃ y, y ∈ x ∧ z = emb y
  mem_iff : ∀ x y, HD (∅ : W) x → HD (∅ : W) y → (x ∈ y ↔ emb x ∈ emb y)
  emb_image : ∀ u, HD (∅ : W) u → emb u = image u
  ord : ∀ α, IsOrd α → emb α = ι.toV α
structure WoodinExtension (N : V → Prop) where
  W : Type u
  str : L.Structure W
  countable : Countable W
  zf : letI := str; IsZF W
  zfc : letI := str; letI := zf; IsZFC W
  classExt : letI := str; letI := zf; ClassOfExt W
  ι : letI := str; letI := zf; OrdinalIso (V := V) W
  hod : letI := str; letI := zf; HODInto (V := V) W N ι
  sing : letI := str; letI := zf; letI := zfc; ∀ θ, SingLimExt θ → IsSing (ι.toW θ)
  succ : letI := str; letI := zf; letI := zfc;
    ∀ θ, SingLimExt θ → ι.toW (cardSucc θ) = cardSucc (ι.toW θ)
structure TBD [IsZFC V] (N : V → Prop) : Prop where
  inner : IsZFInner N
  thm_3_7 : ∀ δ, IsExtendible δ → IsChoicelessWeakExtender N δ
  thm_3_10 : letI := inner.zf; ∀ δ, IsExtendible δ → (∀ ε, IsExtendible ε → δ ⊆ ε) →
    ∀ κ, IsExtendible κ → δ ∈ κ → IsExtendibleInN N κ
  prop_3_12 : letI := inner.zf; ∀ κ, IsReg κ → omega ∈ κ → IsMeasurableInN N κ
  woodin_227 : letI := inner.zf; ∀ θ, SingLimExt θ → IsRegInN N (succN N θ)
  woodin_226 :
    letI := inner.zf
    ClassOfExt V →
    (∀ δ, IsExtendible δ → (∀ ε, IsExtendible ε → δ ⊆ ε) →
      ∀ κ, IsExtendible κ → δ ∈ κ → IsExtendibleInN N κ) →
    Nonempty (WoodinExtension N)
end
end ImOdLc.Berkeley
open Order Cardinal Set Filter FirstOrder FirstOrder.Language
namespace ImOdLc
def IsLimitOrd (α : Ordinal.{u}) : Prop :=
  α ≠ 0 ∧ ∀ β < α, β + 1 < α
noncomputable abbrev V (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.vonNeumann α
theorem mem_V_iff {x : ZFSet.{u}} {α : Ordinal.{u}} : x ∈ V α ↔ x.rank < α :=
  ZFSet.mem_vonNeumann
theorem toZFSet_mem_V_iff {α β : Ordinal.{u}} : α.toZFSet ∈ V β ↔ α < β := by
  rw [mem_V_iff, Ordinal.rank_toZFSet]
structure ModelsZermelo (M : ZFSet.{u}) : Prop where
  extensionality : ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y
  empty : (∅ : ZFSet.{u}) ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{u}) ∈ M
  union : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  powerset : ∀ x ∈ M, ZFSet.powerset x ∈ M
  separation : ∀ x ∈ M, ∀ p : ZFSet.{u} → Prop, ZFSet.sep p x ∈ M
  infinity : ∃ w ∈ M, (∅ : ZFSet.{u}) ∈ w ∧ ∀ y ∈ w, insert y y ∈ w
  foundation : ∀ x ∈ M, x ≠ ∅ → ∃ y ∈ x, ∀ z ∈ y, z ∉ x
  choice : ∀ x ∈ M, ∃ f ∈ M,
    (∀ p ∈ f, ∃ y ∈ x, ∃ z ∈ y, p = ZFSet.pair y z) ∧
    (∀ y ∈ x, y ≠ ∅ → ∃ z ∈ y, ZFSet.pair y z ∈ f) ∧
    (∀ y z₁ z₂, ZFSet.pair y z₁ ∈ f → ZFSet.pair y z₂ ∈ f → z₁ = z₂)
def SatisfiesReplacement (M : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ R : ZFSet.{u} → ZFSet.{u} → Prop,
    (∀ a ∈ x, ∃! b, b ∈ M ∧ R a b) →
    ∃ y ∈ M, ∀ b, b ∈ y ↔ b ∈ M ∧ ∃ a ∈ x, R a b
structure ModelsZFC (M : ZFSet.{u}) : Prop extends ModelsZermelo M where
  replacement : SatisfiesReplacement M
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2
def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MemSymbol
@[instance_reducible]
def membershipStructure {α : Type v} (f : α → ZFSet.{u}) : setLanguage.Structure α where
  funMap := fun {_} g _ => Empty.elim g
  RelMap := fun {n} r xs =>
    match n, r, xs with
    | _, .mem, xs => f (xs 0) ∈ f (xs 1)
instance zfsetStructure (M : ZFSet.{u}) : setLanguage.Structure M :=
  membershipStructure Subtype.val
instance zfclassStructure (C : ZFClass.{u}) : setLanguage.Structure C :=
  membershipStructure Subtype.val
abbrev SetFormula (α : Type v) := setLanguage.Formula α
def Satisfies (M : ZFSet.{u}) {α : Type v} (φ : SetFormula α) (a : α → M) : Prop :=
  φ.Realize a
@[simp]
abbrev ElemEmbedding (M N : ZFSet.{u}) := setLanguage.ElementaryEmbedding M N
def IsElementarySubstructure (X M : ZFSet.{u}) : Prop :=
  ∃ h : X ⊆ M, ∀ (n : ℕ) (φ : SetFormula (Fin n)) (a : Fin n → X),
    Satisfies M φ (fun i => ⟨(a i).1, h (a i).2⟩) ↔ Satisfies X φ a
noncomputable def definableSubset (M : ZFSet.{u}) {n : ℕ}
    (φ : SetFormula (Option (Fin n))) (a : Fin n → M) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ hx : x ∈ M,
    Satisfies M φ (fun i => match i with
      | none => ⟨x, hx⟩
      | some k => a k)) M
noncomputable def Def (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => ∃ (n : ℕ) (φ : SetFormula (Option (Fin n))) (a : Fin n → M),
    y = definableSubset M φ a) (ZFSet.powerset M)
def assign {A : Type*} {n : ℕ} (x : A) (a : Fin n → A) : Option (Fin n) → A :=
  fun i => i.elim x a
def CSat (D : ZFClass.{u}) {α : Type} (φ : SetFormula α) (a : α → ZFSet.{u}) : Prop :=
  ∃ h : ∀ i, a i ∈ D, φ.Realize (fun i => (⟨a i, h i⟩ : ↥D))
def ClassTransitive (D : ZFClass.{u}) : Prop :=
  ∀ x ∈ D, ∀ y ∈ x, y ∈ D
abbrev SepSat (C : ZFClass.{u}) {n : ℕ} (φ : SetFormula (Option (Fin n)))
    (a : Fin n → ZFSet.{u}) (z : ZFSet.{u}) : Prop :=
  CSat C φ (assign z a)
abbrev RelSat (C : ZFClass.{u}) {n : ℕ} (φ : SetFormula (Option (Fin (n + 1))))
    (a : Fin n → ZFSet.{u}) (x y : ZFSet.{u}) : Prop :=
  CSat C φ (assign x (Fin.cons y a))
structure ModelsZFClass (C : ZFClass.{u}) : Prop where
  transitive : ClassTransitive C
  extensionality : ∀ x ∈ C, ∀ y ∈ C, (∀ z ∈ C, z ∈ x ↔ z ∈ y) → x = y
  empty : (∅ : ZFSet.{u}) ∈ C
  pairing : ∀ x ∈ C, ∀ y ∈ C, ({x, y} : ZFSet.{u}) ∈ C
  union : ∀ x ∈ C, ZFSet.sUnion x ∈ C
  powerset : ∀ x ∈ C, ∃ p ∈ C, ∀ y, y ∈ p ↔ y ∈ C ∧ y ⊆ x
  infinity : ∃ w ∈ C, (∅ : ZFSet.{u}) ∈ w ∧ ∀ y ∈ w, insert y y ∈ w
  foundation : ∀ x ∈ C, x ≠ ∅ → ∃ y ∈ x, y ∈ C ∧ ∀ z ∈ C, z ∈ y → z ∉ x
  separation : ∀ {n : ℕ} (φ : SetFormula (Option (Fin n))) (a : Fin n → ZFSet.{u}),
    (∀ i, a i ∈ C) → ∀ x ∈ C, ZFSet.sep (SepSat C φ a) x ∈ C
  replacement : ∀ {n : ℕ} (φ : SetFormula (Option (Fin (n + 1)))) (a : Fin n → ZFSet.{u}),
    (∀ i, a i ∈ C) → ∀ x ∈ C,
      (∀ z ∈ x, ∃! w, w ∈ C ∧ RelSat C φ a z w) →
      ∃ y ∈ C, ∀ w, w ∈ y ↔ w ∈ C ∧ ∃ z ∈ x, RelSat C φ a z w
def IsChoiceFunction (x f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ y ∈ x, ∃ z ∈ y, p = ZFSet.pair y z) ∧
  (∀ y ∈ x, y ≠ ∅ → ∃ z ∈ y, ZFSet.pair y z ∈ f) ∧
  (∀ y z₁ z₂, ZFSet.pair y z₁ ∈ f → ZFSet.pair y z₂ ∈ f → z₁ = z₂)
structure ModelsZFCClass (C : ZFClass.{u}) : Prop extends ModelsZFClass C where
  choice : ∀ x ∈ C, ∃ f ∈ C, IsChoiceFunction x f
def IsExtensional {α : Type v} (r : α → α → Prop) : Prop :=
  ∀ x y : α, (∀ z, r z x ↔ r z y) → x = y
noncomputable def mostowski {α : Type v} [Small.{u} α] {r : α → α → Prop} (hwf : WellFounded r) :
    α → ZFSet.{u} :=
  hwf.fix (fun x ih => ZFSet.range (fun y : {y // r y x} => ih y.1 y.2))
noncomputable def mostowskiImage {α : Type v} [Small.{u} α] {r : α → α → Prop}
    (hwf : WellFounded r) : ZFSet.{u} :=
  ZFSet.range (mostowski hwf)
theorem setMem_wf (X : ZFSet.{u}) : WellFounded (fun a b : ↥X => a.1 ∈ b.1) :=
  InvImage.wf Subtype.val ZFSet.mem_wf
noncomputable def collapseOf (X : ZFSet.{u}) : ZFSet.{u} := mostowskiImage (setMem_wf X)
noncomputable def Lstage (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅
    (fun _ x => Def x)
    (fun β _ ih => ZFSet.iUnion (fun γ : Set.Iio β => ih γ.1 γ.2))
def L : ZFClass.{u} := {x | ∃ α : Ordinal.{u}, x ∈ Lstage α}
def VEqualsL : Prop :=
  ∀ x : ZFSet.{u}, x ∈ L
def GCH : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = succ κ
structure ODDescription where
  stage : Ordinal.{u}
  arity : ℕ
  formula : SetFormula (Option (Fin arity))
  params : Fin arity → Ordinal.{u}
def ODDescription.Valid (d : ODDescription.{u}) : Prop :=
  ∀ i, d.params i < d.stage
def ODDescription.Defines (d : ODDescription.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ h : d.Valid, x ∈ (V d.stage : ZFSet.{u}) ∧
    ∀ y : ↥(V d.stage : ZFSet.{u}),
      Satisfies (V d.stage) d.formula
        (assign y (fun i => ⟨(d.params i).toZFSet, toZFSet_mem_V_iff.2 (h i)⟩)) ↔
      y.1 = x
def IsODAt (α : Ordinal.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ d : ODDescription.{u}, d.stage = α ∧ d.Defines x
def OD : ZFClass.{u} := {x | ∃ α : Ordinal.{u}, IsODAt α x}
def iteratedUnion (x : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => x
  | n + 1 => ZFSet.sUnion (iteratedUnion x n)
noncomputable def transClosure (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion (fun n : ULift.{u} ℕ => iteratedUnion x n.down)
def HOD : ZFClass.{u} :=
  {x | x ∈ OD ∧ ∀ y ∈ transClosure x, y ∈ OD}
def VEqualsHOD : Prop :=
  ∀ x : ZFSet.{u}, x ∈ HOD
structure IsStronglyInaccessible (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  strongLimit : ∀ μ < κ, 2 ^ μ < κ
  regular : κ.ord.cof = κ
abbrev CardinalType (κ : Cardinal.{u}) : Type u := κ.ord.ToType
abbrev IsCompleteFilter {α : Type u} (κ : Cardinal.{u}) (F : Filter α) : Prop :=
  CardinalInterFilter F κ
def IsNonprincipal {α : Type u} (U : Ultrafilter α) : Prop :=
  ∀ x : α, ({x} : Set α) ∉ U
structure IsMeasurable (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  exists_ultrafilter : ∃ U : Ultrafilter (CardinalType κ),
    IsNonprincipal U ∧ IsCompleteFilter κ (U : Filter (CardinalType κ))
structure IsStronglyCompact (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  extend : ∀ (α : Type u) (F : Filter α), F.NeBot → IsCompleteFilter κ F →
    ∃ U : Ultrafilter α, (U : Filter α) ≤ F ∧ IsCompleteFilter κ (U : Filter α)
def SmallSubsets (κ : Cardinal.{u}) (α : Type u) : Type u :=
  {s : Set α // #s < κ}
def IsExacting (lam : Cardinal.{u}) : Prop :=
  ∀ ζ : Ordinal.{u}, lam.ord < ζ →
    ∃ (X : ZFSet.{u}) (j : ElemEmbedding X (V ζ)),
      IsElementarySubstructure X (V ζ) ∧
      V lam.ord ⊆ X ∧
      ∃ hl : lam.ord.toZFSet ∈ X,
        (j ⟨lam.ord.toZFSet, hl⟩).1 = lam.ord.toZFSet ∧
        ∃ α < lam.ord, ∃ hα : α.toZFSet ∈ X,
          (j ⟨α.toZFSet, hα⟩).1 ≠ α.toZFSet
def ExactingImpliesNotHOD : Prop :=
  (∃ lam : Cardinal.{u}, IsExacting lam) → ¬ VEqualsHOD.{u}
abbrev LkkVar (κ : Cardinal.{u}) : Type u :=
  CardinalType κ
inductive LkkFormula (L : Language.{u, u}) (κ : Cardinal.{u}) : Type u where
  | falsum : LkkFormula L κ
  | equal (t₁ t₂ : L.Term (LkkVar κ)) : LkkFormula L κ
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (LkkVar κ)) : LkkFormula L κ
  | imp (φ ψ : LkkFormula L κ) : LkkFormula L κ
  | iInf (s : SmallSubsets κ (LkkVar κ)) (φ : s.1 → LkkFormula L κ) : LkkFormula L κ
  | iSup (s : SmallSubsets κ (LkkVar κ)) (φ : s.1 → LkkFormula L κ) : LkkFormula L κ
  | all (s : SmallSubsets κ (LkkVar κ)) (φ : LkkFormula L κ) : LkkFormula L κ
  | ex (s : SmallSubsets κ (LkkVar κ)) (φ : LkkFormula L κ) : LkkFormula L κ
def termVars {L : Language.{u, u}} {α : Type u} : L.Term α → Set α
  | .var x => {x}
  | .func _ ts => ⋃ i, termVars (ts i)
def freeVars {L : Language.{u, u}} {κ : Cardinal.{u}} : LkkFormula L κ → Set (LkkVar κ)
  | .falsum => ∅
  | .equal t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .rel _ ts => ⋃ i, termVars (ts i)
  | .imp φ ψ => freeVars φ ∪ freeVars ψ
  | .iInf _ φ => ⋃ i, freeVars (φ i)
  | .iSup _ φ => ⋃ i, freeVars (φ i)
  | .all s φ => freeVars φ \ s.1
  | .ex s φ => freeVars φ \ s.1
def IsLkkSentence {L : Language.{u, u}} {κ : Cardinal.{u}} (φ : LkkFormula L κ) : Prop :=
  freeVars φ = ∅
noncomputable def updateAssign {κ : Cardinal.{u}} {M : Type u} (s : Set (LkkVar κ))
    (xs : s → M) (v : LkkVar κ → M) : LkkVar κ → M :=
  open Classical in
  fun x => if hx : x ∈ s then xs ⟨x, hx⟩ else v x
noncomputable def realize {L : Language.{u, u}} {κ : Cardinal.{u}} {M : Type u} [L.Structure M] :
    LkkFormula L κ → (LkkVar κ → M) → Prop
  | .falsum, _ => False
  | .equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | .rel R ts, v => Structure.RelMap R fun i => (ts i).realize v
  | .imp φ ψ, v => realize φ v → realize ψ v
  | .iInf _ φ, v => ∀ i, realize (φ i) v
  | .iSup _ φ, v => ∃ i, realize (φ i) v
  | .all s φ, v => ∀ xs : s.1 → M, realize φ (updateAssign s.1 xs v)
  | .ex s φ, v => ∃ xs : s.1 → M, realize φ (updateAssign s.1 xs v)
noncomputable def RealizeSentence {L : Language.{u, u}} {κ : Cardinal.{u}} {M : Type u}
    [L.Structure M] [Nonempty M] (φ : LkkFormula L κ) : Prop :=
  realize φ fun _ => Classical.choice ‹Nonempty M›
structure LkkModel (L : Language.{u, u}) where
  Dom : Type u
  str : L.Structure Dom
  nonempty : Nonempty Dom
instance {L : Language.{u, u}} (ℳ : LkkModel L) : L.Structure ℳ.Dom := ℳ.str
instance {L : Language.{u, u}} (ℳ : LkkModel L) : Nonempty ℳ.Dom := ℳ.nonempty
def ModelsTheory {L : Language.{u, u}} {κ : Cardinal.{u}} (ℳ : LkkModel L)
    (T : Set (LkkFormula L κ)) : Prop :=
  ∀ φ ∈ T, RealizeSentence (M := ℳ.Dom) φ
def Satisfiable {L : Language.{u, u}} {κ : Cardinal.{u}} (T : Set (LkkFormula L κ)) : Prop :=
  ∃ ℳ : LkkModel L, ModelsTheory ℳ T
def KappaSatisfiable {L : Language.{u, u}} {κ : Cardinal.{u}} (T : Set (LkkFormula L κ)) : Prop :=
  ∀ T0 ⊆ T, #T0 < κ → Satisfiable T0
def LkkCompact (κ : Cardinal.{u}) : Prop :=
  ∀ (L : Language.{u, u}) (T : Set (LkkFormula L κ)),
    (∀ φ ∈ T, IsLkkSentence φ) → KappaSatisfiable T → Satisfiable T
end ImOdLc
namespace ImOdLc
theorem im_od_lc_main_results :
    ModelsZermelo (V (Ordinal.omega0 + Ordinal.omega0) : ZFSet.{u}) ∧
    (∀ {κ : Cardinal.{u}}, IsStronglyInaccessible κ → ModelsZFC (V κ.ord : ZFSet.{u})) ∧
    (∀ {κ : Cardinal.{u}}, IsMeasurable κ → IsStronglyInaccessible κ) ∧
    (∀ {κ : Cardinal.{u}}, IsStronglyCompact κ ↔ Cardinal.aleph0 < κ ∧ LkkCompact κ) ∧
    ModelsZFClass (L : ZFClass.{u}) ∧
    (∀ {lam : Ordinal.{u}}, IsLimitOrd lam → ∀ {X : ZFSet.{u}}, IsElementarySubstructure X (Lstage lam) → (∃ x, x ∈ X) → ∃ β ≤ lam, collapseOf X = Lstage β) ∧
    ModelsZFCClass (L : ZFClass.{u}) ∧
    (VEqualsL.{u} → GCH.{u}) ∧
    (VEqualsL.{u} → (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) ∧
    ModelsZFCClass (HOD : ZFClass.{u}) ∧
    ((L : ZFClass.{u}) ⊆ HOD) ∧
    (∀ {α : Type v} [Small.{u} α] {r : α → α → Prop}, WellFounded r → IsExtensional r → ∃! M : ZFSet.{u}, M.IsTransitive ∧ ∃ f : α → ZFSet.{u}, Function.Injective f ∧ (∀ z, z ∈ M ↔ ∃ x, f x = z) ∧ (∀ x y, f y ∈ f x ↔ r y x)) ∧
    ((∃ κ : Cardinal.{u}, IsMeasurable κ) → ¬ VEqualsL.{u}) ∧
    ExactingImpliesNotHOD.{u} ∧
    (∀ {V : Type u} [SetModel.L.Structure V] [SetModel.IsZFC V] [Countable V] {N : V → Prop}, ImOdLc.Berkeley.TBD N → ImOdLc.Berkeley.ClassOfExt V → ∃ (W : Type u) (_ : SetModel.L.Structure W) (_ : Countable W) (_ : SetModel.IsZFC W), (∃ δ : W, SetModel.IsExtendible δ) ∧ ¬ Woodin2019.HODHypothesis W) ∧
    (∀ {V : Type u} [SetModel.L.Structure V] [SetModel.IsZFC V] [Countable V] {N : V → Prop}, ImOdLc.Berkeley.TBD N → ImOdLc.Berkeley.ClassOfExt V → ¬ Woodin2019.HODConjecture.{u}) ∧
    (∀ {V : Type u} [SetModel.L.Structure V] [Countable V] [SetModel.IsZFC V], Woodin2019.IsUltimateL V → ¬ ∃ δ : V, SetModel.IsSupercompact δ) ∧
    ((∃ (W : Type u) (_ : SetModel.L.Structure W) (_ : Countable W) (_ : SetModel.IsZFC W), ∃ κ : W, SetModel.IsExtendible κ) → ¬ Woodin2019.UltimateLConjecture.{u}) :=
  sorry
end ImOdLc
