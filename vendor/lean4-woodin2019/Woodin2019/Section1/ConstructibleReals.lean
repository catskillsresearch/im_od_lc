module

public import Woodin2019.Section1.ConstructibleCondensation

/-!
# Definability over `V_{ω+1}` of the `Σ₁` relations on reals

A countable transitive set is given, up to isomorphism, by a set `D ⊆ ω` and a relation `E ⊆ ω × ω` that is
well-founded and extensional on `D`. The sets `D` and `E` are elements of `V_{ω+1}`, and the well-foundedness
of `E` is expressed by a quantifier over `V_{ω+1}`. So a `Σ₁` relation on the subsets of `V_ω` is definable
over `(V_{ω+1}, ∈)`, since a `Σ₁` formula with parameters `x ⊆ V_ω` that is true in `V` is true in a countable
transitive set.

* `LdRE E D φ a`: the truth of `φ` in the structure `(D, E)`.
* `ld_s1_iff_code`: the characterization of a `Σ₁` relation by countable structures `(D, E)`.
* `ld_dp_of_s1`: a `Σ₁` relation of three subsets of `V_ω` is definable over `(V_{ω+1}, ∈)`.
* `pDefRel_of_dp`: a binary relation that is definable with parameters in the metatheory satisfies
  `PDefRel`.

Reference: T. Jech, *Set Theory*, third millennium edition, Lemma 25.25.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Truth in a structure given by a set and a relation -/

section Defs

variable [IsZF V]

/-- The truth of an atomic formula, for the relation `E`. -/
def LdARel (E : V) : ∀ {l : ℕ}, Rel l → (Fin l → V) → Prop
  | _, .mem, w => opair (w 0) (w 1) ∈ E

/-- The truth of the formula `φ` in the structure with universe `D` and with the relation `E`. -/
def LdRE (E D : V) : ∀ {n : ℕ}, L.BoundedFormula Empty n → (Fin n → V) → Prop
  | _, .falsum, _ => False
  | _, .equal s t, c => tv s c = tv t c
  | _, .rel r ts, c => LdARel E r fun i => tv (ts i) c
  | _, .imp φ ψ, c => LdRE E D φ c → LdRE E D ψ c
  | _, .all φ, c => ∀ x, x ∈ D → LdRE E D φ (Fin.snoc c x)

/-- An isomorphism, given as a relation, preserves truth. -/
theorem ldRE_iff {E D N : V} {T : V → V → Prop} (h1 : ∀ i, i ∈ D → ∃ x, x ∈ N ∧ T i x)
    (h2 : ∀ x, x ∈ N → ∃ i, i ∈ D ∧ T i x) (h3 : ∀ i j x y, T i x → T j y → (i = j ↔ x = y))
    (h4 : ∀ i j x y, T i x → T j y → (opair i j ∈ E ↔ x ∈ y)) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (a c : Fin n → V), (∀ i, T (a i) (c i)) →
      (LdRE E D φ a ↔ RIn N φ c)
  | _, .falsum, _, _, _ => Iff.rfl
  | n, .equal s t, a, c, h => by
      have ht : ∀ t : L.Term (Empty ⊕ Fin n), ∃ i, ∀ c : Fin n → V, tv t c = c i := fun t => by
        cases t with
        | var x => cases x with
          | inl x => exact x.elim
          | inr i => exact ⟨i, fun _ => rfl⟩
        | func f _ => exact f.elim
      obtain ⟨i, hi⟩ := ht s
      obtain ⟨j, hj⟩ := ht t
      change tv s _ = tv t _ ↔ tv s c = tv t c
      rw [hi, hj, hi, hj]
      exact h3 _ _ _ _ (h i) (h j)
  | n, .rel (l := l) r ts, a, c, h => by
      have ht : ∀ t : L.Term (Empty ⊕ Fin n), ∃ i, ∀ c : Fin n → V, tv t c = c i := fun t => by
        cases t with
        | var x => cases x with
          | inl x => exact x.elim
          | inr i => exact ⟨i, fun _ => rfl⟩
        | func f _ => exact f.elim
      choose g hg using fun i => ht (ts i)
      change LdARel E r (fun i => tv (ts i) _) ↔ ARel r fun i => tv (ts i) c
      simp only [hg]
      cases r
      exact h4 _ _ _ _ (h _) (h _)
  | _, .imp φ ψ, a, c, h => imp_congr (ldRE_iff h1 h2 h3 h4 φ a c h) (ldRE_iff h1 h2 h3 h4 ψ a c h)
  | n, .all φ, a, c, h => by
      have h5 : ∀ i x, T i x → ∀ k, T ((Fin.snoc a i : Fin (n + 1) → V) k)
          ((Fin.snoc c x : Fin (n + 1) → V) k) := fun i x hi k => by
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simpa using hi
        · simpa using h k
      constructor
      · intro h6 x hx
        obtain ⟨i, hi, h7⟩ := h2 x hx
        exact (ldRE_iff h1 h2 h3 h4 φ _ _ (h5 i x h7)).1 (h6 i hi)
      · intro h6 i hi
        obtain ⟨x, hx, h7⟩ := h1 i hi
        exact (ldRE_iff h1 h2 h3 h4 φ _ _ (h5 i x h7)).2 (h6 x hx)

/-! ### Codes of transitive sets -/

/-- The relation `E` is extensional on `D`, and the set `p` is a function on `w` that gives an isomorphism
of `(w, ∈)` with an initial part of `(D, E)`. -/
def LdCode (D w E p : V) : Prop :=
  (∀ i, i ∈ D → ∀ j, j ∈ D → (∀ k, k ∈ D → (opair k i ∈ E ↔ opair k j ∈ E)) → i = j) ∧
  (∀ u, u ∈ w → ∃ i, i ∈ D ∧ opair u i ∈ p ∧
    ∀ k, k ∈ D → (opair k i ∈ E ↔ ∃ v, v ∈ w ∧ v ∈ u ∧ opair v k ∈ p)) ∧
  ∀ u, u ∈ w → ∀ i, i ∈ D → ∀ j, j ∈ D → opair u i ∈ p → opair u j ∈ p → i = j

/-- The element `a` of `D` stands for the subset `x` of `w`. -/
def LdAt (D w E p a x : V) : Prop :=
  a ∈ D ∧ ∀ k, k ∈ D → (opair k a ∈ E ↔ ∃ v, v ∈ w ∧ v ∈ x ∧ opair v k ∈ p)

/-- If `A` has an element in `D`, then it has an `E`-minimal element in `D`. -/
def LdWf (D E A : V) : Prop :=
  (∃ i, i ∈ D ∧ i ∈ A) → ∃ i, i ∈ D ∧ i ∈ A ∧ ∀ j, j ∈ D → j ∈ A → opair j i ∉ E

/-- The set of the subsets of `V_ω`. -/
theorem mem_Vs_succ_omega {x : V} : x ∈ Vs (succ (omega : V)) ↔ x ⊆ Vs omega := by
  rw [Vs_succ isOrd_omega, mem_power]

theorem omega_subset_Vs : (omega : V) ⊆ Vs omega := fun _ => ord_mem_Vs isLim_omega

/-- A countable transitive set that contains `V_ω` has a code. -/
theorem ld_exists_code {N : V} (hN : IsTrans N) (hNc : N ≼ᶜ omega) (hω : Vs omega ⊆ N) :
    ∃ D E p, D ⊆ omega ∧ E ⊆ Vs omega ∧ p ⊆ Vs omega ∧ LdCode D (Vs omega) E p ∧ (∀ A, LdWf D E A) ∧
      ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V), (∀ i, c i ∈ N ∧ c i ⊆ Vs omega) →
        RIn N φ c → ∃ a : Fin n → V, (∀ i, LdAt D (Vs omega) E p (a i) (c i)) ∧ LdRE E D φ a := by
  obtain ⟨f, hf, hinj⟩ := hNc
  let D : V := repl N (app f)
  let E : V := sep (prod omega omega) fun q => ∃ x y, x ∈ N ∧ y ∈ N ∧ x ∈ y ∧ q = opair (app f x) (app f y)
  let p : V := repl (Vs omega) fun u => opair u (app f u)
  have hD : ∀ i, i ∈ D ↔ ∃ x, x ∈ N ∧ i = app f x := fun i => mem_repl
  have hE : ∀ x y, x ∈ N → y ∈ N → (opair (app f x) (app f y) ∈ E ↔ x ∈ y) := fun x y hx hy => by
    have h1 : opair (app f x) (app f y) ∈ E ↔ opair (app f x) (app f y) ∈ prod omega omega ∧
      ∃ x' y', x' ∈ N ∧ y' ∈ N ∧ x' ∈ y' ∧ opair (app f x) (app f y) = opair (app f x') (app f y') :=
      mem_sep
    rw [h1, opair_mem_prod]
    constructor
    · rintro ⟨-, x', y', hx', hy', h, h2⟩
      obtain ⟨h3, h4⟩ := opair_inj.1 h2
      rwa [hinj _ _ hx hx' h3, hinj _ _ hy hy' h4]
    · exact fun h => ⟨⟨hf.app_mem hx, hf.app_mem hy⟩, x, y, hx, hy, h, rfl⟩
  have hp : ∀ u, u ∈ Vs (omega : V) → ∀ i, opair u i ∈ p ↔ i = app f u := fun u hu i => by
    have h1 : opair u i ∈ p ↔ ∃ v, v ∈ Vs (omega : V) ∧ opair u i = opair v (app f v) := mem_repl
    rw [h1]
    constructor
    · rintro ⟨v, -, h⟩; obtain ⟨rfl, rfl⟩ := opair_inj.1 h; rfl
    · rintro rfl; exact ⟨u, hu, rfl⟩
  -- the elements that stand for the subsets of `V_ω`
  have hat : ∀ x, x ∈ N → x ⊆ Vs omega → ∀ k, k ∈ D → (opair k (app f x) ∈ E ↔
      ∃ v, v ∈ Vs (omega : V) ∧ v ∈ x ∧ opair v k ∈ p) := fun x hx hxω k hk => by
    obtain ⟨y, hy, rfl⟩ := (hD k).1 hk
    rw [hE y x hy hx]
    constructor
    · exact fun h => ⟨y, hxω y h, h, (hp y (hxω y h) _).2 rfl⟩
    · rintro ⟨v, hv, hvx, h⟩
      rwa [hinj _ _ hy (hω v hv) ((hp v hv _).1 h)]
  refine ⟨D, E, p, fun i hi => ?_, fun q hq => ?_, fun q hq => ?_, ⟨fun i hi j hj h => ?_, fun u hu => ?_,
    fun u hu i _ j _ hi hj => ((hp u hu i).1 hi).trans ((hp u hu j).1 hj).symm⟩, fun A hA => ?_,
    fun φ c hc h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hD i).1 hi; exact hf.app_mem hx
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hq).1
    exact opair_mem_Vs isLim_omega (omega_subset_Vs a ha) (omega_subset_Vs b hb)
  · have h1 : ∃ v, v ∈ Vs (omega : V) ∧ q = opair v (app f v) := (mem_repl).1 hq
    obtain ⟨v, hv, rfl⟩ := h1
    exact opair_mem_Vs isLim_omega hv (omega_subset_Vs _ (hf.app_mem (hω v hv)))
  · obtain ⟨x, hx, rfl⟩ := (hD i).1 hi
    obtain ⟨y, hy, rfl⟩ := (hD j).1 hj
    refine congrArg _ (ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · have hzN := hN x hx z hz
      exact (hE z y hzN hy).1 ((h _ ((hD _).2 ⟨z, hzN, rfl⟩)).1 ((hE z x hzN hx).2 hz))
    · have hzN := hN y hy z hz
      exact (hE z x hzN hx).1 ((h _ ((hD _).2 ⟨z, hzN, rfl⟩)).2 ((hE z y hzN hy).2 hz))
  · exact ⟨app f u, (hD _).2 ⟨u, hω u hu, rfl⟩, (hp u hu _).2 rfl,
      hat u (hω u hu) (isTrans_Vs isOrd_omega u hu)⟩
  · obtain ⟨i, hi, hiA⟩ := hA
    obtain ⟨x, hx, rfl⟩ := (hD i).1 hi
    have hB : ∀ y, y ∈ sep N (fun y => app f y ∈ A) ↔ y ∈ N ∧ app f y ∈ A := fun y => mem_sep
    obtain ⟨y, hy, h1⟩ := exists_disjoint (nonempty_iff.2 ⟨x, (hB x).2 ⟨hx, hiA⟩⟩)
    obtain ⟨hyN, hyA⟩ := (hB y).1 hy
    refine ⟨app f y, (hD _).2 ⟨y, hyN, rfl⟩, hyA, fun j hj hjA h2 => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (hD j).1 hj
    exact h1 z ((hE z y hz hyN).1 h2) ((hB z).2 ⟨hz, hjA⟩)
  · refine ⟨fun i => app f (c i), fun i => ⟨(hD _).2 ⟨_, (hc i).1, rfl⟩, hat _ (hc i).1 (hc i).2⟩, ?_⟩
    refine (ldRE_iff (N := N) (T := fun i x => x ∈ N ∧ i = app f x) (fun i hi => ?_) (fun x hx => ?_)
      (fun i j x y hi hj => ?_) (fun i j x y hi hj => ?_) φ _ c fun i => ⟨(hc i).1, rfl⟩).2 h
    · obtain ⟨x, hx, h1⟩ := (hD i).1 hi; exact ⟨x, hx, hx, h1⟩
    · exact ⟨_, (hD _).2 ⟨x, hx, rfl⟩, hx, rfl⟩
    · obtain ⟨hx, rfl⟩ := hi
      obtain ⟨hy, rfl⟩ := hj
      exact ⟨hinj _ _ hx hy, congrArg _⟩
    · obtain ⟨hx, rfl⟩ := hi
      obtain ⟨hy, rfl⟩ := hj
      exact hE x y hx hy

/-- A code gives a transitive set. -/
theorem ld_of_code {D E p : V} (hDω : D ⊆ omega) (hc : LdCode D (Vs omega) E p)
    (hw : ∀ A, A ∈ Vs (succ (omega : V)) → LdWf D E A) : ∃ N, IsTrans N ∧
      ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (a c : Fin n → V), (∀ i, c i ⊆ Vs omega) →
        (∀ i, LdAt D (Vs omega) E p (a i) (c i)) → (∀ i, c i ∈ N) ∧ (LdRE E D φ a → RIn N φ c) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hwf : ∀ B, B ⊆ D → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ opair y x ∈ E := fun B hB ⟨x, hx⟩ => by
    obtain ⟨i, -, hi, h4⟩ := hw B (mem_Vs_succ_omega.2 fun z hz => omega_subset_Vs z (hDω z (hB z hz)))
      ⟨x, hB x hx, hx⟩
    exact ⟨i, hi, fun y hy => h4 y (hB y hy) hy⟩
  obtain ⟨π, hπ⟩ := exists_collapse (S := D) (R := fun j i => opair j i ∈ E) (by prove_def) hwf
  let N : V := repl D (app π)
  have hN : ∀ x, x ∈ N ↔ ∃ i, i ∈ D ∧ x = app π i := fun x => mem_repl
  have hinj : ∀ i, i ∈ D → ∀ j, j ∈ D → app π i = app π j → i = j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi, j, hj, h4, h5⟩ := hcon
    have hB : ∀ i, i ∈ sep D (fun i => ∃ j, j ∈ D ∧ app π i = app π j ∧ i ≠ j) ↔
      i ∈ D ∧ ∃ j, j ∈ D ∧ app π i = app π j ∧ i ≠ j := fun i => mem_sep
    obtain ⟨i, hi, h6⟩ := hwf _ (fun i hi => ((hB i).1 hi).1) ⟨i, (hB i).2 ⟨hi, j, hj, h4, h5⟩⟩
    obtain ⟨hi, j, hj, h4, h5⟩ := (hB i).1 hi
    -- the elements below `i` are determined by their values
    have h7 : ∀ k, k ∈ D → opair k i ∈ E → ∀ l, l ∈ D → app π k = app π l → k = l :=
      fun k hk hki l hl hkl => not_not.1 fun hne => h6 k ((hB k).2 ⟨hk, l, hl, hkl, hne⟩) hki
    refine h5 (h1 i hi j hj fun k hk => ⟨fun h => ?_, fun h => ?_⟩)
    · have h8 : app π k ∈ app π j := h4 ▸ (hπ i hi _).2 ⟨k, hk, h, rfl⟩
      obtain ⟨l, hl, hlj, h9⟩ := (hπ j hj _).1 h8
      rwa [h7 k hk h l hl h9]
    · have h8 : app π k ∈ app π i := h4 ▸ (hπ j hj _).2 ⟨k, hk, h, rfl⟩
      obtain ⟨l, hl, hli, h9⟩ := (hπ i hi _).1 h8
      rwa [← h7 l hl hli k hk h9.symm]
  have hmem : ∀ i, i ∈ D → ∀ j, j ∈ D → (opair i j ∈ E ↔ app π i ∈ app π j) := fun i hi j hj => by
    rw [hπ j hj]
    constructor
    · exact fun h => ⟨i, hi, h, rfl⟩
    · rintro ⟨k, hk, h, h4⟩; rwa [hinj i hi k hk h4]
  have hval : ∀ x, x ⊆ Vs omega → (∀ v, v ∈ Vs (omega : V) → v ∈ x → ∀ k, k ∈ D → opair v k ∈ p → app π k = v) →
      ∀ a, LdAt D (Vs omega) E p a x → app π a = x := fun x hx ih a ha => ext fun z => by
    rw [hπ a ha.1]
    constructor
    · rintro ⟨k, hk, h, rfl⟩
      obtain ⟨v, hv, hvx, h4⟩ := (ha.2 k hk).1 h
      rwa [ih v hv hvx k hk h4]
    · intro hz
      have hzω := hx z hz
      obtain ⟨k, hk, h4, -⟩ := h2 z hzω
      exact ⟨k, hk, (ha.2 k hk).2 ⟨z, hzω, hz, h4⟩, (ih z hzω hz k hk h4).symm⟩
  have hpv : ∀ u, u ∈ Vs (omega : V) → ∀ k, k ∈ D → opair u k ∈ p → app π k = u := fun u hu => by
    refine mem_induction (P := fun u => u ∈ Vs (omega : V) → ∀ k, k ∈ D → opair u k ∈ p → app π k = u)
      (by prove_def) (fun u ih hu k hk h => ?_) u hu
    obtain ⟨i, hi, h4, h5⟩ := h2 u hu
    obtain rfl := h3 u hu k hk i hi h h4
    exact hval u (isTrans_Vs isOrd_omega u hu) (fun v hv hvu => ih v hvu hv) k ⟨hk, h5⟩
  refine ⟨N, fun x hx z hz => ?_, fun φ a c hcω ha => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (hN x).1 hx
    obtain ⟨j, hj, -, rfl⟩ := (hπ i hi z).1 hz
    exact (hN _).2 ⟨j, hj, rfl⟩
  · have h4 : ∀ i, c i = app π (a i) := fun i =>
      (hval (c i) (hcω i) (fun v hv _ => hpv v hv) (a i) (ha i)).symm
    refine ⟨fun i => (hN _).2 ⟨a i, (ha i).1, h4 i⟩, (ldRE_iff (T := fun i x => i ∈ D ∧ x = app π i)
      (fun i hi => ⟨_, (hN _).2 ⟨i, hi, rfl⟩, hi, rfl⟩) (fun x hx => ?_) (fun i j x y hi hj => ?_)
      (fun i j x y hi hj => ?_) φ a c fun i => ⟨(ha i).1, h4 i⟩).1⟩
    · obtain ⟨i, hi, h⟩ := (hN x).1 hx; exact ⟨i, hi, hi, h⟩
    · obtain ⟨hi, rfl⟩ := hi
      obtain ⟨hj, rfl⟩ := hj
      exact ⟨congrArg _, hinj i hi j hj⟩
    · obtain ⟨hi, rfl⟩ := hi
      obtain ⟨hj, rfl⟩ := hj
      exact hmem i hi j hj

end Defs

/-! ### The code conditions are `Δ₀` -/

section Delta0

variable {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem ld_d0_code (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) :
    D0 fun A c => LdCode (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  have hl : ∀ {m : ℕ}, Vr fun (A : ZModel.{u}) (c : Fin (m + 1) → A) => c (Fin.last m) :=
    ⟨_, fun _ _ => rfl⟩
  refine .and (.ball h₁ (.ball h₁.init (.imp (.ball h₁.init.init (.iff
    (.opairMem h₃.init.init.init hl hl.init.init) (.opairMem h₃.init.init.init hl hl.init)))
      (.eq hl.init hl)))) (.and (.ball h₂ (.bex h₁.init (.and (.opairMem h₄.init.init hl.init hl)
        (.ball h₁.init.init (.iff (.opairMem h₃.init.init.init hl hl.init)
          (.bex h₂.init.init.init (.and (.mem hl hl.init.init.init)
            (.opairMem h₄.init.init.init.init hl hl.init)))))))) ?_)
  exact .ball h₂ (.ball h₁.init (.ball h₁.init.init (.imp (.opairMem h₄.init.init.init hl.init.init hl.init)
    (.imp (.opairMem h₄.init.init.init hl.init.init hl) (.eq hl.init hl)))))

theorem ld_d0_at (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) :
    D0 fun A c => LdAt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  have hl : ∀ {m : ℕ}, Vr fun (A : ZModel.{u}) (c : Fin (m + 1) → A) => c (Fin.last m) :=
    ⟨_, fun _ _ => rfl⟩
  exact .and (.mem h₅ h₁) (.ball h₁ (.iff (.opairMem h₃.init hl h₅.init)
    (.bex h₂.init (.and (.mem hl h₆.init.init) (.opairMem h₄.init.init hl hl.init)))))

theorem ld_d0_wf (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) :
    D0 fun A c => LdWf (f₁ A c) (f₂ A c) (f₃ A c) := by
  have hl : ∀ {m : ℕ}, Vr fun (A : ZModel.{u}) (c : Fin (m + 1) → A) => c (Fin.last m) :=
    ⟨_, fun _ _ => rfl⟩
  exact .imp (.bex h₁ (.mem hl h₃.init)) (.bex h₁ (.and (.mem hl h₃.init)
    (.ball h₁.init (.imp (.mem hl h₃.init.init) (.not (.opairMem h₂.init.init hl hl.init))))))

theorem ld_d0_rE : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) {m : ℕ}
    {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A},
    Vr f → Vr g → (∀ i, Vr (t i)) → D0 fun A c => LdRE (f A c) (g A c) φ fun i => t i A c
  | n, φ, m, f, g, t, hf, hg, ht => by
    have hv : ∀ {n m : ℕ} (s : L.Term (Empty ⊕ Fin n))
        {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A},
        (∀ i, Vr (t i)) → Vr fun A c => tv s fun i => t i A c := fun s t ht => by
      cases s with
      | var x =>
        cases x with
        | inl e => exact e.elim
        | inr i => exact ht i
      | func f _ => exact f.elim
    induction φ generalizing m with
    | falsum => exact ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩
    | equal s s' => exact .eq (hv s ht) (hv s' ht)
    | rel r ts =>
      cases r
      exact .opairMem hf (hv (ts 0) ht) (hv (ts 1) ht)
    | imp φ ψ ih₁ ih₂ => exact .imp (ih₁ _ _ _ _ hf hg ht) (ih₂ _ _ _ _ hf hg ht)
    | all φ ih =>
      refine .ball (P := fun A c x => LdRE (f A c) (g A c) φ (Fin.snoc (fun i => t i A c) x)) hg ?_
      refine (ih _ _ _ (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A)
        (fun i A c => t i A (Fin.init c)) fun A c => c (Fin.last m)) hf.init hg.init
        (Fin.lastCases (by simpa using ⟨Fin.last m, fun _ _ => rfl⟩)
          fun i => by simpa using (ht i).init)).congr fun A c =>
            iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end Delta0

/-! ### Definability over `V_{ω+1}` -/

section Definability

variable [IsZF V]

/-- A `Δ₀` relation is definable over a transitive set. -/
theorem ld_dp_setSub {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D0 P) {U : V} (hU : IsTrans U) :
    DP fun c : Fin n → setSub U => P ⟨V⟩ fun i => (c i : V) := by
  obtain ⟨φ, hφ, h⟩ := hP
  exact (DP.of_formula φ).congr fun c => (h ⟨V⟩ _).trans
    ((rIn_iff_of_delta0 hU hφ fun i => (c i).property).symm.trans (rIn_iff φ c))

/-- A binary relation that is definable with parameters over `(U, ∈)`, in the metatheory, satisfies the
formula `PDefRel`. -/
theorem pDefRel_of_dp {U W : V} (hW : W ⊆ prod U U)
    (h : DP fun c : Fin 2 → setSub U => opair (c 0 : V) (c 1) ∈ W) : PDefRel U W := by
  obtain ⟨m, φ, c, hφ⟩ := h.exists_formula
  refine ⟨hW, code φ, code_mem_Vs φ, sq fun i => (c i : V), sq_mem_FinSeq fun i => (c i).property,
    fun a ha b hb => ?_⟩
  let x : Fin 2 → setSub U := ![⟨a, ha⟩, ⟨b, hb⟩]
  have h1 : snoc (snoc (sq fun i => (c i : V)) a) b = sq fun i => ((Fin.append c x i : setSub U) : V) := by
    change _ = snoc (snoc (sq fun i : Fin m => ((Fin.append c x i.castSucc.castSucc : setSub U) : V))
      ((Fin.append c x (Fin.last m).castSucc : setSub U) : V))
      ((Fin.append c x (Fin.last (m + 1)) : setSub U) : V)
    have h2 : ∀ i : Fin m, (Fin.append c x i.castSucc.castSucc : setSub U) = c i := fun i =>
      Fin.append_left c x i
    have h3 : (Fin.append c x (Fin.last m).castSucc : setSub U) = ⟨a, ha⟩ := Fin.append_right c x 0
    have h4 : (Fin.append c x (Fin.last (m + 1)) : setSub U) = ⟨b, hb⟩ := Fin.append_right c x 1
    simp only [h2, h3, h4]
  rw [h1, sq_mem_Sat φ fun i => (Fin.append c x i).property, rIn_iff φ]
  exact hφ x

/-- **The coding of `Σ₁` relations.** A `Σ₁` relation of subsets of `V_ω` holds exactly if there is a code
`(D, E, p)` in `V_{ω+1}` of a transitive set in which a certain formula is true. -/
theorem ld_s1_iff_code {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : S1 P) :
    ∃ φ : L.BoundedFormula Empty n, ∀ (A : ZModel.{u}) [IsZFC A] (c : Fin n → A),
      (∀ i, c i ⊆ Vs omega) → (P A c ↔ ∃ D, D ∈ Vs (succ (omega : A)) ∧ ∃ E, E ∈ Vs (succ (omega : A)) ∧
        ∃ p, p ∈ Vs (succ (omega : A)) ∧ (D ⊆ omega ∧ LdCode D (Vs omega) E p) ∧
          (∀ B, B ∈ Vs (succ (omega : A)) → LdWf D E B) ∧
            ∃ a : Fin n → A, (∀ i, LdAt D (Vs omega) E p (a i) (c i)) ∧ LdRE E D φ a) := by
  obtain ⟨φ, -, -, h1, h2⟩ := hP.exists_rIn
  refine ⟨φ, fun A _ c hc => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := h2 A c h
    obtain ⟨α, hα, h3⟩ := exists_Vs_bound (Fin.snoc c (upair t (Vs omega)) : Fin (n + 1) → A)
    have hT := isTrans_Vs hα
    have h4 : upair t (Vs omega) ∈ Vs α := by simpa using h3 (Fin.last n)
    have h5 : ∀ i, c i ∈ Vs α := fun i => by simpa using h3 i.castSucc
    have h6 := ht (Vs α) hT h5 (hT _ h4 _ (by simp))
    obtain ⟨N, hN, hNc, hωN, hcN, h7⟩ := ld_countable_of_Vs_omega hT (hT _ (hT _ h4 _ (by simp))) c
      fun i => ⟨h5 i, hc i⟩
    obtain ⟨D, E, p, hD, hE, hp, h8, h9, h10⟩ := ld_exists_code hN hNc hωN
    exact ⟨D, mem_Vs_succ_omega.2 fun z hz => omega_subset_Vs z (hD z hz), E, mem_Vs_succ_omega.2 hE, p,
      mem_Vs_succ_omega.2 hp, ⟨hD, h8⟩, fun B _ => h9 B, h10 φ c (fun i => ⟨hcN i, hc i⟩) ((h7 φ).2 h6)⟩
  · rintro ⟨D, -, E, -, p, -, ⟨hD, h3⟩, h4, a, h5, h6⟩
    obtain ⟨N, hN, h7⟩ := ld_of_code hD h3 h4
    obtain ⟨h8, h9⟩ := h7 φ a c hc h5
    exact h1 A N c hN h8 (h9 h6)

end Definability

/-- A `Σ₁` relation of three subsets of `V_ω` is definable over `(V_{ω+1}, ∈)`. -/
theorem ld_dp_of_s1 [IsZFC V] {P : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hP : S1 P) :
    DP fun c : Fin 3 → setSub (Vs (succ (omega : V))) => P ⟨V⟩ fun i => (c i : V) := by
  obtain ⟨φ, hφ⟩ := ld_s1_iff_code hP
  have hU : IsTrans (Vs (succ (omega : V))) := isTrans_Vs isOrd_omega.succ
  have hω : ∀ {x : V}, x ⊆ Vs omega → x ∈ Vs (succ (omega : V)) := mem_Vs_succ_omega.2
  let U := setSub (Vs (succ (omega : V)))
  let o : U := ⟨omega, hω omega_subset_Vs⟩
  let w : U := ⟨Vs omega, hω fun _ h => h⟩
  -- the three `Δ₀` parts of the code conditions
  have h1 : DP fun c : Fin 5 → U => (c 0 : V) ⊆ (c 4 : V) ∧ LdCode (c 0 : V) (c 1) (c 2) (c 3) :=
    ld_dp_setSub (P := fun _ c => (∀ x, x ∈ c 0 → x ∈ c 4) ∧ LdCode (c 0) (c 1) (c 2) (c 3))
      (.and (.subset ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (ld_d0_code ⟨_, fun _ _ => rfl⟩
        ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) hU
  have h2 : DP fun c : Fin 3 → U => LdWf (c 0 : V) (c 1) (c 2) :=
    ld_dp_setSub (P := fun _ c => LdWf (c 0) (c 1) (c 2))
      (ld_d0_wf ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hU
  have h3 : DP fun c : Fin 6 → U => LdAt (c 0 : V) (c 1) (c 2) (c 3) (c 4) (c 5) :=
    ld_dp_setSub (P := fun _ c => LdAt (c 0) (c 1) (c 2) (c 3) (c 4) (c 5))
      (ld_d0_at ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
        ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hU
  have h4 : DP fun c : Fin 5 → U => LdRE (c 0 : V) (c 1) φ ![(c 2 : V), c 3, c 4] :=
    (ld_dp_setSub (P := fun _ c => LdRE (c 0) (c 1) φ fun i => c (Fin.natAdd 2 i))
      (ld_d0_rE φ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ fun i => ⟨_, fun _ _ => rfl⟩) hU).congr
        fun c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  have h1' : ∀ {m : ℕ} {f₀ f₁ f₂ f₃ f₄ : (Fin m → U) → U}, DT f₀ → DT f₁ → DT f₂ → DT f₃ → DT f₄ →
      DP fun c => (f₀ c : V) ⊆ (f₄ c : V) ∧ LdCode (f₀ c : V) (f₁ c) (f₂ c) (f₃ c) :=
    fun {m} {f₀ f₁ f₂ f₃ f₄} e₀ e₁ e₂ e₃ e₄ => h1.subst (t := ![f₀, f₁, f₂, f₃, f₄]) fun i => by
      fin_cases i <;> assumption
  have h2' : ∀ {m : ℕ} {f₀ f₁ f₂ : (Fin m → U) → U}, DT f₀ → DT f₁ → DT f₂ →
      DP fun c => LdWf (f₀ c : V) (f₁ c) (f₂ c) :=
    fun {m} {f₀ f₁ f₂} e₀ e₁ e₂ => h2.subst (t := ![f₀, f₁, f₂]) fun i => by fin_cases i <;> assumption
  have h3' : ∀ {m : ℕ} {f₀ f₁ f₂ f₃ f₄ f₅ : (Fin m → U) → U}, DT f₀ → DT f₁ → DT f₂ → DT f₃ → DT f₄ →
      DT f₅ → DP fun c => LdAt (f₀ c : V) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) :=
    fun {m} {f₀ f₁ f₂ f₃ f₄ f₅} e₀ e₁ e₂ e₃ e₄ e₅ =>
      h3.subst (t := ![f₀, f₁, f₂, f₃, f₄, f₅]) fun i => by fin_cases i <;> assumption
  have h4' : ∀ {m : ℕ} {f₀ f₁ f₂ f₃ f₄ : (Fin m → U) → U}, DT f₀ → DT f₁ → DT f₂ → DT f₃ → DT f₄ →
      DP fun c => LdRE (f₀ c : V) (f₁ c) φ ![(f₂ c : V), f₃ c, f₄ c] :=
    fun {m} {f₀ f₁ f₂ f₃ f₄} e₀ e₁ e₂ e₃ e₄ => h4.subst (t := ![f₀, f₁, f₂, f₃, f₄]) fun i => by
      fin_cases i <;> assumption
  have h5 : DP fun c : Fin 3 → U => ∃ D E p : U, ((D : V) ⊆ (o : V) ∧ LdCode (D : V) w E p) ∧
      (∀ B : U, LdWf (D : V) E B) ∧ ∃ a₀ a₁ a₂ : U, (LdAt (D : V) w E p a₀ (c 0) ∧
        LdAt (D : V) w E p a₁ (c 1) ∧ LdAt (D : V) w E p a₂ (c 2)) ∧
          LdRE (E : V) D φ ![(a₀ : V), a₁, a₂] := by
    refine .ex (.ex (.ex (.and (h1' (.var _) (.const w) (.var _) (.var _) (.const o)) (.and
      (.all (h2' (.var _) (.var _) (.var _))) (.ex (.ex (.ex (.and (.and
        (h3' (.var _) (.const w) (.var _) (.var _) (.var _) (.var _)) (.and
          (h3' (.var _) (.const w) (.var _) (.var _) (.var _) (.var _))
          (h3' (.var _) (.const w) (.var _) (.var _) (.var _) (.var _))))
            (h4' (.var _) (.var _) (.var _) (.var _) (.var _))))))))))
  refine h5.congr fun c => (hφ ⟨V⟩ _ fun i => mem_Vs_succ_omega.1 (c i).property).trans ⟨?_, ?_⟩
  · rintro ⟨D, hD, E, hE, p, hp, h6, h7, a, h8, h9⟩
    have ha : ∀ i, a i ∈ Vs (succ (omega : V)) := fun i => hU D hD _ (h8 i).1
    refine ⟨⟨D, hD⟩, ⟨E, hE⟩, ⟨p, hp⟩, h6, fun B => h7 B B.property, ⟨_, ha 0⟩, ⟨_, ha 1⟩, ⟨_, ha 2⟩,
      ⟨h8 0, h8 1, h8 2⟩, ?_⟩
    rwa [show (![(⟨a 0, ha 0⟩ : U), (⟨a 1, ha 1⟩ : U), (⟨a 2, ha 2⟩ : U)] : Fin 3 → V) = a from
      funext fun i => by fin_cases i <;> rfl]
  · rintro ⟨D, E, p, h6, h7, a₀, a₁, a₂, ⟨h8, h9, h10⟩, h11⟩
    refine ⟨D, D.property, E, E.property, p, p.property, h6, fun B hB => h7 ⟨B, hB⟩, _, fun i => ?_, h11⟩
    fin_cases i <;> assumption

end Woodin2019
