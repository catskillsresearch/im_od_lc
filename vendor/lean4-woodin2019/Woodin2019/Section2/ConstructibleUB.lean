module

public import Woodin2019.Section2.ForcedMembership
public import Woodin2019.Section2.HullFixedPair
public import Woodin2019.Section2.CountableTransfer
public import SetModel.UniversallyBaire.Semiscales
public import Woodin2019.Section4.SealingFromTowers

/-!
# Sets of reals of `L(A, ℝ)` are universally Baire

If there is a proper class of Woodin cardinals and `A` is universally Baire, then every set of reals of
`L(A, ℝ)` is universally Baire (`theorem2_4_1`).

* `ub_tr_notMem`: the main step, for a hull pair of countable submodels.
* `ub_exists_measLimit`, `ub_exists_seq`: measurable limits of measurable cardinals, and increasing
  sequences of Woodin cardinals.
* `UbTrees`: complementing trees for all posets in `V_l`.
* `ub_false`: the contradiction for parameters in a submodel `V_μ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

section Miss

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The filters `g` on `Col(ω, <κ)` such that the real of `τ` and `g` belongs to `B` and `g` contains no
condition of `O`, or conversely. -/
noncomputable def ubMis (κ τ B O : V) : V :=
  sep (spc (colP κ) (colR κ) τ) fun g => ¬ (rdn τ g ∈ B ↔ ∃ s, s ∈ g ∧ s ∈ O)

theorem mem_ubMis {κ τ B O g : V} : g ∈ ubMis κ τ B O ↔
    g ∈ spc (colP κ) (colR κ) τ ∧ ¬ (rdn τ g ∈ B ↔ ∃ s, s ∈ g ∧ s ∈ O) := mem_sep

@[defnu] theorem UT.ubMis {m : ℕ} {f₀ f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₀ : UT f₀)
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => ubMis (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold Woodin2019.ubMis spc IsFilt; prove_up

/-- If the preimage of `B` in the filters on `Col(ω, <κ)` does not have the property of Baire, then the
countable sets over which a filter of `ubMis` is generic form a stationary set. -/
theorem ub_isStat_ubMis {V : Type u} [L.Structure V] [IsZFC V] {κ τ B : V} (h : FailBP κ τ B) (O : V) :
    IsStat (genSet κ (ubMis κ τ B O)) ∧ sUnion (genSet κ (ubMis κ τ B O)) = Vs κ := by
  obtain ⟨hκ, -, hF⟩ := h
  let U₀ : V := sep (spc (colP κ) (colR κ) τ) fun g => ∃ s, s ∈ g ∧ s ∈ O
  have hU₀ : ∀ g, g ∈ U₀ ↔ g ∈ spc (colP κ) (colR κ) τ ∧ ∃ s, s ∈ g ∧ s ∈ O := fun g => mem_sep
  refine isStat_genSet hκ (τ := τ) (fun g hg => (mem_ubMis.1 hg).1) fun N' hN' => ?_
  by_contra hcon
  push Not at hcon
  refine hF ⟨U₀, N', mem_opn.2 ⟨fun g hg => ((hU₀ g).1 hg).1, fun g hg => ?_⟩, hN',
    fun g hg hgN => ?_⟩
  · obtain ⟨-, s, hs, hsO⟩ := (hU₀ g).1 hg
    exact ⟨s, hs, fun h hh hsh => (hU₀ h).2 ⟨hh, s, hsh, hsO⟩⟩
  · by_contra h1
    obtain ⟨k, hk, h2⟩ := hcon g (mem_ubMis.2 ⟨hg, fun h => h1 (h.trans
      ⟨fun h3 => (hU₀ g).2 ⟨hg, h3⟩, fun h3 => ((hU₀ g).1 h3).2⟩)⟩)
    exact hgN k hk h2

end Miss

section Hull

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] {i : EndEmb A N}
  {δ l : A} (P : HullPair i δ l) [Countable A]

/-- **The main step.** Let `X ⊆ Y` be a hull pair as in `ub_exists_phi`, and let `O` be the set of the
conditions of `Col(ω, <κ)` that force `UbPhi`. Then no filter for which `O` is wrong is generic over the
trace of `X` on `V_κ`. -/
theorem ub_tr_notMem (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n))
    (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) {κ Tr M E ζ c τ B m : P.X} (hκ : IsInacc κ)
    (hκl : κ ∈ P.lX) (hM : M ∈ (omega : P.X)) (hE : IsFn E M)
    (hTr : ∀ k, k ∈ M → ∀ (n : P.X) (hn : n ∈ (omega : P.X)),
      SetModel.IsCompl (towerQ (app P.δX n) (P.limX hn)) (app E k) (pfst (pfst (app Tr k)))
        (psnd (app Tr k)) (psnd (pfst (app Tr k))))
    (hB : B = ubVal (Rl P.X) E ζ c) (hc : c ∈ Vs (omega : P.X)) (hm : m ∈ (omega : P.X))
    (hζ : IsFn ζ m) (hfix : ∀ k, k ∈ m → P.cY (P.j (app ζ k)) = P.cX (app ζ k))
    {O : P.X} (hO : (O : A) = ubO ubPhF.{u} (ubNm (Tr : A) M ζ c τ κ l) l κ) :
    P.tr (Vs (κ : A)) ∉ genSet (κ : A) (ubMis (κ : A) τ B O) := fun h => by
  have hlX := P.isLim_lX
  have hVκ : Vs (κ : A) ∈ P.X :=
    UT.mem_sub (f := fun _ c => Vs (c 0)) (by prove_up) P.X ![(κ : A)] fun j => by
      fin_cases j; exact κ.property
  have hl : IsLim l := (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) (Sub.inc P.X)
    ![P.lX]).2 hlX
  have ht := P.tr_mem _ hVκ (Vs_mem_Vs hl (Sub.coe_mem.2 hκl))
  have hκll : κ ⊆ P.lX := hlX.1.1 κ hκl
  -- a filter in `Y`
  obtain ⟨-, -, g', hgT', hgen'⟩ := mem_genSet.1 h
  have hQ : UP.{u} fun _ (c : Fin 6 → _) =>
      c 5 ∈ ubMis (c 0) (c 1) (c 2) (c 3) ∧ CGen (colP (c 0)) (colR (c 0)) (c 4) (c 5) := by
    prove_up
  have hQ' : UP.{u} fun _ (c : Fin 5 → _) => ∃ g,
      g ∈ ubMis (c 0) (c 1) (c 2) (c 3) ∧ CGen (colP (c 0)) (colR (c 0)) (c 4) g := by
    prove_up
  let t : P.Y := ⟨_, ht⟩
  let κY : P.Y := ⟨κ, P.le κ.property⟩
  let τY : P.Y := ⟨τ, P.le τ.property⟩
  let BY : P.Y := ⟨B, P.le B.property⟩
  let OY : P.Y := ⟨O, P.le O.property⟩
  obtain ⟨g, hg⟩ := (UP.map_iff hQ' (Sub.inc P.Y) ![κY, τY, BY, OY, t]).1 ⟨g', hgT', hgen'⟩
  obtain ⟨hgT, hgen⟩ := (UP.map_iff hQ (Sub.inc P.Y) ![κY, τY, BY, OY, t, g]).2 hg
  replace hgT : (g : A) ∈ ubMis (κ : A) τ B O := hgT
  replace hgen : CGen (colP (κ : A)) (colR (κ : A)) (P.tr (Vs (κ : A))) g := hgen
  obtain ⟨hgs, hgn⟩ := mem_ubMis.1 hgT
  have hκA : IsInacc (κ : A) :=
    (UP.map_iff (P := fun _ c => IsInacc (c 0)) (by prove_up) (Sub.inc P.X) ![κ]).2 hκ
  have hgF := (mem_spc.1 hgs).1
  obtain ⟨H₀, hH₀⟩ := ub_exists_generic_of_cGen P hκ hgF hgen
  have key : ∀ q : P.X, q ∈ colP P.lX → q ∩ colS κ ∈ H₀ → ∃ H : Generic (levyCol P.lX), q ∈ H ∧
      (ubPhF.{u}.Realize Empty.elim (fun i => H.val (ubNm Tr M ζ c τ κ P.lX i)) ↔
        rdn (τ : A) g ∈ (B : A)) := fun q hq hqH => by
    obtain ⟨H, h1, h2⟩ := ub_exists_phi P hinc hs hκl hM hE hTr hB hc hm hζ hfix g.property hgs
      hH₀ hq hqH
    exact ⟨H, h1, (realize_ubPhF H).trans h2⟩
  -- the two sets of conditions
  let v := ubNm Tr M ζ c τ κ P.lX
  have hOX : ∀ s : P.X, (s : A) ∈ (O : A) ↔ s ∈ ubO ubPhF.{u} v P.lX κ := fun s => by
    rw [hO]
    exact UP.map_iff UP.mem_ubO (Sub.inc P.X) ![s, Tr, M, ζ, c, τ, κ, P.lX]
  have hOX' : ∀ s : P.X, (s : A) ∈ ubO' ubPhF.{u} (ubNm (Tr : A) M ζ c τ κ l) l κ ↔
      s ∈ ubO' ubPhF.{u} v P.lX κ := fun s =>
    UP.map_iff UP.mem_ubO' (Sub.inc P.X) ![s, Tr, M, ζ, c, τ, κ, P.lX]
  obtain ⟨t, htH, ht⟩ := H₀.meets' (D := fun s => s ∈ ubO ubPhF.{u} v P.lX κ ∨
    s ∈ ubO' ubPhF.{u} v P.lX κ) (by
      have h1 : DP fun c : Fin 1 → P.X => c 0 ∈ ubO ubPhF.{u} v P.lX κ := by prove_def
      have h2 : DP fun c : Fin 1 → P.X => c 0 ∈ ubO' ubPhF.{u} v P.lX κ := by prove_def
      exact h1.or h2) fun p hp => let ⟨s, h1, h2⟩ := ubO_dense hκll hp; ⟨s, h2, h1⟩
  have htg := (hH₀ t).1 htH
  rcases ht with ht | ht
  · obtain ⟨htκ, h6⟩ := mem_ubO.1 ht
    have h7 : t ∩ colS κ = t := SetModel.ext fun z =>
      ⟨fun hz => (mem_inter.1 hz).1, fun hz => mem_inter.2 ⟨hz, colP_subset htκ hz⟩⟩
    obtain ⟨H, htH', h8⟩ := key t h6.mem (h7.symm ▸ htH)
    exact hgn ⟨fun _ => ⟨t, htg, (hOX t).2 ht⟩, fun _ => h8.1 ((forces_iff.1 h6).2 H htH')⟩
  · obtain ⟨-, q, hq, h6, h8⟩ := mem_ubO'.1 ht
    obtain ⟨H, hqH, h7⟩ := key q hq (h6.symm ▸ htH)
    refine hgn ⟨fun h => ((BoundedFormula.realize_not.1 ((forces_iff.1 h8).2 H hqH)) (h7.2 h)).elim,
      fun ⟨s, hs, hsO⟩ => ?_⟩
    obtain ⟨r, -, h9, h10⟩ := hgF.2.2.2 _ _ hs htg
    rw [hO] at hsO
    exact (ubO_incompatible hκA.isLim.1 (hl.1.1 _ (Sub.coe_mem.2 hκl)) hsO ((hOX' t).2 ht)
      ⟨r, h9, h10⟩).elim

end Hull

/-! ### The cardinals -/

section Cardinals

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- If there are arbitrarily large Woodin cardinals, then there are arbitrarily large measurable
cardinals that are limits of measurable cardinals. -/
theorem ub_exists_measLimit (hW : ManyWoodin V) {α : V} (hα : IsOrd α) :
    ∃ θ : V, α ∈ θ ∧ (∃ D, UbMeas θ D) ∧ ∀ ξ, ξ ∈ θ → ∃ ν, (∃ D, UbMeas ν D) ∧ ν ∈ θ ∧ ξ ∈ ν := by
  obtain ⟨δ, hαδ, hδ⟩ := hW α hα
  have hδl := hδ.1.isLim
  let A : V := sep δ fun ν => ∃ D, UbMeas ν D
  have hA : ∀ ν, ν ∈ A ↔ ν ∈ δ ∧ ∃ D, UbMeas ν D := fun ν => mem_sep
  obtain ⟨κ, hκδ, hακ, h⟩ := hδ.hasStrongEmb.2 A α hαδ
  obtain ⟨μ, N, j, h⟩ := h (succ κ) (hδl.2.2 κ hκδ)
  have hκ : UbMeas κ (der j κ κ) := ⟨h.isInacc, h.isModMeas⟩
  refine ⟨κ, hακ, ⟨_, hκ⟩, fun ξ hξ => ?_⟩
  by_contra hcon
  push Not at hcon
  have hκO := h.lim.1
  have h1 : κ ∈ A ∩ Vs (succ κ) := mem_inter.2 ⟨(hA κ).2 ⟨hκδ, _, hκ⟩,
    (mem_Vs hκO.succ).2 (by rw [rk_ord hκO]; exact mem_succ.2 (.inr rfl))⟩
  rw [← h.agree] at h1
  have hsξ := h.lim.2.2 ξ hξ
  have h2 : A ∩ Vs κ ⊆ succ ξ := fun ν hν => by
    obtain ⟨h3, h4⟩ := mem_inter.1 hν
    obtain ⟨h5, D, h6⟩ := (hA ν).1 h3
    have h7 := hδl.1.mem h5
    have h8 : ν ∈ κ := by have h := (mem_Vs hκO).1 h4; rwa [rk_ord h7] at h
    rcases (hκO.mem hξ).mem_or_subset h7 with h9 | h9
    · exact (hcon ν ⟨D, h6⟩ h8 h9).elim
    · exact (h7.mem_succ_iff (hκO.mem hξ)).2 h9
  have := h.isZT
  have h3 := (h.emb.subset_iff h.isTrans_Vs h.trans (h.mem_of_subset fun x hx => (mem_inter.1 hx).2)
    (h.mem_of_mem (ord_mem_Vs h.lim hsξ))).2 h2 κ (mem_inter.1 h1).1
  rw [h.crit.1 _ hsξ] at h3
  exact mem_irrefl κ (hκO.trans h3 hsξ)

/-- If there are arbitrarily large Woodin cardinals, then there is an increasing sequence of length `ω`
of Woodin cardinals above a given ordinal. -/
theorem ub_exists_seq (hW : ManyWoodin V) {α : V} (hα : IsOrd α) :
    ∃ δ, α ∈ app δ ∅ ∧ (∀ n, n ∈ (omega : V) → IsWoodin (app δ n)) ∧
      ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n) := by
  have hs : ∀ r : V, IsOrd r → IsOrd (lst fun δ => r ∈ δ ∧ IsWoodin δ) ∧
      r ∈ (lst fun δ => r ∈ δ ∧ IsWoodin δ) ∧ IsWoodin (lst fun δ => r ∈ δ ∧ IsWoodin δ) :=
    fun r hr => by
    obtain ⟨δ, h1, h2⟩ := hW r hr
    obtain ⟨h3, ⟨h4, h5⟩, -⟩ := lst_spec h2.1.isLim.1 (P := fun δ => r ∈ δ ∧ IsWoodin δ) ⟨h1, h2⟩
    exact ⟨h3, h4, h5⟩
  have hd : DT fun c : Fin 2 → V => lst fun δ => c 1 ∈ δ ∧ IsWoodin δ := by prove_def
  obtain ⟨f, -, h0, h1⟩ := exists_rec_omega (SetModel.lst fun δ => α ∈ δ ∧ IsWoodin δ)
    (T := fun _ r => lst fun δ => r ∈ δ ∧ IsWoodin δ) hd
  have h2 : ∀ n, n ∈ (omega : V) → IsWoodin (app f n) := fun n hn =>
    omega_induction (P := fun n => IsWoodin (app f n)) (by prove_def)
      (by rw [h0]; exact (hs α hα).2.2)
      (fun k hk ih => by rw [h1 k hk]; exact (hs _ ih.1.isLim.1).2.2) hn
  exact ⟨f, h0 ▸ (hs α hα).2.1, h2, fun n hn => by
    rw [h1 n hn]; exact (hs _ (h2 n hn).1.isLim.1).2.1⟩

end Cardinals

/-! ### Trees for the posets below a limit ordinal -/

section Trees

/-- The trees `S₀` and `S₁` on `ω × α` project to `B` and to its complement, and to complements of each
other in all extensions by posets in `V_l`. -/
def UbTrees {V : Type u} [L.Structure V] [IsZF V] (l B S₀ S₁ α : V) : Prop :=
  (IsOrd α ∧ IsTreeOn S₀ α ∧ IsTreeOn S₁ α ∧ proj S₀ α = B ∧ proj S₁ α = Rl V \ B) ∧
    CmBelow l S₀ S₁ α

@[defnu] theorem UP.ubTrees {m : ℕ} {f₀ f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin m → A) → A}
    (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => UbTrees (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold Woodin2019.UbTrees CmBelow; prove_up

@[defn] theorem DP.ubTrees {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
    {f₀ f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DP fun c => UbTrees (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) :=
  ((UP.ubTrees (m := 5) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).dp ⟨V⟩).subst
    (t := ![f₀, f₁, f₂, f₃, f₄]) fun i => by fin_cases i <;> assumption

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A]

theorem UbTrees.isCompl [Countable A] {l B S₀ S₁ α : A} (h : UbTrees l B S₀ S₁ α)
    {ℙ : ForcingNotion A} (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l) : SetModel.IsCompl ℙ B S₀ S₁ α :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, cmBelow_iff.1 h.2 ℙ hP hR⟩

/-- A model that is closed under subsets satisfies `UbTrees` if the universe does. -/
theorem UbTrees.of_full [IsZF V] [Countable A] [Countable V] {e : EndEmb A V} (he : e.Full)
    {l B S₀ S₁ α : A} (hl : IsOrd l) (h : UbTrees (e l) (e B) (e S₀) (e S₁) (e α)) :
    UbTrees l B S₀ S₁ α := by
  obtain ⟨⟨hα, hS₀, hS₁, hB, hB'⟩, hC⟩ := h
  have hαA := e.isOrd_iff.1 hα
  have hS₀A := e.isTreeOn_iff.1 hS₀
  have hS₁A := e.isTreeOn_iff.1 hS₁
  have hVl : ∀ {x}, x ∈ Vs l ↔ e x ∈ Vs (e l) := fun {x} => by rw [← he.map_Vs hl, e.mem_iff]
  refine ⟨⟨hαA, hS₀A, hS₁A, SetModel.ext fun x => ?_, SetModel.ext fun x => ?_⟩,
    cmBelow_iff.2 fun ℙ hP hR G => ?_⟩
  · rw [← he.mem_proj_iff, hB, e.mem_iff]
  · rw [← he.mem_proj_iff, hB', ← he.map_Rl, mem_sdiff, mem_sdiff, e.mem_iff, e.mem_iff]
  · obtain ⟨K, E, hE⟩ := G.exists_push he
    have h1 := cmBelow_iff.1 hC (e.mapF ℙ) (hVl.1 hP) (hVl.1 hR) K
    rw [← hE, ← hE, ← hE] at h1
    exact E.compl_proj (G.chkEmb.isOrd_iff.2 hαA) (G.chkEmb.isTreeOn hS₀A)
      (G.chkEmb.isTreeOn hS₁A) h1

/-- Every universally Baire set has trees for the posets below an ordinal. -/
theorem ub_exists_trees [IsZFC V] [Countable V] (hW : ManyWoodin V) {B l : V} (hB : IsUB B)
    (hl : IsOrd l) : ∃ S₀ S₁ α, UbTrees l B S₀ S₁ α := by
  obtain ⟨δ, hlδ, hδ⟩ := hW l hl
  obtain ⟨S₀, S₁, α, h⟩ := hB.exists_isCompl (levyCol δ)
  refine ⟨S₀, S₁, α, ⟨h.isOrd, h.tree₀, h.tree₁, h.proj₀, h.proj₁⟩, cmBelow_iff.2 fun ℙ hP _ =>
    (h.of_levyCol hW hδ.1.isLim.1 ?_).generic⟩
  exact hδ.1.sizeLt_of_mem (Vs_mono hl hδ.1.isLim.1 (hδ.1.isLim.1.1 _ hlδ) _ hP)

end Trees

/-! ### Finite sequences -/

section Finite

variable {V : Type u} [L.Structure V] [IsZF V]

/-- A finite set is the range of a finite sequence with a given first value, up to this value. -/
theorem ub_exists_enum {X s : V} (hs : s ∈ fins X) (x₀ : V) : ∃ n f, n ∈ (omega : V) ∧ IsFn f n ∧
    ∅ ∈ n ∧ app f ∅ = x₀ ∧ (∀ i, i ∈ n → app f i ∈ s ∨ app f i = x₀) ∧
      ∀ x, x ∈ s → ∃ i, i ∈ n ∧ app f i = x := by
  classical
  refine fins_induction (P := fun s => ∃ n f, n ∈ (omega : V) ∧ IsFn f n ∧
    ∅ ∈ n ∧ app f ∅ = x₀ ∧ (∀ i, i ∈ n → app f i ∈ s ∨ app f i = x₀) ∧
      ∀ x, x ∈ s → ∃ i, i ∈ n ∧ app f i = x) ?_ (fun t x _ _ ih => ?_) hs
  · have h0 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
    exact ⟨succ ∅, lam (succ ∅) fun _ => x₀, succ_mem_omega empty_mem_omega, isFn_lam _, h0,
      app_lam h0, fun i hi => .inr (app_lam hi), fun x hx => (notMem_empty x hx).elim⟩
  · obtain ⟨n, f, hn, hf, h0, h1, h2, h3⟩ := ih
    refine ⟨succ n, lam (succ n) fun i => if i ∈ n then app f i else x, succ_mem_omega hn,
      isFn_lam _, mem_succ.2 (.inl h0), ?_, fun i hi => ?_, fun y hy => ?_⟩
    · rw [app_lam (mem_succ.2 (.inl h0)), ite_eq_left h0, h1]
    · rw [app_lam hi]
      split_ifs with h
      · exact (h2 i h).imp_left fun h => mem_union.2 (.inl h)
      · exact .inl (mem_union.2 (.inr (by simp)))
    · rcases mem_union.1 hy with hy | hy
      · obtain ⟨i, hi, rfl⟩ := h3 y hy
        exact ⟨i, mem_succ.2 (.inl hi), by rw [app_lam (mem_succ.2 (.inl hi)), ite_eq_left hi]⟩
      · obtain rfl : y = x := by simpa using hy
        exact ⟨n, mem_succ.2 (.inr rfl), by
          rw [app_lam (mem_succ.2 (.inr rfl)), ite_eq_right (mem_irrefl n)]⟩

end Finite

/-! ### Absoluteness for submodels closed under subsets -/

section Absolute

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V]

theorem ub_cGen_iff (e : EndEmb A V) {P R c g : A} :
    CGen (e P) (e R) (e c) (e g) ↔ CGen P R c g := by
  have h : ∀ q d : A, (∃ r, Le (e P) (e R) r (e q) ∧ Le (e P) (e R) r (e d)) ↔
      ∃ r, Le P R r q ∧ Le P R r d := fun q d => by
    constructor
    · rintro ⟨r, h1, h2⟩
      obtain ⟨r, -, rfl⟩ := e.mem_map.1 h1.1
      exact ⟨r, e.le_iff.1 h1, e.le_iff.1 h2⟩
    · rintro ⟨r, h1, h2⟩
      exact ⟨e r, e.le_iff.2 h1, e.le_iff.2 h2⟩
  unfold CGen
  simp only [e.forall_mem, e.exists_mem, e.mem_iff, e.subset_iff, h]

theorem ub_map_ubMis {e : EndEmb A V} (he : e.Full) (κ τ B O : A) :
    e (ubMis κ τ B O) = ubMis (e κ) (e τ) (e B) (e O) := by
  rw [ubMis, e.map_sep (P' := fun g => ¬ (rdn (e τ) g ∈ e B ↔ ∃ s, s ∈ g ∧ s ∈ e O)) fun g _ => by
    simp only [← e.map_rdn, e.mem_iff, e.exists_mem], he.map_spc, e.map_colP, e.map_colR, ubMis]

theorem ub_map_genSet {e : EndEmb A V} (he : e.Full) {κ T : A} (hκ : IsOrd κ) :
    e (genSet κ T) = genSet (e κ) (e T) := by
  rw [genSet, e.map_sep (P' := fun c => c ≼ᶜ omega ∧
    ∃ g, g ∈ e T ∧ CGen (colP (e κ)) (colR (e κ)) c g) fun c _ => by
      rw [← e.map_omega, he.leC_iff, e.exists_mem]
      simp only [← e.map_colP, ← e.map_colR, ub_cGen_iff], he.map_power, he.map_Vs hκ, genSet]

/-- The components of an ordered pair in an elementary submodel belong to it. -/
theorem ub_mem_of_opair {X : L.ElementarySubstructure A} {a b : A} (h : opair a b ∈ X) :
    a ∈ X ∧ b ∈ X := by
  have h1 := UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) X ![opair a b] fun j => by
    fin_cases j; exact h
  have h2 := UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) X ![opair a b] fun j => by
    fin_cases j; exact h
  simp only [Matrix.cons_val, pfst_opair, psnd_opair] at h1 h2
  exact ⟨h1, h2⟩

end Absolute

/-! ### The theorem -/

/-- The contradiction in the proof of Theorem 2.4(1), for parameters in a submodel `V_μ`. The countable
sets over which a filter with a wrong value of `ubO` is generic form a condition of the first tower,
and the hull pair of `ub_exists_hullPair` below this condition contradicts `ub_tr_notMem`. -/
theorem ub_false {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {μ : V} (hμ : IsInacc μ)
    [IsZFC (setSub (Vs μ))] {δ l κ τ B E ζ Tr M m c : setSub (Vs μ)}
    (hF : FailBP (κ : V) τ B) (hκδ : (κ : V) ∈ app (δ : V) ∅)
    (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app (δ : V) n))
    (hinc : ∀ n, n ∈ (omega : V) → app (δ : V) n ∈ app (δ : V) (succ n))
    (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app (δ : V) n)
    (hM : (M : V) ∈ (omega : V)) (hE : IsFn (E : V) M)
    (hTr : ∀ k, k ∈ (M : V) → UbTrees (l : V) (app (E : V) k) (pfst (pfst (app (Tr : V) k)))
      (psnd (app (Tr : V) k)) (psnd (pfst (app (Tr : V) k))))
    (hB : (B : V) = ubVal (Rl V) E ζ c) (hc : (c : V) ∈ Vs (omega : V))
    (hm : (m : V) ∈ (omega : V)) (hζ : IsFn (ζ : V) m)
    (hζD : ∀ k, k ∈ (m : V) → (l : V) ∈ app (ζ : V) k ∧ ∃ D, UbMeas (app (ζ : V) k) D) : False := by
  have hμl := hμ.isLim
  have : Countable (setSub (Vs μ)) := inferInstanceAs (Countable {x // x ∈ setSub (Vs μ)})
  let e := setEmb (isTrans_Vs hμl.1)
  have he : e.Full := full_setEmb_Vs hμl
  have hee : ∀ x : setSub (Vs μ), e x = (x : V) := fun _ => rfl
  have h0 := empty_mem_omega (V := V)
  have hκ := hF.1
  have hκA : IsInacc κ := he.isInacc_iff.1 hκ
  have hlim : ∀ n, n ∈ (omega : V) → IsLim (app (δ : V) n) := fun n hn => (hδ n hn).1.isLim
  have hl : IsLim (l : V) := isLim_of_sup hlim hinc hsup
  have hlA : IsLim l := e.isLim_iff.1 hl
  have hκl : κ ∈ l := e.mem_iff.1 ((hsup κ).2 ⟨_, h0, hκδ⟩)
  -- the condition of the first tower
  let O := ubO ubPhF.{u} (ubNm Tr M ζ c τ κ l) l κ
  let b := genSet κ (ubMis κ τ B O)
  have hb : (b : V) = genSet (κ : V) (ubMis (κ : V) τ B O) := by
    have h1 := ub_map_genSet he (T := ubMis κ τ B O) hκA.isLim.1
    rwa [ub_map_ubMis he] at h1
  obtain ⟨hst, hsU⟩ := ub_isStat_ubMis hF (O : V)
  have hδ0 := hlim _ h0
  have hbQ : (b : V) ∈ condQ (app (δ : V) ∅) := by
    rw [hb]
    exact mem_condQ.2 ⟨isTrans_mem_Vs hδ0 (fun x hx => mem_power.2 (mem_genSet.1 hx).1)
      (power_mem_Vs hδ0 (Vs_mem_Vs hδ0 hκδ)), hst, fun x hx => (mem_genSet.1 hx).2.1⟩
  obtain ⟨P, ⟨-, hcX, hζX, htr⟩, hfix⟩ := ub_exists_hullPair hμ (δ := δ) (l := l) (b := b)
    (c₀ := opair κ (opair τ (opair B (opair E (opair Tr (opair M (opair m (opair c O))))))))
    (f := ζ) hδ hinc hsup hbQ hm hζD
  have hbU : sUnion b = Vs κ := e.inj (by
    rw [e.map_sUnion, he.map_Vs hκA.isLim.1, hee b, hb]; exact hsU)
  rw [hbU] at htr
  obtain ⟨hκX, h⟩ := ub_mem_of_opair hcX
  obtain ⟨hτX, h⟩ := ub_mem_of_opair h
  obtain ⟨hBX, h⟩ := ub_mem_of_opair h
  obtain ⟨hEX, h⟩ := ub_mem_of_opair h
  obtain ⟨hTX, h⟩ := ub_mem_of_opair h
  obtain ⟨hMX, h⟩ := ub_mem_of_opair h
  obtain ⟨hmX, h⟩ := ub_mem_of_opair h
  obtain ⟨hcX, hOX⟩ := ub_mem_of_opair h
  have hinc' : ∀ n, n ∈ (omega : setSub (Vs μ)) → app δ n ∈ app δ (succ n) := fun n hn =>
    e.mem_iff.1 (by rw [e.map_app, e.map_app, e.map_succ]; exact hinc _ (e.mem_omega_iff.2 hn))
  have hs' : ∀ α, α ∈ l → SizeLt (Vs α) l := fun α hα => he.sizeLt_iff.1 (by
    rw [he.map_Vs (hlA.1.mem hα)]
    obtain ⟨n, hn, h1⟩ := (hsup _).1 (e.mem_iff.2 hα)
    obtain ⟨γ, hγ, h2⟩ := (hδ n hn).1.sizeLt_Vs h1
    exact ⟨γ, (hsup γ).2 ⟨n, hn, hγ⟩, h2⟩)
  have hTr' : ∀ k, k ∈ M → UbTrees l (app E k) (pfst (pfst (app Tr k))) (psnd (app Tr k))
      (psnd (pfst (app Tr k))) := fun k hk => .of_full he hlA.1 (by
    rw [e.map_app, e.map_pfst, e.map_pfst, e.map_psnd, e.map_psnd, e.map_pfst, e.map_app]
    exact hTr _ (e.mem_iff.2 hk))
  have hTrX := (UP.map_iff (P := fun _ c => ∀ k, k ∈ c 0 → UbTrees (c 1) (app (c 2) k)
    (pfst (pfst (app (c 3) k))) (psnd (app (c 3) k)) (psnd (pfst (app (c 3) k)))) (by prove_up)
    (Sub.inc P.X) ![⟨M, hMX⟩, P.lX, ⟨E, hEX⟩, ⟨Tr, hTX⟩]).1 hTr'
  refine ub_tr_notMem P hinc' hs' (κ := ⟨κ, hκX⟩) (Tr := ⟨Tr, hTX⟩) (M := ⟨M, hMX⟩)
    (E := ⟨E, hEX⟩) (ζ := ⟨ζ, hζX⟩) (c := ⟨c, hcX⟩) (τ := ⟨τ, hτX⟩) (B := ⟨B, hBX⟩)
    (m := ⟨m, hmX⟩) (O := ⟨O, hOX⟩) ?_ (Sub.coe_mem.1 hκl) ?_ ?_ (fun k hk n hn => ?_) ?_ ?_ ?_ ?_
    (fun k hk => ?_) rfl htr
  · exact (UP.map_iff (P := fun _ c => IsInacc (c 0)) (by prove_up) (Sub.inc P.X) ![⟨κ, hκX⟩]).1 hκA
  · exact (UP.map_iff (P := fun _ c => c 0 ∈ omega) (by prove_up) (Sub.inc P.X) ![⟨M, hMX⟩]).1
      (e.mem_omega_iff.1 hM)
  · exact (UP.map_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) (Sub.inc P.X)
      ![⟨E, hEX⟩, ⟨M, hMX⟩]).1 (e.isFn_iff.1 hE)
  · exact (hTrX k hk).isCompl (P.towerQ_mem hinc' hn).1 (P.towerQ_mem hinc' hn).2
  · refine (UP.map_iff (P := fun A c => c 0 = ubVal (Rl A) (c 1) (c 2) (c 3)) (by prove_up)
      (Sub.inc P.X) ![⟨B, hBX⟩, ⟨E, hEX⟩, ⟨ζ, hζX⟩, ⟨c, hcX⟩]).1 ?_
    exact e.inj (by rw [map_ubVal, he.map_Rl]; exact hB)
  · refine (UP.map_iff (P := fun _ c => c 0 ∈ Vs omega) (by prove_up)
      (Sub.inc P.X) ![⟨c, hcX⟩]).1 (e.mem_iff.1 ?_)
    rw [he.map_Vs isOrd_omega, e.map_omega]; exact hc
  · exact (UP.map_iff (P := fun _ c => c 0 ∈ omega) (by prove_up) (Sub.inc P.X) ![⟨m, hmX⟩]).1
      (e.mem_omega_iff.1 hm)
  · exact (UP.map_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) (Sub.inc P.X)
      ![⟨ζ, hζX⟩, ⟨m, hmX⟩]).1 (e.isFn_iff.1 hζ)
  · refine (hfix _ ⟨((k : setSub (Vs μ)) : V), ?_, ?_⟩).symm
    · exact e.mem_iff.2 (Sub.coe_mem.2 hk)
    · have h1 : ((app (⟨ζ, hζX⟩ : P.X) k : P.X) : setSub (Vs μ)) = app ζ k :=
        UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![⟨ζ, hζX⟩, k]
      rw [h1]; exact e.map_app _ _

/-- **Theorem 2.4(1) for countable models.** -/
theorem ub_isUB_of_inL {V : Type u} [L.Structure V] [IsZFC V] [Countable V] (hW : ManyWoodin V)
    {A B : V} (hA : IsUB A) (hBR : B ⊆ Rl V) (hB : InL (opair A (Rl V)) B) : IsUB B := by
  by_contra hBU
  have hcb := isCodeBase_ubGam hA.1
  -- a level of the hierarchy over the base of the codes
  have hB' : InL (opair (Rl V) (ubGam (Rl V) A)) B :=
    InL.trans (InL.opair_mem ((inL_right _ _).mem (mem_ubGam.2 (.inl rfl))) (inL_left _ _)) hB
  obtain ⟨β, hβ, hBβ⟩ := hB'
  obtain ⟨κ, τ, hF⟩ := exists_failBP hW hBR hBU
  have hκ := hF.1
  -- the Woodin cardinals
  obtain ⟨δ, hκδ, hδW, hinc⟩ := ub_exists_seq hW hκ.isLim.1
  have hδS : ∀ n, n ∈ (omega : V) → HasStrongEmb (app δ n) := fun n hn => (hδW n hn).hasStrongEmb
  have hδl : ∀ n, n ∈ (omega : V) → IsLim (app δ n) := fun n hn => (hδW n hn).1.isLim
  obtain ⟨l, hsup⟩ : ∃ l : V, ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n :=
    ⟨bigU omega fun n => app δ n, fun ξ => mem_bigU⟩
  have hl : IsLim l := isLim_of_sup hδl hinc hsup
  have h0 := empty_mem_omega (V := V)
  have hκl : κ ∈ l := (hsup κ).2 ⟨_, h0, hκδ⟩
  -- the code of the set
  obtain ⟨θ, hθ, ⟨Dθ, hDθ⟩, hθu⟩ := ub_exists_measLimit hW (hl.1.union hβ).succ
  have hθo := hDθ.1.isLim.1
  have hlθ : l ∈ θ := hl.1.mem_of_subset_of_mem hθo
    (fun z hz => mem_succ.2 (.inl (mem_union.2 (.inl hz)))) hθ
  have hβθ : β ∈ θ := hβ.mem_of_subset_of_mem hθo
    (fun z hz => mem_succ.2 (.inl (mem_union.2 (.inr hz)))) hθ
  let D : V := sep (succ θ) fun ν => l ∈ ν ∧ ∃ D, UbMeas ν D
  have hD : ∀ ν, ν ∈ D ↔ ν ∈ succ θ ∧ l ∈ ν ∧ ∃ D, UbMeas ν D := fun ν => mem_sep
  have hθD : θ ∈ D := (hD θ).2 ⟨mem_succ.2 (.inr rfl), hlθ, _, hDθ⟩
  obtain ⟨a, ha, b, hb, hab⟩ := ub_coded_of_mem hA.1 hDθ.1 hθD (fun ξ hξ => by
    obtain ⟨ν, hν, hνθ, h1⟩ := hθu _ (hθo.union_mem hξ hlθ)
    have hνo := hθo.mem hνθ
    exact ⟨ν, (hD ν).2 ⟨mem_succ.2 (.inl hνθ), hl.1.mem_of_subset_of_mem hνo
      (fun z hz => mem_union.2 (.inr hz)) h1, hν⟩, hνθ, (hθo.mem hξ).mem_of_subset_of_mem hνo
      (fun z hz => mem_union.2 (.inl hz)) h1⟩) hβθ hBβ hBR
  obtain ⟨M, E, hM, hE, h0M, hE0, hEa, haE⟩ := ub_exists_enum ha A
  obtain ⟨m, ζ, hm, hζ, h0m, hζ0, hζb, hbζ⟩ := ub_exists_enum hb θ
  obtain ⟨c, hc, hBc⟩ := hab E ζ
    (fun B hB => let ⟨i, hi, h⟩ := haE B hB; ⟨i, isOrd_omega.trans hi hM, h⟩)
    fun ξ hξ => let ⟨i, hi, h⟩ := hbζ ξ hξ; ⟨i, isOrd_omega.trans hi hm, h⟩
  have hζD : ∀ k, k ∈ m → l ∈ app ζ k ∧ ∃ D, UbMeas (app ζ k) D := fun k hk => by
    have h1 : app ζ k ∈ D := (hζb k hk).elim (fun h => fins_subset hb _ h) (· ▸ hθD)
    exact ((hD _).1 h1).2
  have hEU : ∀ k, k ∈ M → IsUB (app E k) := fun k hk => by
    have h1 : app E k ∈ ubGam (Rl V) A := (hEa k hk).elim (fun h => fins_subset ha _ h)
      (· ▸ mem_ubGam.2 (.inl rfl))
    rcases mem_ubGam.1 h1 with h | h | ⟨x, hx, h⟩
    · rwa [h]
    · rw [h]; exact mem_uBs.1 Seal.isCodeBase_uBs.univ
    · rw [h]; exact mem_uBs.1 (Seal.isCodeBase_uBs.sing x hx)
  -- the trees
  obtain ⟨Tr, -, hTr⟩ := exists_fn (R := fun k t => UbTrees l (app E k) (pfst (pfst t)) (psnd t)
    (psnd (pfst t))) M fun k hk => by
      obtain ⟨S₀, S₁, α, h⟩ := ub_exists_trees hW (hEU k hk) hl.1
      exact ⟨opair (opair S₀ α) S₁, by simpa using h⟩
  -- the submodel `V_μ`
  obtain ⟨μ, hμo, hμ⟩ := hW (rk (opair δ (opair l (opair κ (opair τ (opair B (opair E (opair ζ
    (opair Tr (opair M (opair m c))))))))))) (isOrd_rk _)
  have hμl := hμ.1.isLim
  have hT := isTrans_Vs hμl.1
  have : IsZFC (setSub (Vs μ)) := hμ.1.isZFC_Vs
  have : Countable (setSub (Vs μ)) := inferInstanceAs (Countable {x // x ∈ setSub (Vs μ)})
  let e := setEmb hT
  have he : e.Full := full_setEmb_Vs hμl
  have hx : ∀ {a b : V}, opair a b ∈ Vs μ → ∃ y : setSub (Vs μ), e y = a ∧ b ∈ Vs μ :=
    fun {a b} h => by
    obtain ⟨y, z, -, h1, h2⟩ := e.opair_eq (x := ⟨_, h⟩) (a := a) (b := b) rfl
    exact ⟨y, h1.symm, h2 ▸ z.property⟩
  have t0 := (mem_Vs hμl.1).2 hμo
  obtain ⟨δ, rfl, t1⟩ := hx t0
  obtain ⟨l, rfl, t2⟩ := hx t1
  obtain ⟨κ, rfl, t3⟩ := hx t2
  obtain ⟨τ, rfl, t4⟩ := hx t3
  obtain ⟨B, rfl, t5⟩ := hx t4
  obtain ⟨E, rfl, t6⟩ := hx t5
  obtain ⟨ζ, rfl, t7⟩ := hx t6
  obtain ⟨Tr, rfl, t8⟩ := hx t7
  obtain ⟨M, rfl, t9⟩ := hx t8
  obtain ⟨m, rfl, t10⟩ := hx t9
  obtain ⟨c, rfl⟩ : ∃ x, e x = c := ⟨⟨c, t10⟩, rfl⟩
  exact ub_false hμ.1 hF hκδ hδS hinc hsup hM hE hTr
    (by rw [← hE0] at hBc; exact hBc.symm) hc hm hζ hζD

/-- **Theorem 2.4(1)** (`thm:2.4(1)`). Suppose that there is a proper class of Woodin cardinals and that
`A ⊆ ω^ω` is universally Baire. Then every `B ∈ P(ω^ω) ∩ L(A, ω^ω)` is universally Baire.

The notes give no proof. The argument is a hull argument with countable stationary towers. Suppose that
`B` is a counterexample. By the coding of the levels of `L(A, ℝ)`, the set `B` is the value of a code at
finitely many universally Baire sets and finitely many measurable cardinals above the supremum `l` of an
increasing sequence of Woodin cardinals. A name `τ` for a real in the extensions by `Col(ω, <κ)`, for
some inaccessible `κ` below the first of these Woodin cardinals, witnesses that `B` is not universally
Baire. The set `O` of the conditions that force the real of `τ` into the reinterpretation of `B` in the
symmetric extension by `Col(ω, <l)` is wrong at the filters of a stationary set. A pair of countable
submodels `X ⊆ Y` that captures the predense sets of the countable towers below `l`, does not move the
measurable cardinals and starts in this stationary set gives a contradiction: the reals of `Y` are the
reals of a symmetric extension of the collapse of `X`. -/
theorem theorem2_4_1 {V : Type u} [L.Structure V] [IsZFC V] (hW : ManyWoodin V) {A : V} (hA : IsUB A)
    {B : V} (hB : B ⊆ Rl V) (h : InL (opair A (Rl V)) B) : IsUB B := by
  refine ub_transfer (P := fun A c => ManyWoodin A → IsUB (c 0) → c 1 ⊆ Rl A →
    InL (opair (c 0) (Rl A)) (c 1) → IsUB (c 1)) ?_ ?_ ![A, B] hW hA hB h
  · exact UP.manyWoodin.imp (by prove_up)
  · intro W _ _ _ c hW hA hB h
    exact ub_isUB_of_inL hW hA hB h

end Woodin2019
