module

public import Woodin2019.Section1.InftyBorelPairForcing

/-!
# Extensions of strongly closed inner models by reals (Section 1.6)

* `theorem1_57` (Theorem 1.57): if `N` is strongly `(∼_∞)`-closed, then so is `N[x]` for `x ∈ ω^ω`.
* `isStrongSimClosed_adjCls_of_codes`: the same statement, by sequences of codes in `N` for the
  projections.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {N : V → Prop} {x : V}

/-- **Projections in `N[x]`.** Let `w ∈ B_∞^(2) ∩ N[x]` be the value of the name `τ ∈ N` at `G_x`.
The set of the triples `(x₀, y, z)` such that `(y, z) ∈ A_{w₀}`, where `w₀` is the value of `τ` at
`G_{x₀}`, has a code in `N`, and by strong closure so has its projection to the pairs `(x₀, y)`. The
code of this projection and the real `x` give a code in `N[x]` for the projection of `A_w`. The
pairs and the triples are coded by single reals. -/
theorem exists_projCode (hN : IsInnerModel N) (hs : IsStrongSimClosed N) (hx : x ∈ Rl V) {w : V}
    (hw : extCls N (bGen N x) w) (hwB : IsBCk (num 2) w) :
    ∃ u, extCls N (bGen N x) u ∧ IsBC u ∧
      bSet u = sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ sq ![x, y] ∈ bSetk (num 2) w := by
  have := hN.zfc
  have hG := genData_bGen hN hs.1 hx
  have hB := bAlg_mem hN hs.1
  have hM := hG.isInnerModel
  have hxM : extCls N (bGen N x) x := ((lemma1_52_2 hN hs.1 hx).2 x).1 (adjCls_self N x)
  have hMzfc := hM.zfc
  have hMd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => extCls N (bGen N x) (f c) := hM.dp
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  let e := hM.emb
  obtain ⟨τ, hτ, rfl⟩ := hw
  have hI : N (upair τ τ) := (hN.emb.map_upair ⟨τ, hτ⟩ ⟨τ, hτ⟩) ▸ Subtype.property _
  obtain ⟨F, hFN, hF, hFB, hFS⟩ := (isRep_of_abs UP.exQ hN hs.1 hI hB
    fun _ _ e => exQ_emb e).proj hN hs hI
  have hτI : τ ∈ upair τ τ := by simp
  have hv := hFB τ hτI
  have hvN : N (app F τ) := (hN.emb.map_app ⟨F, hFN⟩ ⟨τ, hτ⟩) ▸ Subtype.property _
  have hvM := hG.extCls_of_mem hvN
  refine ⟨scC x (app F τ), (map_scC e ⟨x, hxM⟩ ⟨_, hvM⟩) ▸ Subtype.property _, isBC_scC hv,
    SetModel.ext fun y => ?_⟩
  rw [mem_sep]
  constructor
  · intro hy
    have hyR := bSet_subset y hy
    rw [mem_scC hv hx hyR, hFS τ hτI _ (vjn_mem hx hyR)] at hy
    obtain ⟨t, ht, -, h1⟩ := hy
    rw [vj0_vjn (vjn_mem hx hyR) ht, vj0_vjn hx hyR, vj1_vjn hx hyR,
      vj1_vjn (vjn_mem hx hyR) ht] at h1
    exact ⟨hyR, t, ht, h1⟩
  · rintro ⟨hyR, t, ht, h1⟩
    rw [mem_scC hv hx hyR, hFS τ hτI _ (vjn_mem hx hyR)]
    refine ⟨t, ht, ?_⟩
    unfold ExQ
    rw [vj0_vjn (vjn_mem hx hyR) ht, vj0_vjn hx hyR, vj1_vjn hx hyR,
      vj1_vjn (vjn_mem hx hyR) ht]
    exact ⟨hwB, h1⟩

/-- `PrP` for the section of a set of pairs of `N` at `τ`. -/
theorem prP_section [IsZFC (classSub N)] (hN : IsInnerModel N) {P T τ C : classSub N} {g B R : V} :
    PrP g (sep P (fun d => opair τ d ∈ T) : classSub N) (opair B (opair R (C : V))) ↔
      ∃ d, d ∈ P ∧ opair τ d ∈ T ∧ QtC g B R (C : V) (d : V) := by
  unfold PrP
  rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair]
  constructor
  · rintro ⟨d, h5, h7⟩
    have h8 := (mem_sep (a := P) (x := ⟨d, hN.trans _ _ (Subtype.property _) h5⟩)).1
      (coe_mem_coe.1 h5)
    exact ⟨_, h8.1, h8.2, h7⟩
  · rintro ⟨d, h5, h6, h7⟩
    exact ⟨d, coe_mem_coe.2 ((mem_sep).2 ⟨h5, h6⟩), h7⟩

/-- **The conditions that force a nonempty value.** Let `I ∈ N` be a set of names. There are
`T ∈ N`, a set of pairs `(τ, d)` with `τ ∈ I` and `d` a condition for the pairs of reals, and the
function `C ∈ N` of the sets of pairs with a given first coordinate, such that for all `x ∈ ω^ω` and
`τ ∈ I` the value `w` of `τ` at `G_x` is a code with `A_w ≠ ∅` if and only if some `d` with
`(τ, d) ∈ T` is compatible with `G_x`. Here `(τ, d) ∈ T` means that `d` forces for the generic pair
`(x, y)` that `y ∈ A_w`. This is (1.1) ⟺ (1.2) together with (2.1) ⟺ (2.2) (`forces_mem_iff`). -/
theorem exists_condSet [IsZFC (classSub N)] (hN : IsInnerModel N) (hs : IsStrongSimClosed N)
    (I : classSub N) : ∃ T C : classSub N,
      (∀ z, z ∈ T → ∃ τ d, τ ∈ I ∧ d ∈ pbP hN hs ∧ z = opair τ d) ∧
      ∀ x, x ∈ Rl V → ∀ τ, τ ∈ I → ((∃ d, d ∈ pbP hN hs ∧ opair τ d ∈ T ∧
        QtC (bGen N x) (bPos N) (bLe N) (C : V) (d : V)) ↔
          IsBC (ev (bGen N x) (τ : V)) ∧ ∃ y, y ∈ bSet (ev (bGen N x) (τ : V))) := by
  have hB := bAlg_mem hN hs.1
  obtain ⟨ψ, hψ⟩ := UP.psP.{u}
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 3 → A) =>
      (c 1 ∈ c 0 ↔ PrP (c 0) (pfst (c 2)) (psnd (c 2))) := by unfold PrP; prove_up
  obtain ⟨l, hl, hBl, -⟩ := exists_add_omega (isOrd_rk (bAlg N ∪ repl (FinSeq omega) cAt))
  let S : classSub N := ⟨_, simS_mem hs.1 hl.1⟩
  have hS : ∀ z, z ∈ Rl V → rlOf (bGen N z) (S : V) = z := fun z hz => rlOf_bGen hN hl hBl hz
  obtain ⟨C₀, hCN, hCB, hC⟩ := exists_cyl hN hs.1
  let C : classSub N := ⟨C₀, hCN⟩
  generalize hP : pbP hN hs = P
  have hd : DP fun c : Fin 1 → classSub N => Forces P (pbR hN hs) ψ (psnd (c 0))
      ![genN P, chk (pfst (c 0)), chk (opair S ⟨bAlg N, hB⟩)] := by
    refine DP.forces ψ (.const _) (.const _) (by prove_def)
      (v := fun i c => ![genN P, chk (pfst (c 0)), chk (opair S ⟨bAlg N, hB⟩)] i) fun i => ?_
    fin_cases i
    · exact .const _
    · exact (by prove_def : DT fun c : Fin 1 → classSub N => chk (pfst (c 0)))
    · exact .const _
  have hT : ∀ τ d, opair τ d ∈ sep (prod I P) (fun z => Forces P (pbR hN hs) ψ (psnd z)
      ![genN P, chk (pfst z), chk (opair S ⟨bAlg N, hB⟩)]) ↔ (τ ∈ I ∧ d ∈ P) ∧
        Forces P (pbR hN hs) ψ d ![genN P, chk τ, chk (opair S ⟨bAlg N, hB⟩)] := fun τ d => by
    refine (mem_sep hd).trans ?_
    rw [opair_mem_prod, pfst_opair, psnd_opair]
  generalize hTe : sep (prod I P) (fun z => Forces P (pbR hN hs) ψ (psnd z)
      ![genN P, chk (pfst z), chk (opair S ⟨bAlg N, hB⟩)]) = T at hT
  refine ⟨T, C, fun z hz => ?_, fun x hx τ hτ => ?_⟩
  · rw [← hTe] at hz
    obtain ⟨τ, d, hτ, h, rfl⟩ := mem_prod.1 ((mem_sep hd).1 hz).1
    exact ⟨τ, d, hτ, h, rfl⟩
  · subst hP
    have hD : ∀ d, d ∈ sep (pbP hN hs) (fun d => opair τ d ∈ T) ↔ d ∈ pbP hN hs ∧
        Forces (pbP hN hs) (pbR hN hs) ψ d
          ![genN (pbP hN hs), chk τ, chk (opair S ⟨bAlg N, hB⟩)] := fun d =>
      (mem_sep (P := fun d => opair τ d ∈ T)).trans (and_congr_right fun h =>
        (hT τ d).trans (and_iff_right ⟨hτ, h⟩))
    obtain ⟨b, -, h2, h3⟩ := forces_mem_iff hN hs hψ hχ (S := S) (C := C) hS hC hCB hD
    refine (prP_section hN).symm.trans ((mem_iff_of_forces hN hs hχ h3 hx).symm.trans
      ((h2 x hx).trans ?_))
    constructor
    · rintro ⟨y, hy, h5, h6⟩
      rw [vj0_vjn hx hy] at h5 h6
      rw [vj1_vjn hx hy] at h6
      exact ⟨h5, y, h6⟩
    · rintro ⟨h5, y, h6⟩
      have hy := bSet_subset y h6
      refine ⟨y, hy, ?_, ?_⟩
      · rw [vj0_vjn hx hy]; exact h5
      · rw [vj0_vjn hx hy, vj1_vjn hx hy]; exact h6

/-- A set of values `ev(G_x, τ)`, for `τ` in a set `I ∈ N` of names such that some `d` with
`(τ, d) ∈ T` is compatible with `G_x`, belongs to `N[x]`. -/
theorem extCls_sep_qtC (hN : IsInnerModel N) (hs : IsStrongSimClosed N) (hx : x ∈ Rl V)
    (I T C : classSub N) {a : V} (ha : extCls N (bGen N x) a) : extCls N (bGen N x)
      (sep a fun w => ∃ τ, τ ∈ (I : V) ∧ w = ev (bGen N x) τ ∧
        ∃ d, d ∈ bPos N ∧ opair τ d ∈ (T : V) ∧ QtC (bGen N x) (bPos N) (bLe N) (C : V) d) := by
  have := hN.zfc
  have hG := genData_bGen hN hs.1 hx
  have hM := hG.isInnerModel
  have hMzfc := hM.zfc
  let M := classSub (extCls N (bGen N x))
  let e : EndEmb M V := hM.emb
  let I' : M := ⟨I, hG.extCls_of_mem I.property⟩
  let P' : M := ⟨bPos N, hG.extCls_of_mem (bPos_mem hN hs.1)⟩
  let R' : M := ⟨bLe N, hG.extCls_of_mem (bLe_mem hN hs.1)⟩
  let C' : M := ⟨C, hG.extCls_of_mem C.property⟩
  let T' : M := ⟨T, hG.extCls_of_mem T.property⟩
  let g' : M := ⟨_, hG.extCls_filter⟩
  have hD : DP fun c : Fin 1 → M => ∃ τ, τ ∈ I' ∧ c 0 = ev g' τ ∧
      ∃ d, d ∈ P' ∧ opair τ d ∈ T' ∧ QtC g' P' R' C' d := by prove_def
  have h3 : ∀ τ d : M, opair (τ : V) (d : V) ∈ (T : V) ∧
      QtC (bGen N x) (bPos N) (bLe N) (C : V) (d : V) ↔ opair τ d ∈ T' ∧ QtC g' P' R' C' d :=
    fun τ d => and_congr (by rw [← e.mem_iff, e.map_opair]; rfl) (qtC_emb e g' P' R' C' d)
  refine hM.sep_mem ha (hD.congr fun c => ?_)
  constructor
  · rintro ⟨τ, hτ, h4, d, hd, h5⟩
    let τ' : M := ⟨τ, hM.trans _ _ I'.property hτ⟩
    let d' : M := ⟨d, hM.trans _ _ P'.property hd⟩
    exact ⟨τ', coe_mem_coe.1 hτ, e.inj (h4.trans (e.map_ev g' τ').symm), d', coe_mem_coe.1 hd,
      (h3 τ' d').1 h5⟩
  · rintro ⟨τ, hτ, h4, d, hd, h5⟩
    exact ⟨τ, coe_mem_coe.2 hτ, (congrArg e h4).trans (e.map_ev g' τ), d, coe_mem_coe.2 hd,
      (h3 τ d).2 h5⟩

/-- **The definition of the nonempty codes in `N[x]`.** For every ordinal `α`, the set of the codes
`w ∈ V_α ∩ N[x]` with `A_w ≠ ∅` belongs to `N[x]`. A code `w` is the value of a name `τ ∈ N` at
`G_x`, and by `exists_condSet` the set `A_w` is nonempty exactly if some condition that forces this
is compatible with `G_x`. This is defined in `N[x]` from `G_x` and from the forcing relation
of `N`. -/
theorem extCls_nonempty_codes (hN : IsInnerModel N) (hs : IsStrongSimClosed N) (hx : x ∈ Rl V)
    {α : V} (hα : IsOrd α) : extCls N (bGen N x)
      (sep (Vs α) fun w => extCls N (bGen N x) w ∧ IsBC w ∧ bSet w ≠ ∅) := by
  have := hN.zfc
  have hG := genData_bGen hN hs.1 hx
  have hM := hG.isInnerModel
  have hMd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => extCls N (bGen N x) (f c) := hM.dp
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  -- names for the elements of `V_α ∩ N[x]`
  obtain ⟨b, hb⟩ := exists_collection (F := fun w τ => N τ ∧ w = ev (bGen N x) τ)
    (sep (Vs α) (extCls N (bGen N x))) fun w hw => ((mem_sep).1 hw).2
  let I : classSub N := ⟨sep (Vs (rk b)) N, hN.Vs_mem (isOrd_rk b)⟩
  obtain ⟨T, C, -, hT⟩ := exists_condSet hN hs I
  suffices h2 : (sep (Vs α) fun w => extCls N (bGen N x) w ∧ IsBC w ∧ bSet w ≠ ∅) =
      sep (sep (Vs α) (extCls N (bGen N x))) fun w => ∃ τ, τ ∈ (I : V) ∧ w = ev (bGen N x) τ ∧
        ∃ d, d ∈ bPos N ∧ opair τ d ∈ (T : V) ∧
          QtC (bGen N x) (bPos N) (bLe N) (C : V) d by
    rw [h2]; exact extCls_sep_qtC hN hs hx I T C (hM.Vs_mem hα)
  have h1 : ∀ τ d : classSub N, opair (τ : V) (d : V) ∈ (T : V) ↔ opair τ d ∈ T := fun τ d => by
    rw [← hN.emb.mem_iff, hN.emb.map_opair]; rfl
  refine SetModel.ext fun w => ?_
  rw [mem_sep, mem_sep, mem_sep, and_assoc]
  refine and_congr_right fun hw => and_congr_right fun hwM => ⟨fun ⟨h3, h4⟩ => ?_, ?_⟩
  · obtain ⟨τ, hτb, hτN, rfl⟩ := hb w ((mem_sep).2 ⟨hw, hwM⟩)
    have hτI : τ ∈ (I : V) := (mem_sep).2 ⟨(mem_Vs (isOrd_rk b)).2 (rk_mem hτb), hτN⟩
    obtain ⟨d, h5, h6, h7⟩ := (hT x hx ⟨τ, hτN⟩ (coe_mem_coe.1 hτI)).2 ⟨h3, nonempty_iff.1 h4⟩
    exact ⟨τ, hτI, rfl, d, coe_mem_coe.2 h5, (h1 _ _).2 h6, h7⟩
  · rintro ⟨τ, hτI, rfl, d, h5, h6, h7⟩
    have hτN := hN.trans _ _ I.property hτI
    have hdN := hN.trans _ _ (bPos_mem hN hs.1) h5
    have h4 := (hT x hx ⟨τ, hτN⟩ (coe_mem_coe.1 hτI)).1
      ⟨⟨d, hdN⟩, coe_mem_coe.1 h5, (h1 ⟨τ, hτN⟩ ⟨d, hdN⟩).1 h6, h7⟩
    exact ⟨h4.1, nonempty_iff.2 h4.2⟩

/-- **Theorem 1.57** (`thm:1.57`). If the inner model `N` of ZFC is strongly `(∼_∞)`-closed, then
for all `x ∈ ω^ω` the class `N[x]` is an inner model of ZFC and is strongly `(∼_∞)`-closed.

By Lemma 1.52(2), `N[x] = N[G_x]`. By Lemma 1.51 it is enough that the class of the codes
`w ∈ N[x]` with `A_w ≠ ∅` is definable in `(N[x], N, ∈)`. For a name `τ ∈ N` the notes consider the
code `u₁ ∈ N` of the set of the reals `x` such that `A_w ≠ ∅` for the value `w` of `τ` at `G_x`. It
exists by strong closure. The claim "`[u₁] ∈ G₀` if and only if `G₀` is the filter of the first
coordinate of a generic filter of a pair `(x, y)` with `y ∈ A_w`" is a statement that is forced over
`N` (`forces_mem_iff`), and it gives the definition (`exists_condSet`, `extCls_nonempty_codes`).
The projections of the sets with codes in `N[x]` are obtained by strong closure from the sets of the
triples `(x, y, z)` (`exists_projCode`).

The notes restrict the names `τ` to those that are forced to be codes. Here this condition is a part
of the forced statement. The pairs and the triples are coded by single reals, so that the forcing
notion of the pairs is given by the elements of `B_∞^N` whose sets consist of codes of pairs. -/
theorem theorem1_57 (hN : IsInnerModel N) (hs : IsStrongSimClosed N) (hx : x ∈ Rl V) :
    IsInnerModel (adjCls N x) ∧ IsStrongSimClosed (adjCls N x) := by
  have := hN.zfc
  have hM := (genData_bGen hN hs.1 hx).isInnerModel
  rw [show adjCls N x = extCls N (bGen N x) from
    funext fun y => propext ((lemma1_52_2 hN hs.1 hx).2 y)]
  exact ⟨hM, (lemma1_51 hM).2 fun α hα => extCls_nonempty_codes hN hs hx hα,
    fun w hw hwB => exists_projCode hN hs hx hw hwB⟩

/-- For every ordinal `α`, the set of the codes `w ∈ V_α ∩ N[x]` with `A_w ≠ ∅` belongs to `N[x]`.
The argument uses one sequence in `N` of codes for the projections of the sets that are given by the
names for the elements of `V_α ∩ N[x]` (`IsRep.proj`). -/
theorem extCls_nonempty_codes_of_proj (hN : IsInnerModel N) (hs : IsStrongSimClosed N)
    (hx : x ∈ Rl V) {α : V} (hα : IsOrd α) : extCls N (bGen N x)
      (sep (Vs α) fun w => extCls N (bGen N x) w ∧ IsBC w ∧ bSet w ≠ ∅) := by
  have := hN.zfc
  have hG := genData_bGen hN hs.1 hx
  have hB := bAlg_mem hN hs.1
  have hM := hG.isInnerModel
  have hxM : extCls N (bGen N x) x := ((lemma1_52_2 hN hs.1 hx).2 x).1 (adjCls_self N x)
  have hMzfc := hM.zfc
  have hMd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => extCls N (bGen N x) (f c) := hM.dp
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  let e := hM.emb
  -- names for the elements of `V_α ∩ N[x]`
  obtain ⟨b, hb⟩ := exists_collection (F := fun w τ => N τ ∧ w = ev (bGen N x) τ)
    (sep (Vs α) (extCls N (bGen N x))) fun w hw => ((mem_sep).1 hw).2
  let I := sep (Vs (rk b)) N
  have hI : N I := hN.Vs_mem (isOrd_rk b)
  obtain ⟨F, hFN, hF, hFB, hFS⟩ := (isRep_of_abs UP.exP hN hs.1 hI hB
    fun _ _ e => exP_emb e).proj hN hs hI
  have h1 : ∀ τ, τ ∈ I → (x ∈ bSet (app F τ) ↔
      IsBC (ev (bGen N x) τ) ∧ ∃ y, y ∈ bSet (ev (bGen N x) τ)) := fun τ hτ => by
    rw [hFS τ hτ x hx]
    constructor
    · rintro ⟨y, hy, h2, h3⟩
      rw [vj0_vjn hx hy] at h2 h3
      rw [vj1_vjn hx hy] at h3
      exact ⟨h2, y, h3⟩
    · rintro ⟨h2, y, h3⟩
      have hy := bSet_subset y h3
      refine ⟨y, hy, ?_, ?_⟩
      · rw [vj0_vjn hx hy]; exact h2
      · rw [vj0_vjn hx hy, vj1_vjn hx hy]; exact h3
  have h2 : (sep (Vs α) fun w => extCls N (bGen N x) w ∧ IsBC w ∧ bSet w ≠ ∅) =
      sep (sep (Vs α) (extCls N (bGen N x))) fun w =>
        ∃ τ, τ ∈ I ∧ x ∈ bSet (app F τ) ∧ w = ev (bGen N x) τ := by
    refine SetModel.ext fun w => ?_
    rw [mem_sep, mem_sep, mem_sep, and_assoc]
    refine and_congr_right fun hw => and_congr_right fun hwM => ⟨fun ⟨h3, h4⟩ => ?_, ?_⟩
    · obtain ⟨τ, hτb, hτN, rfl⟩ := hb w ((mem_sep).2 ⟨hw, hwM⟩)
      have hτI : τ ∈ I := (mem_sep).2 ⟨(mem_Vs (isOrd_rk b)).2 (rk_mem hτb), hτN⟩
      exact ⟨τ, hτI, (h1 τ hτI).2 ⟨h3, nonempty_iff.1 h4⟩, rfl⟩
    · rintro ⟨τ, hτI, h3, rfl⟩
      have h4 := (h1 τ hτI).1 h3
      exact ⟨h4.1, nonempty_iff.2 h4.2⟩
  rw [h2]
  have hIM := hG.extCls_of_mem hI
  let M := classSub (extCls N (bGen N x))
  let I' : M := ⟨I, hIM⟩
  let F' : M := ⟨F, hG.extCls_of_mem hFN⟩
  let g' : M := ⟨_, hG.extCls_filter⟩
  let x' : M := ⟨x, hxM⟩
  refine hM.sep_mem (hM.Vs_mem hα) ((by prove_def : DP fun d : Fin 1 → M =>
    ∃ τ, τ ∈ I' ∧ x' ∈ bSet (app F' τ) ∧ d 0 = ev g' τ).congr fun d => ?_)
  have h3 : ∀ τ : M, ((τ : V) ∈ I ∧ x ∈ bSet (app F (τ : V)) ∧
      (d 0 : V) = ev (bGen N x) (τ : V)) ↔
        (τ ∈ I' ∧ x' ∈ bSet (app F' τ) ∧ d 0 = ev g' τ) := fun τ => by
    rw [← mem_bSet_emb e, e.map_app, ← e.mem_iff, ← e.eq_iff, e.map_ev]; rfl
  constructor
  · rintro ⟨τ, hτ⟩; exact ⟨⟨τ, hM.trans _ _ hIM hτ.1⟩, (h3 ⟨τ, _⟩).1 hτ⟩
  · rintro ⟨τ, hτ⟩; exact ⟨τ, (h3 τ).2 hτ⟩

/-- For all `x ∈ ω^ω`, the class `N[x]` is an inner model of ZFC and is strongly `(∼_∞)`-closed, if
the inner model `N` of ZFC is so. The codes with nonempty values are recognized in `N[x]` by a
sequence of codes in `N` for the projections (`extCls_nonempty_codes_of_proj`). This argument does
not use the definability of forcing over `N` for the pairs of reals. -/
theorem isStrongSimClosed_adjCls_of_codes (hN : IsInnerModel N) (hs : IsStrongSimClosed N)
    (hx : x ∈ Rl V) : IsInnerModel (adjCls N x) ∧ IsStrongSimClosed (adjCls N x) := by
  have := hN.zfc
  have hM := (genData_bGen hN hs.1 hx).isInnerModel
  rw [show adjCls N x = extCls N (bGen N x) from
    funext fun y => propext ((lemma1_52_2 hN hs.1 hx).2 y)]
  exact ⟨hM, (lemma1_51 hM).2 fun α hα => extCls_nonempty_codes_of_proj hN hs hx hα,
    fun w hw hwB => exists_projCode hN hs hx hw hwB⟩

end Woodin2019
