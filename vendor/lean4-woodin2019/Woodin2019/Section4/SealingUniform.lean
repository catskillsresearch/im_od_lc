module

public import SetModel.UniversallyBaire.SmallExtensionMeasures
public import SetModel.Forcing.UniformRelation
public import SetModel.Forcing.Iteration

/-!
# Uniform sets for all small forcing notions (Section 4)

Let `S` be a function on a set `I ∈ V_κ` whose values are ultrafilters on `V_κ` that are closed under
intersections of families that are indexed by elements of `V_κ` (`IsCM`). There is one function
`β ∈ V`, with `β(U, n) ∈ U` for these ultrafilters `U`, that detects in all generic extensions by
forcing notions from a set `T ∈ V_κ` whether a sequence of values of `S` is countably complete: if
`x : ω → I` belongs to the extension and `⟨S(x(n))⟩` is not countably complete (`CC`), then
`⟨β(S(x(n)), n)⟩` has no thread (`Thr`).

* `Se_Good β S I`: this property for the sequences of the model itself.
* `Generic.se_exists_good`: a function for one generic filter.
* `Se_GoodAll T S I β`: the property is forced by all forcing notions of `T`; `se_exists_goodAll`: the
  existence of `β`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

theorem se_fst_mem {T a b : V} (hT : IsTrans T) (h : opair a b ∈ T) : a ∈ T := by
  have h1 : upair a a ∈ opair a b := by unfold opair; exact mem_upair.2 (.inl rfl)
  exact hT _ (hT _ h _ h1) _ (mem_upair.2 (.inl rfl))

/-- If the sequence `⟨S(x(n))⟩`, for `x : ω → I`, is not countably complete, then `⟨β(S(x(n)), n)⟩` has
no thread. -/
def Se_Good (β S I : V) : Prop :=
  ∀ x, IsFunc x omega I → ¬ CC (lam omega fun n => app S (app x n)) →
    ¬ Thr (lam omega fun n => app β (opair (app S (app x n)) n))

@[defn] protected theorem _root_.SetModel.DP.se_Good {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => Se_Good (f c) (g c) (h c) := by
  unfold Se_Good; prove_def

theorem se_exists_goodF : ∃ χ : L.BoundedFormula Empty 3, ∀ (A : ZModel.{u}) (c : Fin 3 → A),
    Se_Good (c 0) (c 1) (c 2) ↔ χ.Realize Empty.elim c := by
  have h : UP.{u} fun _ (c : Fin 3 → _) => Se_Good (c 0) (c 1) (c 2) := by
    unfold Se_Good; prove_up
  exact h

/-- The formula that defines `Se_Good`. -/
noncomputable def se_goodF : L.BoundedFormula Empty 3 := se_exists_goodF.{u}.choose

theorem se_goodF_iff {β S I : V} : (se_goodF.{u}).Realize Empty.elim ![β, S, I] ↔ Se_Good β S I :=
  (se_exists_goodF.{u}.choose_spec ⟨V⟩ ![β, S, I]).symm

/-- All forcing notions `(P, R) ∈ T` force that the function `β` of the ground model has the property
`Se_Good` for `S` and `I`. -/
def Se_GoodAll (T S I β : V) : Prop :=
  ∀ P R, opair P R ∈ T → IsPoset P R → ∀ p, p ∈ P →
    Forces P R se_goodF.{u} p ![chk β, chk S, chk I]

theorem se_uP_goodAll : UP.{u} fun _ (c : Fin 4 → _) => Se_GoodAll (c 0) (c 1) (c 2) (c 3) := by
  unfold Se_GoodAll
  refine UP.all (UP.all (.imp (by prove_up) (.imp (by prove_up) (UP.all (.imp (by prove_up) ?_)))))
  refine UP.forces _ (by prove_up) (by prove_up) (by prove_up) fun i => ?_
  fin_cases i
  all_goals
    first
      | exact (by prove_up : UT fun _ (c : Fin 7 → _) => chk (c 3))
      | exact (by prove_up : UT fun _ (c : Fin 7 → _) => chk (c 1))
      | exact (by prove_up : UT fun _ (c : Fin 7 → _) => chk (c 2))

theorem Se_Good.mono {β β' S I : V} (h : Se_Good β S I)
    (hβ : ∀ i n, i ∈ I → n ∈ (omega : V) →
      app β' (opair (app S i) n) ⊆ app β (opair (app S i) n)) : Se_Good β' S I :=
  fun x hx hcc ht => h x hx hcc (ht.congr fun n hn => by
    rw [app_lam hn, app_lam hn]; exact hβ _ n (hx.app_mem hn) hn)

/-- The relation "`p` forces that the value at `n` of the value of `F` at the set with the name `τ` is
`Z`". -/
theorem _root_.SetModel.Generic.se_exists_decides {ℙ : ForcingNotion V} (G : Generic ℙ) (F : G.Ext) :
    ∃ Q : V → V → V → V → Prop, (DP fun c : Fin 4 → V => Q (c 0) (c 1) (c 2) (c 3)) ∧
    ∀ τ n Z, (∃ p, p ∈ G ∧ Q p τ n Z) ↔ app (app F (G.sel τ)) (G.chkEmb n) = G.chkEmb Z := by
  obtain ⟨Fn, rfl⟩ := G.val_surjective F
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 4 → A) => app (app (c 0) (c 1)) (c 2) = c 3 := by prove_up
  refine ⟨fun p τ n Z => Forces ℙ.P ℙ.R χ p ![Fn, selN τ, chk n, chk Z],
    DP.forces χ (.const _) (.const _) (.var 0) fun j => ?_, fun τ n Z => ?_⟩
  · fin_cases j
    · exact .const _
    · exact DT.selN (.var 1)
    · exact DT.chk (.var 2)
    · exact DT.chk (.var 3)
  · have h1 := G.realize_iff χ ![Fn, selN τ, chk n, chk Z]
    rw [show (fun j => G.val ((![Fn, selN τ, chk n, chk Z] : Fin 4 → V) j)) =
        ![G.val Fn, G.sel τ, G.chkEmb n, G.chkEmb Z] from by
      funext j; fin_cases j <;> rfl] at h1
    exact h1.symm.trans (hχ ⟨G.Ext⟩ ![G.val Fn, G.sel τ, G.chkEmb n, G.chkEmb Z]).symm

end ZF

section ZFC

variable [IsZFC V] {κ : V}

/-- **Uniform sets for one generic filter.** -/
theorem _root_.SetModel.Generic.se_exists_good {ℙ : ForcingNotion V} (G : Generic ℙ) (hκ : IsLim κ)
    (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) {S I : V} (hI : I ∈ Vs κ)
    (hS : ∀ i, i ∈ I → app S i ∈ cms κ (Vs κ)) :
    ∃ β, (∀ U n, U ∈ cms κ (Vs κ) → n ∈ (omega : V) → app β (opair U n) ∈ U) ∧
      Se_Good (G.chkEmb β) (G.chkEmb S) (G.chkEmb I) := by
  let i := G.chkEmb
  have hωV : (omega : V) ∈ Vs κ := ord_mem_Vs hκ hω
  have h0 : ∅ ∈ Vs κ := isTrans_mem_Vs hκ (fun z hz => (notMem_empty z hz).elim) hP
  -- a function that chooses witnesses
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun x b => ¬ CC (lam omega fun n => app (i S) (app x n)) →
      (∀ n, n ∈ (omega : G.Ext) → app b n ∈ app (i S) (app x n)) ∧ ¬ Thr b)
      (funcs omega (i I)) fun x _ => by
    by_cases h : CC (lam omega fun n => app (i S) (app x n))
    · exact ⟨∅, fun h' => (h' h).elim⟩
    · have h' := h
      unfold CC at h'
      push Not at h'
      obtain ⟨b, h1, h2⟩ := h'
      exact ⟨b, fun _ => ⟨fun n hn => by have := h1 n hn; rwa [app_lam hn] at this, h2⟩⟩
  obtain ⟨Q, hQ, hQ'⟩ := G.se_exists_decides F
  have hQd : ∀ {n : ℕ} {f g h k : (Fin n → V) → V},
      DT f → DT g → DT h → DT k → DP fun c => Q (f c) (g c) (h c) (k c) :=
    fun hf hg hh hk => hQ.subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption
  let J : V := prod (power (prod (prod omega I) ℙ.P)) ℙ.P
  have hJ : J ∈ Vs κ :=
    prod_mem_Vs hκ (power_mem_Vs hκ (prod_mem_Vs hκ (prod_mem_Vs hκ hωV hI) hP)) hP
  obtain ⟨F₀, -, hF₀⟩ := exists_fn (R := fun w Z => Z ∈ pfst (pfst w) ∧
      ((∃ Z, Z ∈ pfst (pfst w) ∧ Q (psnd (psnd w)) (pfst (psnd w)) (psnd (pfst w)) Z) →
        Q (psnd (psnd w)) (pfst (psnd w)) (psnd (pfst w)) Z))
      (prod (prod (cms κ (Vs κ)) omega) J) fun w hw => by
    by_cases h : ∃ Z, Z ∈ pfst (pfst w) ∧ Q (psnd (psnd w)) (pfst (psnd w)) (psnd (pfst w)) Z
    · obtain ⟨Z, h1, h2⟩ := h; exact ⟨Z, h1, fun _ => h2⟩
    · obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 hw
      obtain ⟨U, n, hU, -, rfl⟩ := mem_prod.1 ha
      refine ⟨Vs κ, ?_, fun h' => (h h').elim⟩
      rw [pfst_opair, pfst_opair]
      exact (mem_cms.1 hU).self_mem h0
  let β : V := lam (prod (cms κ (Vs κ)) omega) fun w =>
    sep (Vs κ) fun y => ∀ z, z ∈ J → y ∈ app F₀ (opair w z)
  have hβ : ∀ {U n}, U ∈ cms κ (Vs κ) → n ∈ (omega : V) → app β (opair U n) =
      sep (Vs κ) fun y => ∀ z, z ∈ J → y ∈ app F₀ (opair (opair U n) z) := fun hU hn =>
    app_lam (opair_mem_prod.2 ⟨hU, hn⟩)
  have hF₁ : ∀ {U n z}, U ∈ cms κ (Vs κ) → n ∈ (omega : V) → z ∈ J →
      app F₀ (opair (opair U n) z) ∈ U ∧ ((∃ Z, Z ∈ U ∧ Q (psnd z) (pfst z) n Z) →
        Q (psnd z) (pfst z) n (app F₀ (opair (opair U n) z))) := fun {U n z} hU hn hz => by
    have h := hF₀ (opair (opair U n) z) (opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hU, hn⟩, hz⟩)
    simpa only [pfst_opair, psnd_opair] using h
  refine ⟨β, fun U n hU hn => ?_, fun x hx hcc ht => ?_⟩
  · rw [hβ hU hn]
    have h1 := (mem_cms.1 hU).inter J (lam J fun z => app F₀ (opair (opair U n) z)) hJ fun z hz => by
      rw [app_lam hz]; exact (hF₁ hU hn hz).1
    refine (mem_cms.1 hU).up _ _ h1 (fun y hy => ?_) fun y hy => ((mem_sep).1 hy).1
    obtain ⟨h2, h3⟩ := (mem_sep).1 hy
    exact (mem_sep).2 ⟨h2, fun z hz => by have := h3 z hz; rwa [app_lam hz] at this⟩
  · obtain ⟨h1, h2⟩ := hF x (mem_funcs.2 hx) hcc
    refine h2 (ht.congr fun n hn => ?_)
    rw [app_lam hn]
    obtain ⟨m, hm, rfl⟩ := i.exists_omega hn
    obtain ⟨a, ha, hxa⟩ := i.mem_map.1 (hx.app_mem hn)
    have hU := hS a ha
    have h3 := h1 _ hn
    rw [hxa, ← i.map_app] at h3 ⊢
    obtain ⟨Z, hZ, h4⟩ := i.mem_map.1 h3
    obtain ⟨τ, hτ, rfl⟩ := G.exists_sel_eq (X := prod omega I) (x := x)
      (by rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact hx.1)
    obtain ⟨p, hp, h5⟩ := (hQ' τ m Z).2 h4
    have hz : opair τ p ∈ J := opair_mem_prod.2 ⟨mem_power.2 hτ, G.mem_P hp⟩
    have h6 := (hF₁ hU hm hz).2 (by rw [pfst_opair, psnd_opair]; exact ⟨Z, hZ, h5⟩)
    rw [pfst_opair, psnd_opair] at h6
    rw [(hQ' τ m _).1 ⟨p, hp, h6⟩, ← i.map_opair, ← i.map_app, i.subset_iff, hβ hU hm]
    exact fun y hy => ((mem_sep).1 hy).2 _ hz

/-- The property `Se_Good` is true in an extension if and only if a condition of the generic filter
forces it. -/
theorem _root_.SetModel.Generic.se_good_iff {ℙ : ForcingNotion V} (G : Generic ℙ) {β S I : V} :
    Se_Good (G.chkEmb β) (G.chkEmb S) (G.chkEmb I) ↔
      ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R se_goodF.{u} p ![chk β, chk S, chk I] := by
  rw [← G.realize_iff, ← se_goodF_iff]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  fin_cases j <;> rfl

/-- **Uniform sets for a set of forcing notions.** -/
theorem se_exists_goodAll [Countable V] (hκ : IsLim κ) (hω : omega ∈ κ) {T S I : V} (hT : T ∈ Vs κ)
    (hI : I ∈ Vs κ) (hS : ∀ i, i ∈ I → app S i ∈ cms κ (Vs κ)) :
    ∃ β, (∀ U n, U ∈ cms κ (Vs κ) → n ∈ (omega : V) → app β (opair U n) ∈ U) ∧
      Se_GoodAll T S I β := by
  have hT' := isTrans_Vs hκ.1
  have hT₂ := isTrans_Vs (isOrd_rk T)
  let J : V := prod T (Vs (rk T))
  have hJ : J ∈ Vs κ := prod_mem_Vs hκ hT (Vs_mem_Vs hκ ((SetModel.mem_Vs hκ.1).1 hT))
  have h0 : ∅ ∈ Vs κ := isTrans_mem_Vs hκ (fun z hz => (notMem_empty z hz).elim) hT
  have hFd : DP fun c : Fin 4 → V =>
      Forces (c 0) (c 1) se_goodF.{u} (c 2) ![chk (c 3), chk S, chk I] :=
    DP.forces _ (.var 0) (.var 1) (.var 2) fun j => by
      fin_cases j
      · exact DT.chk (.var 3)
      · exact .const _
      · exact .const _
  have hFd' : ∀ {n : ℕ} {f g h k : (Fin n → V) → V}, DT f → DT g → DT h → DT k → DP fun c =>
      Forces (f c) (g c) se_goodF.{u} (h c) ![chk (k c), chk S, chk I] :=
    fun hf hg hh hk => hFd.subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption
  -- for each condition a function and a stronger condition that forces the property
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun t w =>
      (∀ U n, U ∈ cms κ (Vs κ) → n ∈ (omega : V) → app (pfst w) (opair U n) ∈ U) ∧
      (IsPoset (pfst (pfst t)) (psnd (pfst t)) → psnd t ∈ pfst (pfst t) → pfst (pfst t) ∈ Vs κ →
        Le (pfst (pfst t)) (psnd (pfst t)) (psnd w) (psnd t) ∧
        Forces (pfst (pfst t)) (psnd (pfst t)) se_goodF.{u} (psnd w)
          ![chk (pfst w), chk S, chk I])) J fun t _ => by
    by_cases h : IsPoset (pfst (pfst t)) (psnd (pfst t)) ∧ psnd t ∈ pfst (pfst t) ∧
        pfst (pfst t) ∈ Vs κ
    · obtain ⟨h1, h2, h3⟩ := h
      let ℙ : ForcingNotion V := ⟨_, _, h1⟩
      obtain ⟨G, hG⟩ := exists_generic ℙ h2
      obtain ⟨β, h4, h5⟩ := G.se_exists_good hκ hω h3 hI hS
      obtain ⟨p, hp, h6⟩ := G.se_good_iff.1 h5
      obtain ⟨r, -, h7, h8⟩ := G.dir hG hp
      refine ⟨opair β r, fun U n hU hn => by rw [pfst_opair]; exact h4 U n hU hn, fun _ _ _ => ?_⟩
      rw [pfst_opair, psnd_opair]
      exact ⟨h7, h6.mono h1 h8⟩
    · refine ⟨opair (lam (prod (cms κ (Vs κ)) omega) fun _ => Vs κ) ∅, fun U n hU hn => ?_,
        fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
      rw [pfst_opair, app_lam (opair_mem_prod.2 ⟨hU, hn⟩)]
      exact (mem_cms.1 hU).self_mem h0
  let β : V := lam (prod (cms κ (Vs κ)) omega) fun w =>
    sep (Vs κ) fun y => ∀ t, t ∈ J → y ∈ app (pfst (app B t)) w
  have hβ : ∀ {U n}, U ∈ cms κ (Vs κ) → n ∈ (omega : V) → app β (opair U n) =
      sep (Vs κ) fun y => ∀ t, t ∈ J → y ∈ app (pfst (app B t)) (opair U n) := fun hU hn =>
    app_lam (opair_mem_prod.2 ⟨hU, hn⟩)
  refine ⟨β, fun U n hU hn => ?_, fun P R hPR hP p hp => ?_⟩
  · rw [hβ hU hn]
    have h1 := (mem_cms.1 hU).inter J (lam J fun t => app (pfst (app B t)) (opair U n)) hJ
      fun t ht => by rw [app_lam ht]; exact (hB t ht).1 U n hU hn
    refine (mem_cms.1 hU).up _ _ h1 (fun y hy => ?_) fun y hy => ((mem_sep).1 hy).1
    obtain ⟨h2, h3⟩ := (mem_sep).1 hy
    exact (mem_sep).2 ⟨h2, fun t ht => by have := h3 t ht; rwa [app_lam ht] at this⟩
  · let ℙ : ForcingNotion V := ⟨P, R, hP⟩
    have hPT : P ∈ Vs (rk T) := se_fst_mem hT₂ ((SetModel.mem_Vs (isOrd_rk T)).2 (rk_mem hPR))
    have hPκ : P ∈ Vs κ := se_fst_mem hT' (hT' _ hT _ hPR)
    have hJ' : ∀ q, q ∈ P → opair (opair P R) q ∈ J := fun q hq =>
      opair_mem_prod.2 ⟨hPR, hT₂ _ hPT _ hq⟩
    have hB' : ∀ q, q ∈ P → Le P R (psnd (app B (opair (opair P R) q))) q ∧
        Forces P R se_goodF.{u} (psnd (app B (opair (opair P R) q)))
          ![chk (pfst (app B (opair (opair P R) q))), chk S, chk I] := fun q hq => by
      have h1 := (hB _ (hJ' q hq)).2
      simp only [pfst_opair, psnd_opair] at h1
      exact h1 hP hq hPκ
    refine (forces_iff (ℙ := ℙ)).2 ⟨hp, fun H _ => ?_⟩
    have h1 : Se_Good (H.chkEmb β) (H.chkEmb S) (H.chkEmb I) := by
      obtain ⟨r, hr, q, hq, rfl⟩ := H.meets' (D := fun r => ∃ q, q ∈ P ∧
          r = psnd (app B (opair (opair P R) q))) (by prove_def) fun q hq =>
        ⟨_, (hB' q hq).1, q, hq, rfl⟩
      refine (H.se_good_iff.2 ⟨_, hr, (hB' q hq).2⟩).mono fun a m ha hm => ?_
      obtain ⟨m, hm', rfl⟩ := H.chkEmb.exists_omega hm
      obtain ⟨a, ha', rfl⟩ := H.chkEmb.mem_map.1 ha
      rw [← H.chkEmb.map_app, ← H.chkEmb.map_opair, ← H.chkEmb.map_app, ← H.chkEmb.map_app,
        H.chkEmb.subset_iff, hβ (hS a ha') hm']
      exact fun y hy => ((mem_sep).1 hy).2 _ (hJ' q hq)
    rw [← se_goodF_iff] at h1
    refine (iff_of_eq (congrArg _ (funext fun j => ?_))).1 h1
    fin_cases j <;> rfl

end ZFC

end Woodin2019
