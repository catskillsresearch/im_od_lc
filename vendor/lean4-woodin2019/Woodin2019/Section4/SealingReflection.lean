module

public import Woodin2019.Section4.SealingMeasures
public import SetModel.SetTheory.ReflectingExtension
public import SetModel.UniversallyBaire.BelowLimit
public import SetModel.StationaryTower.HullOrdinals
public import SetModel.Determinacy.Systems
public import SetModel.SetTheory.LargeCardinals

/-!
# Reflection of statements on generic extensions below a supercompact cardinal (Section 4)

Let `δ` be supercompact. By Magidor's reflection there is an elementary submodel `M` of the universe whose
collapse `ι : M → V_δ` contains all subsets of its elements (`Reflection`). A filter `K` that is
`V`-generic for `ι(𝕂)`, `𝕂 ∈ M`, gives an `M`-generic filter `G` on `𝕂`, and `M[G]` is contained in `V[K]`
with all subsets of its elements (`se_full_pull`).

* `Reflection.se_lift`: the inclusion of `M` in `V` transfers countably complete sequences of measures from
  `M[G]` to `V[K]`, in the sense of `Se_Lift`.
* `Se_Lift.isCode`: so a set of reals that is given in `M[G]` by measures on `κ` is given in `V[K]` by
  measures on `κ`, a cardinal of `V` that can be larger than `δ`.
* `se_exists_reflected`: a statement on an extension `V[G]` holds in such a model `M[G]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

section Pull

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZFC A] [IsZF V] {e : EndEmb A V}
  {ℙ : ForcingNotion A}

/-- If `V` contains no new subsets of the elements of `A`, then `V[K]` contains no new subsets of the
elements of the extension of `A`. -/
theorem se_full_pull (he : e.Full) (K : Generic (e.mapF ℙ)) {E : EndEmb (K.pull e).Ext K.Ext}
    (hE : ∀ x, E ((K.pull e).chkEmb x) = K.chkEmb (e x)) : E.Full := fun w u hu => by
  obtain ⟨α, π, hα, hπ, hran, -⟩ := exists_ordinal_enum w
  obtain ⟨β, rfl⟩ := (K.pull e).exists_eq_chk_of_isOrd hα
  obtain ⟨y, hy⟩ := Generic.exists_eq_pull he K hE (a := β)
    (x := sep (K.chkEmb (e β)) fun ξ => app (E π) ξ ∈ u) fun ξ hξ => ((mem_sep).1 hξ).1
  have hy' : ∀ ξ, ξ ∈ y ↔ ξ ∈ (K.pull e).chkEmb β ∧ E (app π ξ) ∈ u := fun ξ => by
    rw [← E.mem_iff, ← hy, mem_sep, ← hE, E.mem_iff, E.map_app]
  refine ⟨repl y (app π), (E.eq_of fun v => ⟨fun hv => ?_, ?_⟩).symm⟩
  · obtain ⟨z, hz, rfl⟩ := E.mem_map.1 (hu v hv)
    obtain ⟨ξ, hξ⟩ := mem_ran.1 (hran ▸ hz)
    obtain ⟨ξ', hξ', h1⟩ := hπ.mem_iff.1 hξ
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨_, (mem_repl).2 ⟨ξ, (hy' ξ).2 ⟨hξ', hv⟩, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz
    exact ((hy' ξ).1 hξ).2

end Pull

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem _root_.SetModel.UT.se_cms (hf : UT f) (hg : UT g) :
    UT fun A c => cms (f A c) (g A c) := by unfold cms; prove_up

@[defnu] protected theorem _root_.SetModel.UP.se_coded (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => Coded (f A c) (g A c) (h A c) := by unfold Coded; prove_up

end Uniform

section Code

variable {A B W : Type u} [L.Structure A] [L.Structure B] [L.Structure W] [IsZFC A] [IsZFC B] [IsZF W]
  {ℙ : ForcingNotion A} {𝕊 : ForcingNotion B} {e : A ↪ₑ[L] B} {G : Generic ℙ} {K : Generic 𝕊}
  {d : EndEmb G.Ext W} {f : EndEmb K.Ext W}

theorem Se_Lift.exists_real (h : Se_Lift e G K d f) {x : K.Ext} (hx : IsFunc x omega omega) :
    ∃ y : G.Ext, IsFunc y omega omega ∧ d y = f x := by
  obtain ⟨y, hy⟩ := h.seqL omega (f x) (by
    rw [G.chkEmb.map_omega, d.map_omega]; exact f.isReal_iff.2 hx)
  exact ⟨y, d.isReal_iff.1 (hy ▸ f.isReal_iff.2 hx), hy.symm⟩

theorem Se_Lift.exists_real' (h : Se_Lift e G K d f) {x : G.Ext} (hx : IsFunc x omega omega) :
    ∃ y : K.Ext, IsFunc y omega omega ∧ f y = d x := by
  obtain ⟨y, hy⟩ := h.seqR omega (d x) (by
    rw [K.chkEmb.map_omega, f.map_omega]; exact d.isReal_iff.2 hx)
  exact ⟨y, f.isReal_iff.1 (hy ▸ d.isReal_iff.2 hx), hy.symm⟩

/-- **Transfer of codes.** If a set of reals is given in `A[G]` by measures on `κ`, then it is given in
`B[K]` by measures on `e(κ)`. -/
theorem Se_Lift.isCode [Countable A] (h : Se_Lift e G K d f) {κ T : A} (hκ : IsLim κ) (hω : omega ∈ κ)
    (hP : ℙ.P ∈ Vs κ) (hT : T ∈ Vs κ) (hQ : opair 𝕊.P 𝕊.R ∈ e T) {σ E X : G.Ext}
    (hc : Se_IsCode G κ σ E X) {E' X' : K.Ext} (hE : f E' = d E) (hX : f X' = d X) :
    ∃ σ', Se_IsCode K (e κ) σ' E' X' := by
  obtain ⟨σ', hσ', hσσ'⟩ := h.exists_image hc.func
  have hcms : e (cms κ (Vs κ)) = cms (e κ) (Vs (e κ)) :=
    UT.map_eq (f := fun _ c => cms (c 0) (Vs (c 0))) (by prove_up) e ![κ]
  -- the values of the two sequences along corresponding reals
  have key : ∀ {a : G.Ext} {a' : K.Ext}, IsFunc a omega omega → IsFunc a' omega omega → f a' = d a →
      (CC (lam omega fun n => app σ' (app a' n)) ↔ CC (lam omega fun n => app σ (app a n))) :=
      fun {a a'} ha ha' h1 => by
    refine h.cc_iff hκ hω hP hT hQ ((isFn_lam _).isFunc fun n hn => ?_) fun n U hn hU h2 => ?_
    · rw [app_lam hn]; exact hc.func.app_mem (ha.app_mem hn)
    · have hn' := G.chkEmb.mem_omega_iff.2 hn
      obtain ⟨k, hk, h3⟩ := G.chkEmb.exists_omega (ha.app_mem hn')
      have h4 : app a' (K.chkEmb (e n)) = K.chkEmb (e k) := f.inj (by
        rw [f.map_app, h1, h.nat n hn, ← d.map_app, h3, h.nat k hk])
      have hen : K.chkEmb (e n) ∈ (omega : K.Ext) := K.chkEmb.mem_omega_iff.2 (by
        rw [← se_omega e]; exact (se_mem e).2 hn)
      rw [app_lam hn', h3] at h2
      rw [app_lam hen, h4]
      exact hσσ' k U hk hU h2
  have hcoded : ∀ {x : G.Ext} {x' : K.Ext}, f x' = d x → (Coded σ' E' x' ↔ Coded σ E x) :=
      fun {x x'} hx => by
    have hdig : ∀ {a : G.Ext} {a' : K.Ext}, f a' = d a →
        ((∀ n, n ∈ (omega : K.Ext) → opair (app a' n) (rst x' n) ∈ E') ↔
          ∀ n, n ∈ (omega : G.Ext) → opair (app a n) (rst x n) ∈ E) := fun {a a'} ha => by
      have h1 : ∀ {n : G.Ext} {n' : K.Ext}, f n' = d n →
          (opair (app a' n') (rst x' n') ∈ E' ↔ opair (app a n) (rst x n) ∈ E) := fun hn => by
        rw [← f.mem_iff, ← d.mem_iff, f.map_opair, f.map_app, f.map_rst, d.map_opair, d.map_app,
          d.map_rst, ha, hx, hn, hE]
      constructor
      · intro h2 n hn
        obtain ⟨n', hn', h3⟩ := f.exists_omega (d.mem_omega_iff.2 hn)
        exact (h1 h3.symm).1 (h2 n' hn')
      · intro h2 n' hn'
        obtain ⟨n, hn, h3⟩ := d.exists_omega (f.mem_omega_iff.2 hn')
        exact (h1 h3).2 (h2 n hn)
    constructor
    · rintro ⟨a', ha', h1, h2⟩
      obtain ⟨a, ha, h3⟩ := h.exists_real ha'
      exact ⟨a, ha, (key ha ha' h3.symm).1 h1, (hdig h3.symm).1 h2⟩
    · rintro ⟨a, ha, h1, h2⟩
      obtain ⟨a', ha', h3⟩ := h.exists_real' ha
      exact ⟨a', ha', (key ha ha' h3).2 h1, (hdig h3).2 h2⟩
  refine ⟨σ', hcms ▸ hσ', ?_, fun x' hx' => ?_, fun x' hx' => ?_⟩
  · rw [← f.subset_iff, hE, f.map_prod, f.map_omega, f.map_fins, f.map_prod, f.map_omega,
      ← d.map_omega, ← d.map_prod, ← d.map_fins, ← d.map_prod, d.subset_iff]
    exact hc.sub
  · have h1 := f.mem_iff.2 hx'
    rw [hX] at h1
    obtain ⟨x, hx, h2⟩ := d.mem_map.1 h1
    exact mem_Rl.2 (f.isReal_iff.1 (h2 ▸ d.isReal_iff.2 (mem_Rl.1 (hc.subR x hx))))
  · obtain ⟨x, hx, h1⟩ := h.exists_real hx'
    rw [← f.mem_iff, hX, ← h1, d.mem_iff, hc.mem_iff x hx]
    exact (hcoded h1.symm).symm

end Code

section Reflection

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V}

theorem _root_.SetModel.Reflection.se_ι_nat (hδ : IsSupercompact δ) (r : Reflection δ) {n : r.M}
    (hn : n ∈ (omega : r.M)) : r.ι n = n := by
  refine r.col_self (fun k hk => ?_) hδ.1
  have hω : (omega : V) ∈ r.m ∩ δ := mem_inter.2 ⟨(r.mem_m _).2 Sub.omega_mem, hδ.2.1⟩
  have hO := hδ.1.mem r.inter_mem
  have hn' : (n : V) ∈ (omega : V) := by
    have := (se_mem (Sub.inc r.M)).2 hn
    rwa [se_omega] at this
  have hk' : k ∈ (omega : V) := mem_omega_subset hn' k hk
  rw [SetModel.mem_Vs hO, rk_ord (isOrd_of_mem_omega hk')]
  exact hO.trans hk' hω

/-- **The inclusion of the submodel of a reflection.** Let `K` be `V`-generic for `ι(𝕂)`. The inclusion of
`M` in `V` transfers countably complete sequences from `M[G]` to `V[K]`, for the `M`-generic filter `G`
that `K` gives. -/
theorem _root_.SetModel.Reflection.se_lift (hδ : IsSupercompact δ) (r : Reflection δ)
    {𝕂 : ForcingNotion r.M} (K : Generic (r.ι.mapF 𝕂)) {E : EndEmb (K.pull r.ι).Ext K.Ext}
    (hE : ∀ x, E ((K.pull r.ι).chkEmb x) = K.chkEmb (r.ι x)) :
    Se_Lift (Sub.inc r.M) (K.pull r.ι) K E (EndEmb.id _) where
  seqL a u hu := by
    rw [hE] at hu
    refine Generic.exists_eq_pull r.ι_full K hE (a := prod omega a) ?_
    rw [r.ι.map_prod, r.ι.map_omega, K.chkEmb.map_prod, K.chkEmb.map_omega]
    exact hu.1
  seqR _ u _ := ⟨u, rfl⟩
  nat n hn := by
    rw [hE, r.se_ι_nat hδ hn]; rfl
  fn a := by
    obtain ⟨D, -, hD⟩ := exists_fn (R := fun w y => (y ∈ (a : V) ∧ y ∈ r.m) ∧ col r.m y = w)
      (repl ((a : V) ∩ r.m) (col r.m)) fun w hw => by
        obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hw
        exact ⟨y, mem_inter.1 hy, rfl⟩
    refine ⟨K.chkEmb D, fun z hz => ?_⟩
    have hz' : (z : V) ∈ (a : V) := Sub.coe_mem.2 hz
    have hzm : (z : V) ∈ r.m := (r.mem_m _).2 z.property
    obtain ⟨⟨-, h1⟩, h2⟩ := hD (r.ι z) ((mem_repl).2 ⟨z, mem_inter.2 ⟨hz', hzm⟩, rfl⟩)
    have h3 : app D (r.ι z) = z := by
      have h4 : (⟨_, (r.mem_m _).1 h1⟩ : r.M) = z := r.ι.inj h2
      exact congrArg Subtype.val h4
    rw [hE, ← K.chkEmb.map_app, h3]; rfl

/-- **Reflection of a statement on an extension.** Let `δ` be supercompact, and let a statement `S` hold
for `δ`, a forcing notion and a set `a`, and a statement `Q` hold in the extension for `δ` and `a`. Then
there are such a forcing notion and such a set in a submodel `M` as in Magidor's reflection, for an
elementary extension of `V`, and a filter `K` that is generic over the whole model, such that `Q` holds
in the extension of `M`. -/
theorem se_exists_reflected [Countable V] (hδ : IsSupercompact δ)
    {S : ∀ A : ZModel.{u}, A → A → A → A → Prop}
    (hS : UP fun A (c : Fin 4 → A) => S A (c 0) (c 1) (c 2) (c 3))
    {Q : ∀ A : ZModel.{u}, A → A → Prop} (hQ : UP fun A (c : Fin 2 → A) => Q A (c 0) (c 1))
    {ℙ : ForcingNotion V} (G : Generic ℙ) {a : V} (h1 : S ⟨V⟩ δ ℙ.P ℙ.R a)
    (h2 : Q ⟨G.Ext⟩ (G.chkEmb δ) (G.chkEmb a)) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W) (e : V ↪ₑ[L] W)
      (_ : IsSupercompact (e δ)) (r : Reflection (e δ)) (𝕂 : ForcingNotion r.M) (b : r.M)
      (K : Generic (r.ι.mapF 𝕂)), S ⟨r.M⟩ ⟨e δ, r.δ_mem⟩ 𝕂.P 𝕂.R b ∧
        Q ⟨(K.pull r.ι).Ext⟩ ((K.pull r.ι).chkEmb ⟨e δ, r.δ_mem⟩) ((K.pull r.ι).chkEmb b) := by
  obtain ⟨χ, hχ⟩ := hQ
  -- the statement on the ground model
  let F : ∀ A : ZModel.{u}, (Fin 1 → A) → Prop := fun A c => ∃ P R a q, IsPoset P R ∧ q ∈ P ∧
    S A (c 0) P R a ∧ Forces P R χ q ![chk (c 0), chk a]
  have hF : UP F := by
    refine UP.ex (UP.ex (UP.ex (UP.ex (.and (by prove_up) (.and (by prove_up) (.and ?_ ?_))))))
    · obtain ⟨ψ, hψ⟩ := hS
      exact UP.rename ⟨ψ, hψ⟩ (![0, 1, 2, 3] : Fin 4 → Fin 5)
    · refine UP.forces χ (by prove_up) (by prove_up) (by prove_up) fun i => ?_
      fin_cases i
      · exact (by prove_up : UT fun _ (c : Fin 5 → _) => chk (c 0))
      · exact (by prove_up : UT fun _ (c : Fin 5 → _) => chk (c 3))
  have hval : ∀ {U : Type u} [L.Structure U] [IsZFC U] {𝕊 : ForcingNotion U} (H : Generic 𝕊) (x y : U),
      (∃ p, p ∈ H ∧ Forces 𝕊.P 𝕊.R χ p ![chk x, chk y]) ↔ Q ⟨H.Ext⟩ (H.chkEmb x) (H.chkEmb y) :=
      fun H x y => by
    refine Iff.trans ?_ (hχ ⟨H.Ext⟩ ![H.chkEmb x, H.chkEmb y]).symm
    rw [← H.realize_iff]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i <;> rfl
  have hV : F ⟨V⟩ ![δ] := by
    obtain ⟨p, hp, h3⟩ := (hval G δ a).2 h2
    exact ⟨ℙ.P, ℙ.R, a, p, ℙ.isPoset, G.mem_P hp, h1, h3⟩
  obtain ⟨W, _, _, _, e, Θ, hΘ, hTΘ, -, hr⟩ := exists_reflecting_extension hδ.isInacc.1 δ
  have hδ' : IsSupercompact (e δ) := (UP.isSupercompact.map_iff e ![δ]).2 hδ
  obtain ⟨l, g, -, -, hA⟩ := exists_isAlg_mem (Vs Θ)
  have hδΘ : e δ ∈ Θ := by
    have := (SetModel.mem_Vs hΘ.1).1 hTΘ; rwa [rk_ord hδ'.1] at this
  obtain ⟨r, -⟩ := hδ'.exists_reflection hA hΘ .const hr hδΘ hTΘ
  have h3 : F ⟨r.M⟩ ![⟨e δ, r.δ_mem⟩] := by
    refine (hF.map_iff (Sub.inc r.M) ![⟨e δ, r.δ_mem⟩]).1 ?_
    have h4 := (hF.map_iff e ![δ]).2 hV
    have h5 : (fun i => e (![δ] i)) =
        fun i => Sub.inc r.M ((![⟨e δ, r.δ_mem⟩] : Fin 1 → r.M) i) := funext fun i => by
      fin_cases i; rfl
    exact h5 ▸ h4
  obtain ⟨P, R, b, q, hPR, hq, h4, h5⟩ := h3
  let 𝕂 : ForcingNotion r.M := ⟨P, R, hPR⟩
  obtain ⟨K, hK⟩ := exists_generic (r.ι.mapF 𝕂) (p := r.ι q) (r.ι.mem_iff.2 hq)
  exact ⟨W, _, ‹_›, ‹_›, e, hδ', r, 𝕂, b, K, h4, (hval (K.pull r.ι) _ b).1 ⟨q, hK, h5⟩⟩

end Reflection

end Woodin2019
