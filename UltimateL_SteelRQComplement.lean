import UltimateL_SteelGroundSound
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplement
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingComplement

/-!
# Track 5: RQ complement tree, cardinal budget, alphabet unification, and forcing lift glue

This module bridges `RQOrbitPoolData` (from `UltimateL_SteelRQAdapter.lean`)
and the pinned `YesMetaZFC` RQ complement-tree theorems
(`rq_measured_complements_l`, `rq_forcing_complements_l`) into the
`TreeBaire` / `GroundSound` interface in `UltimateL_SteelGroundSound.lean`.

It contains no `sorry` and introduces no axioms.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}}

/-! ## 1. Cardinal bound choice above `w`, `|𝒫(w)|`, and `|𝒫(w × B)|` -/

/-- Choose a single cardinal `κ` strictly above `w`, `|𝒫(w)|`, and `|𝒫(w × B)|`,
along with the exact power-set and cardinal-bound witnesses required by both
`rq_measured_complements_l` and `rq_forcing_complements_l`. -/
theorem exists_rq_kappa_budget
    (CM : M.Models ZFC) {w B : M.Domain} (hw : M.IsOmega w) :
    let Z := ZFC.models_zf_l CM
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ (P_w S_B W_B μ κ : M.Domain),
      M.IsPowerSetOf P_w w ∧
      M.IsCartesianProduct I S_B w B ∧
      M.IsPowerSetOf W_B S_B ∧
      M.IsCardinal I μ ∧
      M.IsCardinal I κ ∧
      M.mem w κ ∧
      M.mem μ κ ∧
      M.CardinalLessOrEqual I P_w μ ∧
      M.CardinalLessOrEqual I W_B μ := by
  let Z := ZFC.models_zf_l CM
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  obtainₛ P_w, pow_w := ⟪𝒫(w)⟫ using I
  obtainₛ S_B, prod_B := ⟪w × B⟫ using I
  obtainₛ W_B, pow_B := ⟪𝒫(S_B)⟫ using I
  obtain ⟨τ_w, card_w, eq_w⟩ := ZFC.cardinal_rep_l I CM P_w
  obtain ⟨τ_B, card_B, eq_B⟩ := ZFC.cardinal_rep_l I CM W_B
  obtain ⟨μ, card_μ, le_w, le_B⟩ :
      ∃ μ, M.IsCardinal I μ ∧
        M.CardinalLessOrEqual I P_w μ ∧
        M.CardinalLessOrEqual I W_B μ := by
    rcases card_w.1.trichotomy Z.1 card_B.1
        (KP.difference_exists_d kp) (KP.intersection_exists_d kp τ_w τ_B) with
      heq | hlt | hgt
    · have hτ : τ_w = τ_B := Z.1.eq_of_same_members τ_w τ_B heq
      obtain ⟨fw, hfw⟩ := eq_w.symm Z I
      obtain ⟨fb, hfb⟩ := eq_B.symm Z I
      exact ⟨τ_B, card_B, ⟨fw, hτ ▸ hfw.1⟩, ⟨fb, hfb.1⟩⟩
    · obtain ⟨fw, hfw⟩ := eq_w.symm Z I
      obtain ⟨fb, hfb⟩ := eq_B.symm Z I
      obtain ⟨inc, hinc⟩ := ZF.exists_inclusionInjection Z I
        (card_B.1.transitive.memberSubset hlt)
      exact ⟨τ_B, card_B, ZF.exists_compositionInjection Z I hfw.1 hinc, ⟨fb, hfb.1⟩⟩
    · obtain ⟨fw, hfw⟩ := eq_w.symm Z I
      obtain ⟨fb, hfb⟩ := eq_B.symm Z I
      obtain ⟨inc, hinc⟩ := ZF.exists_inclusionInjection Z I
        (card_w.1.transitive.memberSubset hgt)
      exact ⟨τ_w, card_w, ⟨fw, hfw.1⟩, ZF.exists_compositionInjection Z I hfb.1 hinc⟩
  have ow := hw.isOrdinal kp
  obtain ⟨κ, card_κ, wκ, μκ⟩ : ∃ κ, M.IsCardinal I κ ∧ M.mem w κ ∧ M.mem μ κ := by
    rcases ow.trichotomy Z.1 card_μ.1
        (KP.difference_exists_d kp) (KP.intersection_exists_d kp w μ) with
      heq | hlt | hgt
    · obtain ⟨κ, card_κ, μκ⟩ := ZF.exists_cardinalAbove Z I card_μ.1
      exact ⟨κ, card_κ, Z.1.eq_of_same_members w μ heq ▸ μκ, μκ⟩
    · obtain ⟨κ, card_κ, μκ⟩ := ZF.exists_cardinalAbove Z I card_μ.1
      exact ⟨κ, card_κ, card_κ.1.transitive μ μκ w hlt, μκ⟩
    · obtain ⟨κ, card_κ, wκ⟩ := ZF.exists_cardinalAbove Z I ow
      exact ⟨κ, card_κ, wκ, card_κ.1.transitive w wκ μ hgt⟩
  exact ⟨P_w, S_B, W_B, μ, κ, pow_w, prod_B, pow_B, card_μ, card_κ, wκ, μκ, le_w, le_B⟩

/-! ## 2. Ground complement tree from `RQOrbitPoolData` + `Td_measured_projection_d` -/

/-- Ground-level uniform complementary trees `(T₀, T₁)` obtained from
`RQOrbitPoolData` and the measured-projection equivalence via
`rq_measured_complements_l`. -/
structure RQGroundComplement (Z : M.Models ZF)
    (w R A κ P U_t Q_tree Y_tree T₀ : M.Domain) where
  L : M.Domain
  e : M.Domain
  θ : M.Domain
  C : M.Domain
  J : M.Domain
  Λ : M.Domain
  H_tree : M.Domain
  R₀ : M.Domain
  T₁ : M.Domain
  words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w U_t L
  index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e L w
  budget : Rq_complement_budget_d Z w P U_t κ θ Λ J
  charts : Rq_pool_quotients_d Z w P θ U_t C J
  oΛ : M.IsOrdinal Λ
  pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) H_tree w Λ
  space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w H_tree R₀
  tree₁ : Tree_d R₀ T₁
  nodes₁ : ∀ b, M.mem b T₁ ↔
    M.mem b R₀ ∧ Rq_complement_node_d w P Q_tree T₀ U_t e θ J Λ b
  proj₀ : ∀ x, Fn0_d w w x →
    (Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w Q_tree Y_tree T₀ x ↔ M.mem x A)
  proj₁ : ∀ x, Fn0_d w w x →
    (Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w H_tree R₀ T₁ x ↔ ¬ M.mem x A)

/-- Convert `RQOrbitPoolData` + the `Td_measured_projection_d` equivalence into
a ground `RQGroundComplement` witness via `rq_measured_complements_l`. -/
theorem rq_ground_complement_of_pool
    (CM : M.Models ZFC)
    {w R A κ P U_t W τ Q_tree Y_tree T₀ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (d : RQNodeData (M := M) w R A κ)
    (oκ : M.IsOrdinal κ) (wκ : M.mem w κ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) U_t w)
    (power : M.IsPowerSetOf W w)
    (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) W τ)
    (τκ : M.mem τ κ)
    (pool : RQOrbitPoolData (M := M) (ω := w) (P := P) (U_t := U_t) d)
    (measured_iff : ∀ x, Fn0_d w w x →
      (M.mem x A ↔ Td_measured_projection_d w P Q_tree T₀ U_t x))
    (proj₀_iff : ∀ x, Fn0_d w w x →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w w Q_tree Y_tree T₀ x ↔
        M.mem x A)) :
    Nonempty (RQGroundComplement (ZFC.models_zf_l CM) w R A κ P U_t Q_tree Y_tree T₀) := by
  let Z := ZFC.models_zf_l CM
  have completePool : Rq_complete_pool_d w P κ U_t :=
    RQOrbitPoolData.toCompletePool (M := M) Z d oκ pool
  obtain ⟨L, e, θ, C, J, Λ, H_tree, R₀,
    words, index, budget, charts, oΛ, pair, space, build⟩ :=
    rq_measured_complements_l Z CM real.1 small power size oκ τκ wκ completePool
  obtain ⟨T₁, tree₁, nodes₁, proj₁_raw⟩ := build Q_tree T₀
  exact ⟨{
    L := L, e := e, θ := θ, C := C, J := J, Λ := Λ,
    H_tree := H_tree, R₀ := R₀, T₁ := T₁,
    words := words, index := index, budget := budget, charts := charts,
    oΛ := oΛ, pair := pair, space := space,
    tree₁ := tree₁, nodes₁ := nodes₁, proj₀ := proj₀_iff,
    proj₁ := fun x fx => (proj₁_raw x fx).trans (not_congr (measured_iff x fx).symm)
  }⟩

/-! ## 3. Common ordinal alphabet for `T₀` (on `P`) and `T₁` (on `Λ`) -/

/-- Embed an arbitrary alphabet `P` (using ZFC well-ordering via
`ZFC.cardinal_rep_l`) and an ordinal alphabet `Λ` into a single ordinal `H`,
together with the shared product `Y = w × H` and finite-sequence space
`F = Y^{<w}` required by `GroundPair`. -/
theorem exists_common_ordinal_alphabet
    (CM : M.Models ZFC) {w P Λ : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ) :
    let Z := ZFC.models_zf_l CM
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ (H Y F ι₀ ι₁ : M.Domain),
      M.IsOrdinal H ∧
      M.IsCartesianProduct I Y w H ∧
      Fseq_space_d I w Y F ∧
      M.IsSetInjectionFromTo I ι₀ P H ∧
      M.IsSetInjectionFromTo I ι₁ Λ H := by
  let Z := ZFC.models_zf_l CM
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  obtain ⟨η, card_η, eq_η⟩ := ZFC.cardinal_rep_l I CM P
  obtain ⟨f_P, hf_P⟩ := eq_η.symm Z I
  obtain ⟨H, oH, ηsub, Λsub⟩ :
      ∃ H, M.IsOrdinal H ∧ M.MemberSubset η H ∧ M.MemberSubset Λ H := by
    rcases card_η.1.trichotomy Z.1 oΛ
        (KP.difference_exists_d kp) (KP.intersection_exists_d kp η Λ) with
      heq | hlt | hgt
    · exact ⟨Λ, oΛ, fun a ha => (heq a).mp ha, fun _ h => h⟩
    · exact ⟨Λ, oΛ, oΛ.transitive.memberSubset hlt, fun _ h => h⟩
    · exact ⟨η, card_η.1, fun _ h => h, card_η.1.transitive.memberSubset hgt⟩
  obtain ⟨inc_η, hinc_η⟩ := ZF.exists_inclusionInjection Z I ηsub
  obtain ⟨ι₀, hι₀⟩ := ZF.exists_compositionInjection Z I hf_P.1 hinc_η
  obtain ⟨ι₁, hι₁⟩ := ZF.exists_inclusionInjection Z I Λsub
  obtain ⟨Y, pair⟩ := ZF.exists_cartesianProduct Z I w H
  obtain ⟨F, space⟩ := ZF.fseq_space_exists_l I Z hw Y
  exact ⟨H, Y, F, ι₀, ι₁, oH, pair, space, hι₀, hι₁⟩

/-! ## 4. Forcing extension complementarity & empty-poset `QComplements` -/

/-- In any countable generic extension `E` of `M` by `(B, U)` containing `b`,
the same ground trees `(T₀, T₁)` packaged in `RQGroundComplement` remain
exact complements on all reals of `E`. -/
theorem rq_complement_in_generic
    (CM : M.Models ZFC)
    {B U b w R A κ P U_t Q_tree Y_tree T₀ S_B W_B μ : M.Domain}
    {G : M.Domain → Prop}
    (O : Cond_order_d M B U B) (gen : Generic_d M B U B G) (hb : G b)
    {em : M.Domain → (extension_l M (ZFC.models_zf_l CM) B U B G).Domain}
    (ei : Function.Injective em)
    (ef : ∀ a x, (extension_l M (ZFC.models_zf_l CM) B U B G).mem x (em a) ↔
      ∃ d, M.mem d a ∧ em d = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B U B G t (em a))
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (wκ : M.mem w κ) (hμ : M.mem μ κ)
    (names : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) S_B w B)
    (power : M.IsPowerSetOf W_B S_B)
    (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) W_B μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) U_t w)
    (pool : Rq_complete_pool_d w P κ U_t)
    (gc : RQGroundComplement (ZFC.models_zf_l CM) w R A κ P U_t Q_tree Y_tree T₀)
    (suite : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Q_tree w P)
    (support : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w Q_tree Y_tree)
    (tree₀ : Tree_d Y_tree T₀)
    (measured_iff : ∀ x, Fn0_d w w x →
      (M.mem x A ↔ Td_measured_projection_d w P Q_tree T₀ U_t x)) :
    let Z := ZFC.models_zf_l CM
    let ZE := preserves_zf_l O Z gen
    let K := kp_pair_l (ZF.modelsKP ZE)
    ∀ x, Fn0_d (em w) (em w) x →
      (Tp_projection_d K (em w) (em w) (em gc.H_tree) (em gc.R₀) (em gc.T₁) x ↔
        ¬ Tp_projection_d K (em w) (em w) (em Q_tree) (em Y_tree) (em T₀) x) := by
  let Z := ZFC.models_zf_l CM
  obtain ⟨_V_t, _meas, _sc, lift⟩ :=
    rq_forcing_complements_l CM O gen hb ei ef ec hw oκ wκ hμ
      names power bound gc.words gc.index small pool gc.charts gc.budget gc.pair gc.space
  have truth : ∀ x, Fn0_d w w x →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w Q_tree Y_tree T₀ x ↔
        Td_measured_projection_d w P Q_tree T₀ U_t x) :=
    fun x fx => (gc.proj₀ x fx).trans (measured_iff x fx)
  dsimp only
  intro x fx
  exact (lift suite support tree₀ gc.nodes₁ truth x fx).2

/-- When the forcing poset `B` is empty, `QComplements` holds vacuously for
any pair of trees. -/
theorem qComplements_empty_poset
    {B U w Y F T₀' T₁' : M.Domain}
    (empty : ¬ ∃ b, M.mem b B) :
    QComplements (M := M) B U w Y F T₀' T₁' := by
  apply (qComplements_iff (M := M) B U w Y F T₀' T₁').mpr
  intro b hb _
  exact (empty ⟨b, hb⟩).elim

/-! ## 5. Reduction wrapper into `sound_of_treeBaire` -/

/-- Final Track 5 entry point into `sound_of_treeBaire`: supplies `Sound w R`
once every forcing poset `(B, U)` yields a `GroundPair` and `QComplements`
witness (built from `RQOrbitPoolData` and `RQGroundComplement`). -/
theorem sound_of_rq_treeBaire
    (CM : M.Models ZFC) {w R : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (build_treeBaire : ∀ A, M.MemberSubset A R →
      (∀ T, Represents (M := M) w R A T) →
      ∀ B U, Cond_order_d M B U B →
        ∃ (κ P U_t Q_tree Y_tree T₀ H Y F T₀' T₁' : M.Domain),
          M.IsOrdinal κ ∧ M.mem w κ ∧
          (∃ d : RQNodeData (M := M) w R A κ,
            Nonempty (RQOrbitPoolData (M := M) (ω := w) (P := P) (U_t := U_t) d)) ∧
          Nonempty (RQGroundComplement (ZFC.models_zf_l CM) w R A κ P U_t Q_tree Y_tree T₀) ∧
          M.IsOrdinal H ∧
          GroundPair (ZFC.models_zf_l CM) w R A H Y F T₀' T₁' ∧
          QComplements (M := M) B U w Y F T₀' T₁') :
    Sound (M := M) w R := by
  refine sound_of_treeBaire (M := M) CM real (fun A sub hrep B U ord => ?_)
  obtain ⟨_κ, _P, _U_t, _Q_tree, _Y_tree, _T₀, H, Y, F, T₀', T₁',
    _oκ, _wκ, _pool, _gc, oH, gp, qc⟩ := build_treeBaire A sub hrep B U ord
  exact ⟨H, Y, F, T₀', T₁', oH, gp, qc⟩

end UltimateL.Sealing.Measure
