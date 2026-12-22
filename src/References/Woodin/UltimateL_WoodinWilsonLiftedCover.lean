import UltimateL_WoodinCommonSmallCover
import UltimateL_WoodinCommonTail
import UltimateL_CaptureImage
import YesMetaZFC.SetTheory.Stationary.CountableSharpGenericHull

/-! # Large probes use the lifted pair's covering bound

The old pair is required to cover forcings below its own bound only.
An actual elementary lower-stage map moves that first-order
assertion to its lifted bound. A probe large on the source side can
then be covered using the target pair and the target-to-outer
small-name comparison. No claim about original signs on newly
added probe reals is used here. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v w
variable {A : Structure.{u}} {B : Structure.{v}} {D : Structure.{w}}

section Syntax
variable {𝒞 : OrderedPairConvention} (i : 𝒞.Interpretation A) (ext : Extensional A)

attribute [local simp] cr_force_cover_fields_m_freeClosed in
set_predicate WilsonCoverBelow / wilsonCoverBelow_m (δ ω Y F T S) in A using i, ext :=
  ⟪∀ P U, Formula.satisfies_cardinalLess_iff(P,δ) → cond_order_sat_l(P,U,P) →
    cr_force_cover_sat_l(P,U,ω,Y,F,T,S)⟫

end Syntax

/-- This moves universal quantification over actual internal small
posets, not just the old posets in the range of the elementary map. -/
theorem wilson_cover_below_elementary (ZA : A.Models ZF) (ZB : B.Models ZF)
    {j : A.Domain → B.Domain} (el : Elementary A B j)
    {δ ω Y F T S : A.Domain}
    (cover : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) δ ω Y F T S) :
    WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZB)) (j δ) (j ω) (j Y) (j F) (j T) (j S) := by
  let ρ : Env A 6 := ⟨fun i => [δ,ω,Y,F,T,S].get i,fun _ => δ⟩
  let η := image_env_l j ρ
  let φ : Formula 1 6 := wilsonCoverBelow_m (𝒞 := kpair_convention_l)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have fc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have old : Formula.satisfies ρ φ := (wilsonCoverBelow_sat_l (kp_pair_l (ZF.modelsKP ZA)) ZA.1
    ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr cover
  exact (wilsonCoverBelow_sat_l (kp_pair_l (ZF.modelsKP ZB)) ZB.1
    η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    ((el φ fc ρ η (fun _ => rfl)).mpr old)

/-- Cover the actual outer probe by the lifted pair. The probe's size
is compared to j(δ) in the target, and to the realized name budget μ
for transfer to the outer model. There is no assumption that the old
pair covers the same large forcing. -/
theorem lifted_pair_covers_actual_common_probe
    (ZA : A.Models ZF) (CB : B.Models ZFC) (CD : D.Models ZFC)
    {j : A.Domain → B.Domain} (el : Elementary A B j)
    {δ ω Y F T S : A.Domain}
    (bound : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) δ ω Y F T S)
    (k : FullMap B D)
    {P U μ H : B.Domain} (O : Cond_order_d B P U P)
    (sizeBelow : B.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) P (j δ))
    (budget : B.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) (j ω) μ)
    (sizeSmall : B.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) P μ)
    (letters : B.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) (j Y) (j ω) H)
    (hw : A.IsOmega ω)
    (count : ∃ x : Nat → D.Domain, Function.Surjective x)
    (covered : SetCoveredStage k μ)
    {G : D.Domain → Prop} (g : Generic_d D (k.map P) (k.map U) (k.map P) G) :
    let E := extension_l D (ZFC.models_zf_l CD) (k.map P) (k.map U) (k.map P) G
    let OE := image_cond_order_l (ZF.modelsKP (ZFC.models_zf_l CB)) (ZFC.models_zf_l CD).1 k.map k.inj k.full O
    let ZE := preserves_zf_l OE (ZFC.models_zf_l CD) g
    ∀ (n : FullMap D E), (∀ x, Gval_d D (k.map P) (k.map U) (k.map P) G x (n.map x)) →
      ∀ x, Fn0_d (n.map (k.map (j ω))) (n.map (k.map (j ω))) x →
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
          (n.map (k.map (j ω))) (n.map (k.map (j ω))) (n.map (k.map (j Y)))
          (n.map (k.map (j F))) (n.map (k.map (j T))) x ∨
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZE))
          (n.map (k.map (j ω))) (n.map (k.map (j ω))) (n.map (k.map (j Y)))
          (n.map (k.map (j F))) (n.map (k.map (j S))) x := by
  intro E OE ZE n ng
  let ZB := ZFC.models_zf_l CB
  have high := wilson_cover_below_elementary ZA ZB el bound P U sizeBelow O
  obtain ⟨X,range⟩ := covered.setRange
  have cov := force_cover_up_small CB (ZFC.models_zf_l CD) k count range covered.cover (Elementary.omega el hw)
    budget sizeSmall O letters high
  exact cov.truth_l CD OE g n.map ng

#print axioms wilson_cover_below_elementary
#print axioms lifted_pair_covers_actual_common_probe

end UltimateL.Intro.WeakCollapse
