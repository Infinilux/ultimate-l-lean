import UltimateL_WoodinSteelNamedSharpDegree
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.Card.SmallEnumeration
/-! The very same measured marked blueprint works for all ordinal stretches in
the ZFC comparison ground. The comparison measurable automatically bounds
the true Baire carrier. No bound on its size or stretch-specific blueprint
is a hypothesis. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem measurable_bounds_baire {w R κ : M.Domain} (real : Baire_d I w R)
    (meas : Measurable_d I κ) :
    ∃ μ, M.IsInfiniteCardinal I w μ ∧ M.CardinalLessOrEqual I R μ ∧ M.mem μ κ := by
  obtain ⟨w',_,hw',wκ,_⟩ := meas.2
  obtain rfl := real.1.eq_l Z.1 hw'
  have reg := meas.regular_l I Z
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z meas.1.1
  have wV := ZF.v_ordinal_mem_l I Z rank wκ
  have rV := ZF.v_function_space_mem_l I Z rank reg.isLimitOrdinal wV (fun _ h => h) real.2
  obtain ⟨A,aV,rA,wA⟩ := v_joint_bound_l I rank rV wV
  obtain ⟨β,W,βκ,βw,aw⟩ := (ZF.v_unfold_l I Z rank A).mp aV
  obtain ⟨ξ,ξκ,bnd⟩ := ZFC.inaccessible_level_small_l I CM real.1 wκ reg (meas.strong_limit_l I CM) βκ βw
  obtain ⟨μ,g,μκ,card,bij⟩ := ZF.small_enumeration_l I Z meas.1 ξκ bnd
  obtain ⟨i,inv⟩ := (show M.Equinumerous I μ W from ⟨g,bij⟩).symm Z I
  have wr : M.MemberSubset w W := fun t h => aw t (wA t h)
  have rr : M.MemberSubset R W := fun t h => aw t (rA t h)
  obtainₛ j, ji := ⟪w ↪ W⟫ using I via wr
  obtainₛ k, ki := ⟪R ↪ W⟫ using I via rr
  exact ⟨μ,⟨card,ZF.exists_compositionInjection Z I ji inv.1⟩,
    ZF.exists_compositionInjection Z I ki inv.1,μκ⟩

theorem marked_blueprint_long {w R C S κ : M.Domain} (hw : M.IsOmega w)
    (meas : Measurable_d I κ) (ch : MeasuredNamedChart CM w R C S κ) :
    Cr_long_d CM w ch.B (fun x => M.mem x ch.D) := by
  obtain ⟨w',_,hw',wκ,_⟩ := meas.2
  obtain rfl := hw.eq_l Z.1 hw'
  have bx := ch.trans ch.B ch.weak.point
  have hx : M.MemberSubset ch.h ch.X := fun a ha => ch.ords a (ch.sub a ha)
  refine ⟨ch.Cw,ch.T,ch.weak.codes,ch.weak.labels,fun α oa => ?_⟩
  exact ⟨bl_types_l Z hw meas.1.1 oa ch.source ch.trans ch.weak bx hx ch.sub ch.family
      ch.blueprint ch.ind wκ ch.enum.1.1 ch.inc,
    bl_blueprint_rank_l CM hw meas.1 wκ oa ch.enum.1.1 ch.inc ch.source ch.trans ch.weak
      bx hx ch.sub ch.family ch.blueprint ch.ind⟩

end UltimateL.Intro.RankMarker.SteelCaseTwo
