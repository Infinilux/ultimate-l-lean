import UltimateL_WoodinKWFullFamily
import UltimateL_WoodinGHWoodinFullCollapse

/-! Obtain genuine generics for any specified bounded sequence collapse,
including over a point extension that need not itself be a relative HOD.
The exterior is only assumed to have the small-powers conclusion. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 520000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)
include small C

theorem gh_kw_full_collapse {v k D O : N.Domain} (vw : N.IsOmega v)
    (low : M.mem (e.map k) Ω)
    (space : Fseq_space_d I v k D) (order : Cond_order_d N D O D) :
    ∃ G, M.MemberSubset G (e.map D) ∧ Generic_d N D O D (fun a => M.mem (e.map a) G) := by
  have hw := (image_omega_kp_l e.map e.inj e.full W K vw)
  have space' := image_fseq_l W Z e.map e.inj e.full vw hw space
  have countD : M.CardinalLessOrEqual J (e.map D) w := by
    have ww := ZF.exists_inclusionInjection Z J (show M.MemberSubset w w from fun _ h => h)
    apply ZF.fseq_bound_l J Z small.nat ⟨ZF.omega_cardinal_l J Z small.nat,ww⟩
    · exact (small.one.2 (e.map k) (small.one.1.mem low)).mp low
    · simpa only [hw.eq_l Z.1 small.nat] using space'
  obtain ⟨a,empty,av⟩ := vw.1.1
  have af : Fn0_d a k a := ⟨fun x hx => (empty x hx).elim,fun i ii => (empty i ii).elim,
    fun i ii => (empty i ii).elim⟩
  have ab := (space a).mpr ⟨a,av,fn0_function_l (ZF.modelsKP W) af⟩
  obtain ⟨G,_,gb,hg⟩ := gh_kw_full_generic Z C e small order countD ab
  exact ⟨G,gb,hg⟩

#print axioms gh_kw_full_collapse
end UltimateL.Intro.RankMarker
