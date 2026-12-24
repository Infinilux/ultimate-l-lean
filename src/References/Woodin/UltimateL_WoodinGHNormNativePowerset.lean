import UltimateL_WoodinGHNormRealRank
import UltimateL_WoodinGHNormStageTagSupport
import UltimateL_WoodinGHRealSeed

/-! A positive actual tagged evaluator forces the existence *in its own
carrier* of the carrier's full set of subsets of the actual Baire space.
The carrier is only transitive and rud-closed; it need not satisfy KP
or Power Set. No external surjection is treated as an internal one. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

theorem gh_norm_positive_native_powerset {U w R r z t : M.Domain}
    (real : Baire_d J w R) (tr : M.TransitiveSet U) (rud : Rd_closed_d U)
    (ru : M.mem R U) (tu : M.mem t U) (rr : M.mem r R) (zr : M.mem z R)
    (pos : St_d U ghNormODRealRead_m (fun i=>[z,r,t].get i)) :
    ∃ P, M.mem P U ∧ ∀ A, M.mem A P ↔ M.mem A U ∧ M.MemberSubset A R := by
  obtain ⟨C,cu,wu,core⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨F,⟨_,fu,hit⟩,_,Y,edge,zy⟩ := (gh_norm_stage_cell_fixed Z tr rud wu tu
    (tr R ru r rr) (tr R ru z zr)).mp pos
  let nt : Nonempty {q // M.mem q U} := ⟨⟨w,wu⟩⟩
  obtain ⟨α,_,_,_,_,_,_,X,_,_,_,_,vr,_,_,_,_,loc,_⟩ :=
    (gh_native_decode_read Z tr nt rud ⟨t,tu⟩ ⟨F,fu⟩).mp hit
  obtain ⟨_,_,_,fx,_⟩ := loc
  have rank := gh_native_v_to_rank Z tr nt rud α X vr
  have trans := rank.transitive_l tr X.property
  have yx := (rd_entry_transitive_l trans fx edge).2
  have covers := gh_norm_real_subsets_native_rank Z real tr X.property rank yx zy zr
  obtain ⟨W,wu',tw,base,fields⟩ := rd_finite_enclosed_l K rud cu core.1 [X.val]
    (fun v hv => by
      have eq : v=X.val := by simpa using hv
      exact eq ▸ rd_transitive_enclosed_l K rud X.property trans)
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.subset .newest (.bound 1)
    delta0 := deltaₛ .atom _ _ _ }
  let ρ : Env M 1 := ⟨fun _=>R,fun _=>R⟩
  obtain ⟨P,pu,eq⟩ := rd_separation_l K rud tr wu' tw φ ρ (fun _=>base R core.2.1) (fields X.val (by simp))
  refine ⟨P,pu,fun A=>?_⟩
  have law : M.mem A P ↔ M.mem A X.val ∧ M.MemberSubset A R := by
    rw [eq];simp only [φ,schema_read,Formula.satisfies_subset_iff];rfl
  exact law.trans ⟨fun ⟨ax,ar⟩=>⟨tr X.val X.property A ax,ar⟩,fun ⟨au,ar⟩=>⟨covers A au ar,ar⟩⟩

#print axioms gh_norm_positive_native_powerset
end UltimateL.Intro.RankMarker
