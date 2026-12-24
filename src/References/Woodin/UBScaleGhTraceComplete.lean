import UBScaleGhAdapter
import UltimateL_WoodinGHTraceScaleJoin
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing UltimateL.Intro.WeakCollapse UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem gh_individually_ub_scale_l {w R B : M.Domain}
    (pc : Wd_proper_d J) (real : Baire_d J w R)
    (count : ∃ host : Nat → M.Domain, Function.Surjective host)
    (sub : M.MemberSubset B R) (ub : UniversalBaire (M:=M) w R B) :
    GhIndividuallyUBScale C w R B :=
  gh_source_certificate C pc real count sub ub

/-- The original repository conclusion is discharged with no additional
source assumptions: every set of reals in the principal seed model has
its actual Suslin tree in the *same* AD trace model. -/
theorem gh_trace_common_ad_scale_cover_l {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d J w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    let L := relativeModel Z S
    let D := relativeModel Z T
    let WD := la_model_zf_l T Z big.transitive
    let P := kp_pair_l (ZF.modelsKP WD)
    D.SatisfiesSentence Axioms.ad_axiom ∧
      ∃ e : FullMap L D, (∀ x, (e.map x).val = x.val) ∧ e.map (small.real Z) = big.real Z ∧
      ∀ B, L.MemberSubset B (small.real Z) → ∃ v θ Q F U : D.Domain,
        Baire_d P v (big.real Z) ∧ D.IsOrdinal θ ∧ D.IsCartesianProduct P Q v θ ∧ Fseq_space_d P v Q F ∧
          Tree_d F U ∧ ∀ x, Tp_projection_d P v v Q F U x ↔ D.mem x (e.map B) :=
  gh_trace_common_ad_scale_cover C count pc real top tr sub ub small big
    (fun _ s u => gh_individually_ub_scale_l C pc real count s u)

#print axioms gh_individually_ub_scale_l
#print axioms gh_trace_common_ad_scale_cover_l
end UltimateL.HODSeat.UBScaleSource
