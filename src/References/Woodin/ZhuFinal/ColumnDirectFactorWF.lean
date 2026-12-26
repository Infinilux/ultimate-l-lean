import UBRelativeOrdinalWF
import UBRelativeDegreeODChoice
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

/-- Actual membership quotient of arbitrary set factors is internally
well founded under countable completeness and DC. No ordinal-domain
or external well-foundedness hypothesis is used. -/
theorem vp_factor_membership_quotient {w D F V U X Q:M.Domain}
    (hw:M.IsOmega w) (dc:Dc_d J w) (ultra:Maximal_d (ℳ:=M) D U)
    (cc:FilterZF.Cc_d w D U) (secs:RelSectionSet D F V X) (quo:RelQuotient U X Q):
    ∃ L,Wf_rel_d Q L∧∀q r,Rd_entry_d q r L↔M.mem q Q∧M.mem r Q∧RelClassLt U q r := by
  obtainₛ L,_rel,law := ⟪q,r ∈ Q | RelClassLt(U,q,r)⟫ using J
  refine ⟨L,?_,law⟩
  intro B bsub bne
  apply Classical.byContradiction
  intro no
  obtainₛ Y,sy := ⟪g ∈ X | ∃ q ∈ B,g ∈ q⟫
  obtain ⟨q,qB⟩ := bne
  obtain ⟨g,gX,gq⟩ := (quo q).mp (bsub q qB)
  have gY := (sy g).mpr ⟨gX,q,qB,class_contains Z ultra.1 secs gX gq⟩
  obtainₛ P,_rel,rp := ⟪g,h ∈ Y | RelLt(U,h,g)⟫ using J
  have serial v (vY : M.mem v Y) : ∃ h,M.mem h Y ∧ Rd_entry_d v h P := by
    obtain ⟨_,q,qB,vq⟩ := (sy v).mp vY
    have qq := bsub q qB
    have below : ∃ r,M.mem r B ∧ Rd_entry_d r q L := by
      apply Classical.byContradiction
      intro absent
      exact no ⟨q,qB,fun r rB rq=>absent ⟨r,rB,rq⟩⟩
    obtain ⟨r,rB,rq⟩ := below
    have rQ := bsub r rB
    obtain ⟨h,hX,hr⟩ := (quo r).mp rQ
    have hr' := class_contains Z ultra.1 secs hX hr
    have hY := (sy h).mpr ⟨hX,r,rB,hr'⟩
    exact ⟨h,hY,(rp v h).mpr ⟨vY,hY,(classLt_read Z ultra.1 secs quo rQ qq hr' vq).mp
      ((law r q).mp rq).2.2⟩⟩
  obtain ⟨seq,sf,_,chain⟩ := dc Y P g gY serial
  exact relative_no_descending Z hw ultra cc secs (fun g gY => ((sy g).mp gY).1) sf
    (fun i j g h succ ig jh => ((rp g h).mp (chain i j g h succ ig jh)).2.2)

#print axioms vp_factor_membership_quotient
end UltimateL.RouteCol

