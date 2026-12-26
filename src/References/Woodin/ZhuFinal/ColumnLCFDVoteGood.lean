import ColumnLCFDVoteSetOD
import ColumnLCFDVoteIndependence
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3500000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

/-- Actual vote sets from a code at a one-good position. Every old
voted-on subset belongs to Hb_p and hence is OD at this position.
All existential alternative codes are eliminated by the same stopped
run, not by choosing new codes for successive decisions. -/
theorem vote_good_read {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c f F n a Y:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B)
    (rf:LCTupleRank C E.base.D c f F) (nw:(hb_model_l Z q).mem n E.base.v) (na:Fn0_d n c a)
    (af:(hb_model_l Z q).MemberSubset a F) (fo:Ob_d p' f.val) (yo:Ob_d p' Y.val):
    ∃V,LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ f Y V∧Ob_d p' V.val∧
      (LCVote C E.base.D E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len
        E.base.Tfin E.base.z E.base.o E.base.T.κ a Y↔StrongStageLarge Z E.base c V):=by
  have lift {b:M.Domain} (h:Ob_d p b):Ob_d p' b:=ob_trans_l Z old h
  have no:=strong_source_ordinal_od Z (q:=q) (p':=p') (E.base.real.1.members_areOrdinals (ZF.modelsKP W) n nw)
  have od7 : ∀i:Fin 7,Ob_d p' ([E.base.D,E.base.T.H,E.base.T.len,n,E.base.T.κ,f,Y].get i).val:=by
    intro i
    have cases:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6:=by omega
    rcases cases with h|h|h|h|h|h|h <;> subst i
    · exact lift E.base.dO
    · exact lift E.base.ho
    · exact lift E.base.lenO
    · exact no
    · exact lift E.base.κO
    · exact fo
    · exact yo
  obtain ⟨V,vr,vo⟩:=local_vote_set_od Z real ord xr deg pair so do' od7
  obtain ⟨Pay,pay,det⟩:=strong_source_det Z E.base real ord xr deg pair so do' old good space ct vo
  exact ⟨V,vr,vo,vote_selected_iff Z E ct fr rf nw na af vr pay det⟩

end
#print axioms vote_good_read
end UltimateL.RouteCol.LCFD
