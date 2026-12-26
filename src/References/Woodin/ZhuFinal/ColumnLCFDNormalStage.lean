import ColumnLCFDNormalEvalOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem normal_stage_value {n code D f g A V j i:(hb_model_l Z q).Domain}
    (ff:(hb_model_l Z q).IsSetFunctionFromTo I0 f D E.base.T.κ)
    (domain:∀b,(hb_model_l Z q).mem b D↔Fn0_d n E.base.T.κ b)
    (gf:LCClockEvalFunction C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f E.base.z g)
    (Vread:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ code A V)
    (reg:∀s,(hb_model_l Z q).mem s A→∀x y,Rd_entry_d s x f→Rd_entry_d i y s→(hb_model_l Z q).mem x y)
    (in':(hb_model_l Z q).mem i n)
    (jj:(hb_model_l Z q).mem j E.base.T.len)
    (s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ j)
    (jv:(hb_model_l Z q).mem j V):
    ∃F b v y,LCTupleRank C E.base.D s.c code F∧(hb_model_l Z q).mem b A∧Fn0_d n E.base.T.κ b∧
      (hb_model_l Z q).MemberSubset b F∧Rd_entry_d b v f∧Rd_entry_d s.a v g∧
      Rd_entry_d i y F∧(hb_model_l Z q).mem v y∧(hb_model_l Z q).mem v s.c:=by
  obtain ⟨F,rank,b,ba,bfn,bsub⟩:=(vote_set_stage_read C E.base.T jj s Vread).mp jv
  obtain ⟨v,vκ,bv⟩:=ff.2.2 b ((domain b).mpr bfn)
  obtain ⟨y,yκ,iy⟩:=bfn.2.1 i in'
  have iF:Rd_entry_d i y F:=by obtain ⟨e,pair,eb⟩:=iy;exact ⟨e,pair,bsub e eb⟩
  have vy:=reg b ba v y bv iy
  have yc:=(strong_tuple_type Z E rank).output_mem_of_pairMember iF
  have vc:=(E.base.T.oθ.mem s.cθ).transitive y yc v vy
  have gv:Rd_entry_d s.a v g:=(gf s.a v).mpr ⟨s.aκ,.inl ⟨j,jj,clock_entry_exact C E.base.T E.base.clockInj E.base.clockSpec jj s,
    s.e,s.c,s.U,F,b,s.at',rank,bfn,bsub,bv⟩⟩
  exact ⟨F,b,v,y,rank,ba,bfn,bsub,bv,gv,iF,vy,vc⟩

end
#print axioms normal_stage_value
end UltimateL.RouteCol.LCFD
