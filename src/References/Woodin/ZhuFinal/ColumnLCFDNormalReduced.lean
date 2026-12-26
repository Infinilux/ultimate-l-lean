import ColumnLCFDNormalStage
import ColumnLCFDVoteGood
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 12000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem normal_reduced {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p) (po:Ob_d q p')
    (good:Good 3 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c n a code F D f A V i α:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (ck:(hb_model_l Z q).mem E.base.T.κ c)
    (zκ:(hb_model_l Z q).mem E.base.z E.base.T.κ)
    (nw:(hb_model_l Z q).mem n E.base.v) (na:Fn0_d n c a) (ia:Rd_entry_d i α a)
    (codeR:(hb_model_l Z q).mem code E.base.B) (codeO:Ob_d p' code.val)
    (rank:LCTupleRank C E.base.D c code F) (asub:(hb_model_l Z q).MemberSubset a F)
    (ff:(hb_model_l Z q).IsSetFunctionFromTo I0 f D E.base.T.κ) (fo:Ob_d p' f.val)
    (domain:∀b,(hb_model_l Z q).mem b D↔Fn0_d n E.base.T.κ b)
    (Vread:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ code A V)
    (Vlarge:StrongStageLarge Z E.base c V)
    (reg:∀s,(hb_model_l Z q).mem s A→∀x y,Rd_entry_d s x f→Rd_entry_d i y s→(hb_model_l Z q).mem x y):
    ∃β fc tag H g Eq:(hb_model_l Z q).Domain,(hb_model_l Z q).mem β α∧
      (hb_model_l Z q).mem fc E.base.B∧LCEtaTag W E.base.v E.base.B E.base.z fc tag∧
      LCTupleRank C E.base.D c tag H∧
      (∀i,(hb_model_l Z q).mem i E.base.v→Rd_entry_d i β H)∧
      (hb_model_l Z q).IsSetFunctionFromTo I0 g E.base.T.κ E.base.T.κ∧
      LCClockEvalFunction C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f E.base.z g∧
      LCEqualSet C E.base.D E.base.T.H E.base.T.len E.base.Clock fc g Eq∧
      StrongStageLarge Z E.base c Eq:=by
  have in':=(na.bound_l ia).1
  have iw:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw i in'
  have iF:Rd_entry_d i α F:=by obtain ⟨p,pair,pa⟩:=ia;exact ⟨p,pair,asub p pa⟩
  obtain ⟨g,gf,gr,go⟩:=normal_eval_od Z E real ord xr deg pair so do' old nw ff zκ codeO fo
  have bound j (jv:(hb_model_l Z q).mem j V) (s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ j):∃v,Rd_entry_d s.a v g∧(hb_model_l Z q).mem v s.c:=by
    obtain ⟨F',b,v,y,rank',ba,bfn,bsub,bv,gv,iy,vy,vc⟩:=normal_stage_value Z E ff domain gr Vread reg in'
      (Vlarge.1 j jv) s jv
    exact ⟨v,gv,vc⟩
  obtain ⟨β,fc,Eq,pC,bc,fcr,rb,eb,el,pc,gc⟩:=actual_strong_normality Z E.base real ord xr deg pair so do' old po good space
    ct ck gf go Vlarge bound
  obtain ⟨tag,tagSpec⟩:=eta_tag_exists W E.base.real E.base.zw fcr
  obtain ⟨H,Hrank,Hconst⟩:=scalar_tuple Z E.base fcr tagSpec rb
  obtain ⟨B,bl,cmp⟩:=strong_tuple_compare_large Z E ct tagSpec.1 codeR Hrank rank
  obtain ⟨j,jj,jv,je,jb⟩:=source_claim_three Z E.base ct V Eq B Vlarge el bl
  obtain ⟨s⟩:=E.base.T.stage j jj
  obtain ⟨F',b,v,y,rank',ba,bfn,bsub,bv,gv,iy,vy,vc⟩:=normal_stage_value Z E ff domain gr Vread reg in' jj s jv
  obtain ⟨γ,v',rank'',av',eq⟩:=(equal_set_stage_read C E.base.T E.base.clockInj E.base.clockSpec jj s eb).mp je
  obtain rfl:=gf.1.2 s.a v v' gv av'
  subst γ
  obtain ⟨H',Hrank',Hconst'⟩:=scalar_tuple Z E.base fcr tagSpec rank''
  obtain ⟨L',F'',l',r',read⟩:=cmp j jb s
  obtain rfl:=strong_tuple_unique Z E Hrank' l'
  obtain rfl:=strong_tuple_unique Z E rank' r'
  have ba: (hb_model_l Z q).mem β α:=((read E.base.z E.base.zw i iw β α v y (Hconst E.base.z E.base.zw) iF
    (Hconst' E.base.z E.base.zw) iy).2).mpr vy
  exact ⟨β,fc,tag,H,g,Eq,ba,fcr,tagSpec,Hrank,Hconst,gf,gr,eb,el⟩
end
#print axioms normal_reduced
end UltimateL.RouteCol.LCFD
