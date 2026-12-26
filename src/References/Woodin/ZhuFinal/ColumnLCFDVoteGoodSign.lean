import ColumnLCFDVoteScalarSign
import ColumnLCFDGoodTuple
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

theorem scalar_good_vote_sign {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (good:Good 2 S w d T0 p) (space:Fseq_space_d I w w T0)
    {c α n z a Y:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (ac:(hb_model_l Z q).mem α c)
    (nw:(hb_model_l Z q).mem n E.base.v) (ze:∀i,¬(hb_model_l Z q).mem i z)
    (succ:(hb_model_l Z q).SuccessorOf n z)
    (na:Fn0_d n c a) (za:Rd_entry_d z α a)
    (yo:Ob_d p Y.val)
    (yr:∀b,(hb_model_l Z q).mem b Y↔Fn0_d n E.base.T.κ b∧∃β,(hb_model_l Z q).mem β E.target∧Rd_entry_d z β b):
    LCVote C E.base.D E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len
       E.base.Tfin E.base.z E.base.o E.base.T.κ a Y↔(hb_model_l Z q).mem α E.target:=by
  obtain ⟨f,Sel,pC,fr,sc,sf,rank,pp,gnew⟩:=strong_source_good_rank Z E.base real ord xr deg pair so do'
    (ob_parameter_l Z p) ct ac 1 good
  have old:Ob_d pC p:=(ordered_pair_ob Z pp).1
  have fo:Ob_d pC f.val:=(ordered_pair_ob Z pp).2
  have lift {b:M.Domain} (h:Ob_d p b):Ob_d pC b:=ob_trans_l Z old h
  obtain ⟨code,tag,codeO⟩:=local_eta_tag_od Z real ord xr deg pair (lift so) (lift do') E.base.real E.base.zw fr
    (lift E.base.vo) (lift E.base.bo) (lift E.base.zo) fo
  obtain ⟨F,rF,fc⟩:=scalar_tuple Z E.base fr tag rank
  have af:(hb_model_l Z q).MemberSubset a F:=by
    intro r ra
    obtain ⟨j,jn,β,_,pr⟩:=na.1 r ra
    have eq:j=z:=((succ j).mp jn).elim (fun h=>(ze j h).elim) (W.1.eq_of_same_members j z)
    subst j
    have zw: (hb_model_l Z q).mem z E.base.v:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw z succ.predecessor_mem
    have eβ:β=α:=(fn0_function_l (ZF.modelsKP W) na).1.2 z β α ⟨r,pr,ra⟩ za
    obtain ⟨r',pr',rf⟩:=fc z zw
    exact (kpair_unique_l L W.1 (eβ ▸ pr) pr').symm ▸ rf
  obtain ⟨V,vr,vo,iff⟩:=vote_good_read Z E real ord xr deg pair (lift so) (lift do') old gnew space
    ct tag.1 rF nw na af codeO (lift yo)
  obtain ⟨Pay,pay,det⟩:=strong_source_det Z E.base real ord xr deg pair (lift so) (lift do') old gnew space ct vo
  exact iff.trans (scalar_vote_sign Z E ct fr rank tag nw ze succ yr vr pay det)

end
#print axioms scalar_good_vote_sign
end UltimateL.RouteCol.LCFD
