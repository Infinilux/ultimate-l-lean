import ColumnLCFDVoteGood
import ColumnLCFDScalarBridge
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

theorem vote_prefix_exists {c f F n:(hb_model_l Z q).Domain}
    (nw:(hb_model_l Z q).mem n E.base.v)
    (ck:(hb_model_l Z q).mem c E.base.T.κ)
    (rf:LCTupleRank C E.base.D c f F):
    ∃b,Fn0_d n E.base.T.κ b∧(hb_model_l Z q).MemberSubset b F∧
      ∀j,(hb_model_l Z q).mem j n→∀β,Rd_entry_d j β b↔Rd_entry_d j β F:=by
  have ff:=strong_tuple_type Z E rf
  obtain ⟨b,res⟩:=ZF.exists_restriction W I0 F n
  have subw: (hb_model_l Z q).MemberSubset n E.base.v:=
    fun i ii=>(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw i ii
  have bf:=res.isSetFunctionFromTo ff subw
  have bfn:=fn0_of_function_l (ZF.modelsKP W) (bf.mono_target_l I0 (fun x xc=>
    (E.base.hart.1.mem E.base.T.kθ).transitive c ck x xc))
  exact ⟨b,bfn,(res0_of_restriction_l (ZF.modelsKP W) (fn0_of_function_l (ZF.modelsKP W) ff) res).1,
    fun j jn β=>(res.2 j β).trans ⟨And.right,fun h=>⟨jn,h⟩⟩⟩

theorem vote_prefix_unique {c f F n b b':(hb_model_l Z q).Domain}
    (rf:LCTupleRank C E.base.D c f F)
    (bf:Fn0_d n E.base.T.κ b) (bf':Fn0_d n E.base.T.κ b')
    (sub:(hb_model_l Z q).MemberSubset b F) (sub':(hb_model_l Z q).MemberSubset b' F):b=b':=by
  have ff:=strong_tuple_type Z E rf
  apply bf.ext_l W.1 bf'
  intro i ii
  obtain ⟨u,_,r,rp,rb⟩:=bf.2.1 i ii
  obtain ⟨v,_,r',rp',rb'⟩:=bf'.2.1 i ii
  have eq:=ff.1.2 i u v ⟨r,rp,sub r rb⟩ ⟨r',rp',sub' r' rb'⟩
  exact ⟨u,⟨r,rp,rb⟩,eq.symm ▸ (show Rd_entry_d i v b' from ⟨r',rp',rb'⟩)⟩

theorem vote_prefix_read {f n Y V i F b:(hb_model_l Z q).Domain}
    (ii:(hb_model_l Z q).mem i E.base.T.len)
    (s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ i)
    (rf:LCTupleRank C E.base.D s.c f F)
    (bf:Fn0_d n E.base.T.κ b) (sub:(hb_model_l Z q).MemberSubset b F)
    (vr:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ f Y V):
    (hb_model_l Z q).mem i V↔(hb_model_l Z q).mem b Y:=by
  refine (vote_set_stage_read C E.base.T ii s vr).trans ⟨?_,fun by'=>⟨F,rf,b,by',bf,sub⟩⟩
  rintro ⟨G,rg,b',bY,bf',sub'⟩
  obtain rfl:=strong_tuple_unique Z E rg rf
  exact (vote_prefix_unique Z E rg bf' bf sub' sub) ▸ bY

end
#print axioms vote_prefix_exists
#print axioms vote_prefix_unique
#print axioms vote_prefix_read
end UltimateL.RouteCol.LCFD
