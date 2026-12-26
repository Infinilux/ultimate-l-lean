import ColumnLCFDVoteOldRead
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "N" => hb_model_l Z p
local notation "V" => hb_model_zf_l Z p
local notation "I0" => kp_pair_l (ZF.modelsKP W)
local notation "IN" => kp_pair_l (ZF.modelsKP V)
variable (src:LocalStrongSource Z q p S w d T0) {po:Ob_d q p} {c:(hb_model_l Z q).Domain}
variable (F:ActualVoteFamily Z src po c)
theorem vote_tuple_old {n:(hb_model_l Z p).Domain}
    (nw:(hb_model_l Z p).mem n F.w0) {b:(hb_model_l Z q).Domain}
    (bf:Fn0_d ((lcVoteHODMap Z po).map n) src.T.κ b):
    ∃b0:(hb_model_l Z p).Domain,(lcVoteHODMap Z po).map b0=b∧Fn0_d n F.k0 b0:=by
  let j:=lcVoteHODMap Z po
  have ωL:(hb_model_l Z q).IsOmega (j.map F.w0):=F.wEq.symm ▸ src.real.1
  have sp:Fseq_space_d I0 src.v src.T.κ (j.map F.small):=
    by
      have s0:=image_fseq_l V W j.map j.inj j.full F.wo ωL F.smallSpec
      have s1:Fseq_space_d I0 src.v (j.map F.k0) (j.map F.small):=Eq.mp (congrArg (fun u=>Fseq_space_d I0 u (j.map F.k0) (j.map F.small)) F.wEq) s0
      exact Eq.mp (congrArg (fun u=>Fseq_space_d I0 src.v u (j.map F.small)) F.kEq) s1
  have nL:(hb_model_l Z q).mem (j.map n) src.v:=F.wEq ▸ (lcVoteHODMap Z po).mem.mpr nw
  have bs:(hb_model_l Z q).mem b (j.map F.small):=(sp b).mpr ⟨j.map n,nL,fn0_function_l (ZF.modelsKP W) bf⟩
  obtain ⟨b0,b0s,rfl⟩:=(j.full F.small b).mp bs
  exact ⟨b0,rfl,(vote_old_fn Z (po:=po)).mpr (F.kEq.symm ▸ bf)⟩

variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)
theorem vote_local_prefix {i n f A:(hb_model_l Z q).Domain}
    (s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ i)
    (nw:(hb_model_l Z q).mem n E.base.v)
    (rank:LCTupleRank C E.base.D s.c f A):
    ∃b,Fn0_d n E.base.T.κ b∧(hb_model_l Z q).MemberSubset b A:=by
  have af:=strong_tuple_type Z E rank
  obtain ⟨b,rest⟩:=ZF.exists_restriction W I0 A n
  have sub:(hb_model_l Z q).MemberSubset n E.base.v:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive.memberSubset nw
  have bf:=rest.isSetFunctionFromTo af sub
  have κord:=E.base.hart.1.mem E.base.T.kθ
  have cb:(hb_model_l Z q).MemberSubset s.c E.base.T.κ:=κord.transitive.memberSubset s.cκ
  have bn:=fn0_of_function_l (ZF.modelsKP W) bf
  refine ⟨b,⟨?_,?_,?_⟩,?_⟩
  · intro r rb
    obtain ⟨i,in',α,ac,rp⟩:=bn.1 r rb
    exact ⟨i,in',α,cb α ac,rp⟩
  · intro i in'
    obtain ⟨α,ac,ia⟩:=bn.2.1 i in'
    exact ⟨α,cb α ac,ia⟩
  · intro i _ α _ β _ ia ib
    exact bf.1.2 i α β ia ib
  · intro x xn
    obtain ⟨i,α,xp⟩:=rest.1 x xn
    obtain ⟨y,yp,ym⟩:=((rest.2 i α).mp ⟨x,xp,xn⟩).2
    exact kpair_unique_l L W.1 yp xp ▸ ym
end
#print axioms vote_tuple_old
#print axioms vote_local_prefix
end UltimateL.RouteCol.LCFD


