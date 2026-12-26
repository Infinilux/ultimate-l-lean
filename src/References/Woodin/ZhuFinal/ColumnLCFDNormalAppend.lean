import ColumnLCFDNormalReduced
import ColumnLCFDGXFive
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 15000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

/-- The final finite-support extension in 5.34 uses all five real
game winners simultaneously, rather than comparing two independent
selected responses. -/
theorem normal_append_votes {c n m a b code F codeB FB D f A V i α β fc tag H g Eq Y Vb Pay:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ)
    (nw:(hb_model_l Z q).mem n E.base.v) (mw:(hb_model_l Z q).mem m E.base.v)
    (succ:(hb_model_l Z q).SuccessorOf m n)
    (na:Fn0_d n c a) (ia:Rd_entry_d i α a) (_nb:Fn0_d m c b)
    (ab:(hb_model_l Z q).MemberSubset a b) (nβ:Rd_entry_d n β b)
    (codeR:(hb_model_l Z q).mem code E.base.B) (rank:LCTupleRank C E.base.D c code F)
    (asub:(hb_model_l Z q).MemberSubset a F)
    (bcodeR:(hb_model_l Z q).mem codeB E.base.B) (brank:LCTupleRank C E.base.D c codeB FB)
    (bsub:(hb_model_l Z q).MemberSubset b FB)
    (ff:(hb_model_l Z q).IsSetFunctionFromTo I0 f D E.base.T.κ)
    (domain:∀b,(hb_model_l Z q).mem b D↔Fn0_d n E.base.T.κ b)
    (Vread:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ code A V)
    (Vlarge:StrongStageLarge Z E.base c V)
    (reg:∀s,(hb_model_l Z q).mem s A→∀x y,Rd_entry_d s x f→Rd_entry_d i y s→(hb_model_l Z q).mem x y)
    (fcr:(hb_model_l Z q).mem fc E.base.B) (tagSpec:LCEtaTag W E.base.v E.base.B E.base.z fc tag)
    (Hrank:LCTupleRank C E.base.D c tag H) (Hconst:∀i,(hb_model_l Z q).mem i E.base.v→Rd_entry_d i β H)
    (gf:(hb_model_l Z q).IsSetFunctionFromTo I0 g E.base.T.κ E.base.T.κ)
    (gread:LCClockEvalFunction C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f E.base.z g)
    (Eqread:LCEqualSet C E.base.D E.base.T.H E.base.T.len E.base.Clock fc g Eq)
    (Eqlarge:StrongStageLarge Z E.base c Eq)
    (Yread:∀s,(hb_model_l Z q).mem s Y↔Fn0_d m E.base.T.κ s∧En_graph_d n E.base.T.κ A f s)
    (Vbread:LCVoteSet C E.base.D E.base.T.H E.base.T.len m E.base.T.κ codeB Y Vb)
    (pay:LCGXPayoff W E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len Vb Pay)
    (det:Det_d I0 E.base.v E.base.B E.base.Tfin Pay):
    StrongStageLarge Z E.base c Vb:=by
  obtain ⟨B1,l1,cmp1⟩:=strong_tuple_compare_large Z E ct codeR bcodeR rank brank
  obtain ⟨B2,l2,cmp2⟩:=strong_tuple_compare_large Z E ct tagSpec.1 bcodeR Hrank brank
  have hZF:(hb_model_l Z q).Models ZF:=W
  have hKP:=ZF.modelsKP hZF
  obtainₛ Vc,vcr:=⟪j∈E.base.T.len | j∉Vb⟫
  rcases gx_determined_large C (z:=E.base.z) (o:=E.base.o) (fun j h=>((Vbread j).mp h).1) vcr pay det with yes|bad
  · exact yes
  · obtain ⟨j,jj,jv,je,j1,j2,jc⟩:=source_gx_five Z E.base ct Vlarge Eqlarge l1 l2 bad
    obtain ⟨s⟩:=E.base.T.stage j jj
    obtain ⟨F',a',v,y,rank',a'A,a'fn,a'sub,av,gv,iy,vy,vc⟩:=normal_stage_value Z E ff domain gread Vread reg (na.bound_l ia).1 jj s jv
    obtain ⟨γ,v',rank'',av',eq⟩:=(equal_set_stage_read C E.base.T E.base.clockInj E.base.clockSpec jj s Eqread).mp je
    obtain rfl:=gf.1.2 s.a v v' gv av'
    subst γ
    obtain ⟨H',Hrank',Hconst'⟩:=scalar_tuple Z E.base fcr tagSpec rank''
    obtain ⟨F'',FB',rF,rB,read1⟩:=cmp1 j j1 s
    obtain ⟨H'',FB'',rH,rB',read2⟩:=cmp2 j j2 s
    obtain rfl:=strong_tuple_unique Z E rank' rF
    obtain rfl:=strong_tuple_unique Z E Hrank' rH
    obtain rfl:=strong_tuple_unique Z E rB rB'
    have FBf:=strong_tuple_type Z E rB
    obtain ⟨b',b'rest⟩:=ZF.exists_restriction W I0 FB' m
    have b'fn':(hb_model_l Z q).IsSetFunctionFromTo I0 b' m s.c:=
      restrict_fn C (E.base.real.1.isOrdinal hKP) mw FBf b'rest
    have b'fn:Fn0_d m E.base.T.κ b':=(fn0_of_function_l hKP b'fn').mono_target_l ((E.base.T.oθ.mem E.base.T.kθ).transitive s.c s.cκ)
    have a'b':(hb_model_l Z q).MemberSubset a' b':=by
      intro p pa
      obtain ⟨i,inn,y,yκ,py⟩:=a'fn.1 p pa
      have iy':Rd_entry_d i y F':=⟨p,py,a'sub p pa⟩
      obtain ⟨δ,δc,iδ⟩:=na.2.1 i inn
      have iF:Rd_entry_d i δ F:=by obtain ⟨t,tp,ta⟩:=iδ;exact ⟨t,tp,asub t ta⟩
      have iB:Rd_entry_d i δ FB:=by obtain ⟨t,tp,ta⟩:=iδ;exact ⟨t,tp,bsub t (ab t ta)⟩
      have iw:=(E.base.real.1.isOrdinal hKP).transitive n nw i inn
      obtain ⟨δ',δ'c,iδ'⟩:=FBf.2.2 i iw
      have same:y=δ':=(read1 i iw i iw δ δ y δ' iF iB iy' iδ').1.mp rfl
      have im:(hb_model_l Z q).mem i m:=(succ i).mpr (.inl inn)
      have ib':Rd_entry_d i y b':=(b'rest.2 i y).mpr ⟨im,same.symm ▸ iδ'⟩
      obtain ⟨t,tp,tb⟩:=ib'
      exact ((I0).unique py tp).symm ▸ tb
    have nFB:Rd_entry_d n β FB:=by obtain ⟨p,pair,pb⟩:=nβ;exact ⟨p,pair,bsub p pb⟩
    obtain ⟨v0,v0c,nv0⟩:=FBf.2.2 n nw
    have same:v=v0:=(read2 E.base.z E.base.zw n nw β β v v0 (Hconst E.base.z E.base.zw) nFB
      (Hconst' E.base.z E.base.zw) nv0).1.mp rfl
    have nv:Rd_entry_d n v b':=(b'rest.2 n v).mpr ⟨succ.predecessor_mem,same.symm ▸ nv0⟩
    have yb':(hb_model_l Z q).mem b' Y:=(Yread b').mpr ⟨b'fn,a',a'A,a'b',v,ff.output_mem_of_pairMember av,av,nv⟩
    have b'FB:(hb_model_l Z q).MemberSubset b' FB':=by
      intro p pb
      obtain ⟨k,km,v,vκ,kp⟩:=b'fn.1 p pb
      obtain ⟨t,tp,tb⟩:=((b'rest.2 k v).mp ⟨p,kp,pb⟩).2
      exact ((I0).unique kp tp).symm ▸ tb
    exact (((vcr j).mp jc).2 ((vote_set_stage_read C E.base.T jj s Vbread).mpr ⟨FB',rB,b',yb',b'fn,b'FB⟩)).elim
end
#print axioms normal_append_votes
end UltimateL.RouteCol.LCFD
