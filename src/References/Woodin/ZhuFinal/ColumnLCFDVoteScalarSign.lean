import ColumnLCFDVoteGood
import ColumnLCFDScalarBridge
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

/-- The selected singleton code reflects the literal T sign, with its
finite support sampled at actual stages of the old stopped run. -/
theorem scalar_vote_stage_sign {c f code α n z Y V:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B)
    (rank:LCProxyCodeRank C E.base.D c f α)
    (tag:LCEtaTag W E.base.v E.base.B E.base.z f code)
    (nw:(hb_model_l Z q).mem n E.base.v) (ze:∀i,¬(hb_model_l Z q).mem i z)
    (succ:(hb_model_l Z q).SuccessorOf n z)
    (yr:∀b,(hb_model_l Z q).mem b Y↔Fn0_d n E.base.T.κ b∧∃β,(hb_model_l Z q).mem β E.target∧Rd_entry_d z β b)
    (vr:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ code Y V):
    ∃B,StrongStageLarge Z E.base c B∧∀i,(hb_model_l Z q).mem i B→
      ((hb_model_l Z q).mem i V↔(hb_model_l Z q).mem α E.target):=by
  obtain ⟨B,bl,read⟩:=scalar_sign_large Z E ct fr rank
  refine ⟨B,bl,?_⟩
  intro i ib
  have ii:=bl.1 i ib
  obtain ⟨s⟩:=E.base.T.stage i ii
  obtain ⟨β,rb,sign⟩:=read i ib s
  have βc:(hb_model_l Z q).mem β s.c:=by
    obtain ⟨D0,ext,w',R,θ,A,P,a,b,t,u,extra,Top,T,Qf,Jf,N,G,pad,pkt,md,ct,ic,cn,sc,rd⟩:=rb
    exact ic
  have βκ:= (E.base.hart.1.mem E.base.T.kθ).transitive s.c s.cκ β βc
  obtain ⟨F,rF,fc⟩:=scalar_tuple Z E.base fr tag rb
  have ff:=strong_tuple_type Z E rF
  have zw:(hb_model_l Z q).mem z E.base.v:=
    (E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw z succ.predecessor_mem
  have one j (jn:(hb_model_l Z q).mem j n):j=z:=((succ j).mp jn).elim
    (fun h=>(ze j h).elim) (W.1.eq_of_same_members j z)
  refine (vote_set_stage_read C E.base.T ii s vr).trans ⟨?_,?_⟩
  · rintro ⟨G,rg,b,by',bf,sub⟩
    obtain rfl:=strong_tuple_unique Z E rg rF
    obtain ⟨δ,δt,r,pr,rb⟩:=((yr b).mp by').2
    have ez:=ff.1.2 z δ β ⟨r,pr,sub r rb⟩ (fc z zw)
    exact sign.mpr (ez ▸ δt)
  · intro at'
    obtain ⟨b,bf,br⟩:=ZF.exists_constantFunction W I0 (source:=n) βκ
    have fn:=fn0_of_function_l (ZF.modelsKP W) bf
    have zβ:Rd_entry_d z β b:=(br z β).mpr ⟨succ.predecessor_mem,rfl⟩
    refine ⟨F,rF,b,(yr b).mpr ⟨fn,β,sign.mp at',zβ⟩,fn,?_⟩
    intro r rB
    obtain ⟨j,jn,γ,_,pr⟩:=fn.1 r rB
    have jz:=one j jn
    subst j
    have eq:=bf.1.2 z γ β ⟨r,pr,rB⟩ zβ
    obtain ⟨r',pr',fr'⟩:=fc z zw
    exact (kpair_unique_l L W.1 (eq ▸ pr) pr').symm ▸ fr'

theorem scalar_vote_sign {c f code α n z Y V Pay:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B)
    (rank:LCProxyCodeRank C E.base.D c f α)
    (tag:LCEtaTag W E.base.v E.base.B E.base.z f code)
    (nw:(hb_model_l Z q).mem n E.base.v) (ze:∀i,¬(hb_model_l Z q).mem i z)
    (succ:(hb_model_l Z q).SuccessorOf n z)
    (yr:∀b,(hb_model_l Z q).mem b Y↔Fn0_d n E.base.T.κ b∧∃β,(hb_model_l Z q).mem β E.target∧Rd_entry_d z β b)
    (vr:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ code Y V)
    (pay:LCGXPayoff W E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len V Pay)
    (det:Det_d I0 E.base.v E.base.B E.base.Tfin Pay):
    StrongStageLarge Z E.base c V↔(hb_model_l Z q).mem α E.target:=by
  obtain ⟨B,bl,br⟩:=scalar_vote_stage_sign Z E ct fr rank tag nw ze succ yr vr
  refine ⟨?_,?_⟩
  · intro vl
    obtain ⟨i,_,ib,iv,_⟩:=source_claim_three Z E.base ct B V V bl vl vl
    exact (br i ib).mp iv
  · intro at'
    exact gx_large_superset C (source_claim_three Z E.base ct) bl (fun i ib=>(br i ib).mpr at')
      (fun i iv=>((vr i).mp iv).1) pay det

end
#print axioms scalar_vote_stage_sign
#print axioms scalar_vote_sign
end UltimateL.RouteCol.LCFD
