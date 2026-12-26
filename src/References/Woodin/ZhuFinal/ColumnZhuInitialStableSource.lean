import ColumnZhuCheckedCertFullImage
import UBEffectiveJointGeneric
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M Y:Structure.{0}}(Z:M.Models ZF)(CY:Y.Models ZFC)(i:FullMap M Y)
local_alias "W" => ZFC.models_zf_l CY
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KY" => ZF.modelsKP W
local_alias "J" => kp_pair_l KY
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000

/-- The actual successful original trace in the fixed full symmetric
collapse. One native analytic generic suffices to produce a stable
least and an earlier-coverage condition. The original class code
and the literal original x/f/g/E0 are retained throughout. -/
theorem zhu_gtg_initial_stable_source
    (all:∀a,Y.IsOrdinal a→∃b,M.IsOrdinal b∧i.map b=a)
    (count:∃f:Nat→Y.Domain,Function.Surjective f)
    {w R θ z H h F idx L A NP D b C μ P O Q V k τ x f g X:M.Domain}
    (eff:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C μ P O Q V k)
    (data:ZhuDecodedGoodData Z w R θ z)
    (code:ZhuGroundClassCode Z w R data.base.S' D b C μ z)
    (ad:AD_d I)(dc:Dc_d I w)(inf:LocalInfinityClause Z R)
    (top:M.mem F Q)(alltop:∀q,M.mem q Q→Rd_entry_d q F V)
    (name:EffDigitName Z w R F NP Q F τ)
    (sub:M.MemberSubset X R)(goal:GhFixedGoal (M:=Y) (i.map x) (i.map f) (i.map g) (i.map X) (i.map R)):
    ∃d:ZhuCheckedCertDeck Z w code.U z,
      ∃p:ZhuCheckedTraceParams W (zhu_checked_cert_full_image Z W i d all),
      p.H=i.map H∧p.h=i.map h∧p.R=i.map R∧
      ∃p0 β B,Y.mem p0 (i.map Q)∧
      ZhuStableLeast zhuCertTraceFormula (i.map Q) (i.map V) (i.map F) p0 (i.map τ) p.packet
        (i.map R) (i.map x) (i.map f) (i.map g) β B∧
      ZhuEarlierForce (i.map Q) (i.map V) (i.map F) p0 (i.map τ) p.packet:=by
  let ord:=image_cond_order_l K W.1 i.map i.inj i.full eff.qcond
  obtain ⟨enum,onto⟩:=count
  have btop0:Y.mem (i.map F) (i.map Q):=i.mem.mpr top
  obtain ⟨G,gen,pg⟩:=internal_generic_l ord enum onto btop0
    (fun eq=>KP.mem_irrefl_d KY (i.map Q) (eq ▸ btop0))
  let E:=extension_l Y W (i.map Q) (i.map V) (i.map Q) G
  let ZE:=preserves_zf_l ord W gen
  let KE:=ZF.modelsKP ZE
  let JE:=kp_pair_l KE
  have iyreal:∀r,Y.mem r (i.map R)→Y.IsSetFunctionFromTo J r (i.map w) (i.map w):=by
    intro r rr
    obtain ⟨r0,rr0,rfl⟩:=(i.full R r).mp rr
    exact image_function_l (hEN:=W.1) (hPN:=KP.exists_pair KY) i.map i.inj i.full ((eff.real.2 r0).mp rr0)
  have np0:=vp_npair_image W Z i eff.np
  -- Canonical analytic name in the actual full collapse is the checked image.
  obtain ⟨τ0,nm0⟩:=eff_digit_name_exists W (w:=i.map w) (R:=i.map R) (N:=i.map NP) (Q:=i.map Q) (b:=i.map F) btop0
  have τeq:i.map τ=τ0:=eff_digit_name_image W Z i (fun r rr=>(eff.real.2 r).mp rr) eff.np name nm0
  have name0:EffDigitName W (i.map w) (i.map R) (i.map F) (i.map NP) (i.map Q) (i.map F) (i.map τ):=τeq.symm ▸ nm0
  obtain ⟨j,G1,rg,gm,gy,G0,r,gs,gpos,rr,rd,cover,s,t,sg,tg,so,to,u,v,uv,vv,ur,vr⟩:=
    eff_joint_generic_of_ambient Z W W i (FullMap.identity Y) CY eff top name (i.mem.mpr top) name0
      iyreal np0 ord ord rfl rfl rfl rfl rfl rfl rfl rfl all (fun a oa=>⟨a,oa,rfl⟩) gen
  let e:=i.composed j
  let GY:=fun q:Y.Domain=>E.mem (j.map q) G1
  let E0:=extension_l Y W (i.map Q) (i.map V) (i.map Q) GY
  let Z0:=preserves_zf_l ord W gy
  obtain ⟨j0,jg,_⟩:=zhu_actual_checked_map W ord gy
  have tcomm c:t.map (j0.map c)=j.map c:=tg c _ (jg c)
  have allj a (oa:E.IsOrdinal a):∃b,Y.IsOrdinal b∧j.map b=a:=by
    obtain ⟨p,pg⟩:=gy.inhabited
    obtain ⟨em,ec,ef,ei,eo⟩:=check_map_ordinals_l ord W gy pg
    obtain ⟨a0,ae⟩:=to a oa
    have oa0:E0.IsOrdinal a0:=(KP.kp_ord_image_l (ZF.modelsKP Z0) KE t.map t.inj t.full).mpr (ae.symm ▸ oa)
    obtain ⟨b,ob,be⟩:=(eo a0).mp oa0
    have je:em b=j0.map b:=(gval_check_map_l ord W gy pg em ec b (j0.map b)).mp (jg b)
    exact ⟨b,ob,(tcomm b).symm.trans ((congrArg t.map (je.symm.trans be)).trans ae)⟩
  have alle a (oa:E.IsOrdinal a):∃b,M.IsOrdinal b∧e.map b=a:=by
    obtain ⟨a0,oa0,ae⟩:=allj a oa
    obtain ⟨b,ob,be⟩:=all a0 oa0
    exact ⟨b,ob,(congrArg j.map be).trans ae⟩
  let base:ZhuClassBase Z e w R data.base.S' D b C μ P O z G0:=
    ⟨eff.real,dc,eff.B,eff.ul,eff.cc,eff.cone,data.base.ordS',eff.ze,eff.pc,eff.order,gs,gpos⟩
  have CE:E.Models ZFC:=preserves_zfc_l ord CY gen
  have hwE:E.IsOmega (e.map w):=image_omega_kp_l e.map e.inj e.full Z KE eff.real.1
  obtain ⟨RE,realE⟩:=baire_exists_l JE ZE hwE
  have dcE:Dc_d JE (e.map w):=ZFC.dc_l JE CE hwE
  obtain ⟨d,p,pH,ph,pR,hit,earlier⟩:=zhu_actual_original_success Z ZE eff data base code rr rd alle realE dcE cover ad inf sub
  let d0:=zhu_checked_cert_full_image Z W i d all
  have low:=eff_game_frame_image W Z i eff.base
  have hf:=image_function_l (hEN:=W.1) (hPN:=KP.exists_pair KY) i.map i.inj i.full eff.hf
  have ho:Y.IsSetSurjectiveOnto J (i.map h) (i.map w) (i.map H):=by
    intro c ch
    obtain ⟨u,uh,rfl⟩:=(i.full H c).mp ch
    obtain ⟨n,nw,nu⟩:=eff.ho u uh
    exact ⟨i.map n,i.mem.mpr nw,(image_entry_iff_l i.map i.inj i.full (KP.exists_pair K) W.1 ..).mp nu⟩
  obtain ⟨p0,p0H,p0h,p0R⟩:=zhu_checked_trace_params_exists W d0 low.tr low.rud low.wh hf ho (R:=i.map R)
  have r0:E0.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z0)) v (j0.map (i.map w)) (j0.map (i.map w)):=by
    have rrp:Fn0_d (t.map (j0.map (i.map w))) (t.map (j0.map (i.map w))) (t.map v):=by
      rw [tcomm,vr];exact fn0_of_function_l KE rr
    exact fn0_function_l (ZF.modelsKP Z0) ((image_fn0_weak_iff_l (ZF.modelsKP Z0) ZE.1 t.map t.inj t.full).mpr rrp)
  have aa:p.H=j.map p0.H:=pH.trans (congrArg j.map p0H).symm
  have hh:p.h=j.map p0.h:=ph.trans (congrArg j.map p0h).symm
  have rR:p.R=j.map p0.R:=pR.trans (congrArg j.map p0R).symm
  have fixed:ZhuFixedWitness (i.map X) p0.R (i.map x) (i.map f) (i.map g):=
    p0R.symm ▸ ⟨(image_subset_iff_l i.map i.inj i.full).mpr sub,goal⟩
  have all0:∀a,E.IsOrdinal a→∃b:E0.Domain,E0.IsOrdinal b∧t.map b=a:=by
    intro a oa
    obtain ⟨b,be⟩:=to a oa
    exact ⟨b,(KP.kp_ord_image_l (ZF.modelsKP Z0) KE t.map t.inj t.full).mpr (be.symm ▸ oa),be⟩
  have nt:=name0.name
  have btop:Y.mem (i.map F) (i.map Q):=i.mem.mpr top
  have ttop:∀q,Y.mem q (i.map Q)→Rd_entry_d q (i.map F) (i.map V):=by
    intro q hq
    obtain ⟨q0,h0,rfl⟩:=(i.full Q q).mp hq
    exact (image_entry_iff_l i.map i.inj i.full (KP.exists_pair K) W.1 ..).mp (alltop q0 h0)
  have hhit:∃α,ZhuTraceFrame.Body ZE p α (e.map X):=by obtain ⟨α,_,h⟩:=hit;exact ⟨α,h⟩
  obtain ⟨⟨p1,β,B,pp,pg0,least⟩,earlier0⟩:=
    zhu_upper_original_stable Z W ZE e j d d0 alle allj rfl rr p p0 aa hh rR ord btop ttop nt gy j0 jg t tcomm
      all0 vv vr r0 realE dcE rfl fixed hhit earlier
  let ds:=p0.stableDeck W (i.map Q) (i.map V) (i.map F) (i.map F) (i.map τ)
    (i.map x) (i.map f) (i.map g) ord btop btop ttop nt
  let sg0:=zhu_checked_trace_generic W p0 (i.map Q) (i.map V) (i.map F) (i.map F) (i.map τ)
    (i.map x) (i.map f) (i.map g) ord btop btop ttop nt gy j0 jg v vv r0
  obtain ⟨p2,γ,B2,p2Q,_,le,er⟩:=zhu_stable_earlier_refine W ds sg0 pp pg0 least earlier0
  exact ⟨d,p0,p0H,p0h,p0R,p2,γ,B2,p2Q,p0R ▸ le,er⟩

#print axioms zhu_gtg_initial_stable_source
end UltimateL.RouteCol
