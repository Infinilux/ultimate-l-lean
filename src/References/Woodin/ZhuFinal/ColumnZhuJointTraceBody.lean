import ColumnZhuCertTraceImage
import ColumnZhuEffectiveFrame
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

structure ZhuTraceFrame (d:ZhuJointCertDeck M Z) where
  H:M.Domain
  h:M.Domain
  R:M.Domain
  eff:EffFrame Z d.w H h d.y

def ZhuTraceFrame.Body {d:ZhuJointCertDeck M Z}(p:ZhuTraceFrame Z d)(a X:M.Domain):Prop:=
  ZhuCertTraceBody Z d.w p.H p.h p.R d.NP d.one d.C d.F d.T d.rmap d.dmap d.y a X

structure ZhuTraceAlignment {d:ZhuJointCertDeck M Z}{d':ZhuJointCertDeck N W}
    (i:FullMap M E)(j:FullMap N E)(p:ZhuTraceFrame Z d)(q:ZhuTraceFrame W d'):Prop where
  H:i.map p.H=j.map q.H
  h:i.map p.h=j.map q.h
  R:i.map p.R=j.map q.R

include Z W ZE in
/-- Exact per-condition whole-trace transport. The source and target
contain the same generic real and fixed effective parameter frame.
The marked root at any counted actual index is forwarded using BAD;
the effective decoder is unique and the whole literal real trace
in the target is newly obtained by actual Separation. -/
theorem zhu_joint_trace_body (i:FullMap M E)(j:FullMap N E)
    (d:ZhuJointCertDeck M Z)(d':ZhuJointCertDeck N W)
    (bridge:ZhuJointCertBridge Z W ZE i j d d')
    (p:ZhuTraceFrame Z d)(q:ZhuTraceFrame W d')
    (same:ZhuTraceAlignment Z W i j p q)
    {a X:M.Domain}{a':N.Domain}(align:i.map a=j.map a')
    (small:E.CardinalLessOrEqual JE (j.map a') (j.map d'.w))
    (old:ZhuTraceFrame.Body Z p a X):
    ∃Y,ZhuTraceFrame.Body W q a' Y∧i.map X=j.map Y∧
      N.MemberSubset Y q.R∧∀Y',ZhuTraceFrame.Body W q a' Y'→Y'=Y:=by
  obtain ⟨b,F,bc,fe,xb⟩:=old
  obtain ⟨s,bs,sc⟩:=zhu_joint_cert_forward Z W ZE i j d d' bridge align small bc
  obtain ⟨S,C,a₀,D,F₀,v⟩:=eff_frame_enum Z p.eff
  obtain ⟨S',C',a₀',D',F₁,v'⟩:=eff_frame_enum W q.eff
  have comp:=eff_enum_witness_unique Z p.eff.tr fe (eff_enum_witness Z v)
  have x₀:=zhu_cert_trace_bits_congr comp xb
  have fw:=eff_frame_image W ZE j q.eff bridge.real.1
  obtain ⟨S₂,C₂,a₂,D₂,F₂,vE⟩:=eff_frame_enum ZE fw
  have f₁:j.map F₁=F₂:=eff_local_enum_image_eq W ZE j v' vE
  have f₀:i.map F₀=F₂:=by
    apply eff_local_enum_image_eq Z ZE i v
    rw [bridge.omega,same.H,same.h,bridge.y]
    exact vE
  obtain ⟨Y,yb⟩:=zhu_cert_trace_bits_exists W d'.w q.R F₁ s
  have xE:=zhu_cert_trace_bits_image Z ZE i x₀
  have yE:=zhu_cert_trace_bits_image W ZE j yb
  rw [bridge.omega,same.R,f₀,←bs] at xE
  rw [f₁] at yE
  have xy:i.map X=j.map Y:=ZE.1.eq_of_same_members _ _ fun u=>(xE u).trans (yE u).symm
  have cfE:=zhu_global_cert_frame_image W ZE j d'.frame
  have npE:=zhu_npair_image W ZE j d'.np
  have fsE:=image_fseq_l W ZE j.map j.inj j.full d'.hw bridge.real.1 d'.words
  have eqE:=zhu_bad_pack_equal ZE cfE bridge.badEq bridge.real.1 npE fsE (j.map d'.y)
  have eq r t (rhit:ZhuJointCertDeck.Hit W d' r a') (thit:ZhuJointCertDeck.Hit W d' t a'):r=t:=
    j.inj (eqE (j.map r) (j.map t) (j.map a')
      (zhu_global_cert_rank_image W ZE j d'.frame rhit)
      (zhu_global_cert_rank_image W ZE j d'.frame thit))
  have hit:ZhuTraceFrame.Body W q a' Y:=⟨s,F₁,sc,eff_enum_witness W v',yb⟩
  exact ⟨Y,hit,xy,fun r ry=>((yb r).mp ry).1,
    fun Y' yes=>zhu_cert_trace_body_unique W q.eff.tr eq yes hit⟩

#print axioms zhu_joint_trace_body
end UltimateL.RouteCol
