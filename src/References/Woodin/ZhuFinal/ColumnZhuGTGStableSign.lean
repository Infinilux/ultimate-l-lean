import ColumnZhuGTGActualJoint
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N O:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(V:O.Models ZF)
set_option maxHeartbeats 7500000

include V in
/-- Exact fixed finite query sign in the two genuine continuations.
The stable minimum is preserved from the original order using the
joint forward theorem, including the literal old real-set value.
No reverse order exhaustiveness, and no full ambient diagram
elementarity, is asserted. -/
theorem zhu_gtg_stable_sign (i:FullMap M O)(j:FullMap N O)
    (d:ZhuGTGGroundDeck M Z)(d':ZhuGTGGroundDeck N W)
    (R:i.map d.tr.R=j.map d'.tr.R)(x:i.map d.x=j.map d'.x)(f:i.map d.f=j.map d'.f)(g:i.map d.g=j.map d'.g)
    {β X:M.Domain}{β':N.Domain}(be:i.map β=j.map β')
    (least:ZhuDeckLeast zhuCertTraceFormula d.stable β X)
    (forward:∀q,Below_d N d'.P d'.L d'.P q d'.p→
      ∃v:ZhuStableJointCase Z W i j d.stable d'.stable β',v.G' q∧ZhuGTGSourceBad v∧ZhuGTGTargetBad v)
    (reverse:∀q,Below_d M d.P d.L d.P q d.p→
      ∃v:ZhuStableJointCase Z W i j d.stable d'.stable β',v.G q∧ZhuGTGSourceBad v∧ZhuGTGTargetBad v)
    {a:Fin 18→M.Domain}{a':Fin 18→N.Domain}{deck u free:M.Domain}{deck' u' free':N.Domain}
    (pack:Rt_tuple_d a deck)(pack':Rt_tuple_d a' deck')
    (pins:ZhuStableInnerPins Z a d.stable)(pins':ZhuStableInnerPins W a' d'.stable)
    (uu:i.map u=j.map u'):
    (Formula.satisfies (⟨fun t=>[d.tr.R,deck,u].get t,fun _=>free⟩:Env M 3) zhuStableInnerFormula↔
      Formula.satisfies (⟨fun t=>[d'.tr.R,deck',u'].get t,fun _=>free'⟩:Env N 3) zhuStableInnerFormula) ∧
    ∃B,i.map X=j.map B∧ZhuDeckLeast zhuCertTraceFormula d'.stable β' B:=by
  obtain ⟨B,bE,yes⟩:=zhu_stable_joint_minimum Z W V i j d.stable d'.stable R x f g be least
    (fun q qp=>by obtain ⟨v,vq,_,_⟩:=forward q qp;exact ⟨v,vq⟩)
    (fun q qp=>by obtain ⟨v,vq,_,_⟩:=reverse q qp;exact ⟨v,vq⟩)
  have below:Below_d M d.P d.L d.P d.p d.p:=⟨d.pp,(fun e=>KP.mem_irrefl_d (ZF.modelsKP Z) d.P (e ▸ d.pp)),d.ord.1 d.p d.pp⟩
  obtain ⟨v,_,⟨b0⟩,⟨b1⟩⟩:=reverse d.p below
  have l:=zhu_stable_inner_actual_bit Z d.stable v.src v.sp b0 pack pins least u free
  have r:=zhu_stable_inner_actual_bit W d'.stable v.tgt v.tp b1 pack' pins' yes u' free'
  have align:M.mem u X↔N.mem u' B:=by
    apply i.mem.symm.trans
    rw [uu,bE]
    exact j.mem
  exact ⟨l.trans (align.trans r.symm),B,bE,yes⟩

#print axioms zhu_gtg_stable_sign
end UltimateL.RouteCol
