import ColumnZhuReverseProduct
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

include CM in
theorem zhu_bg_natural_product {D Q R K w P:M.Domain}
    (B:ZhuLowBackground CM D Q R K)(wd:M.mem w D)
    (prod:M.IsCartesianProduct I P w w):M.mem P D:=by
  let N:=smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ:=ZFC.models_zf_l B.native
  let J:=kp_pair_l (ZF.modelsKP NZ)
  let w0:N.Domain:=⟨w,wd⟩
  obtain ⟨p,pp⟩:=ZF.exists_cartesianProduct NZ J w0 w0
  have ni:Function.Injective (Subtype.val:N.Domain→M.Domain):=fun _ _ h=>Subtype.ext h
  have nf:=smem_full_l I B.source B.transitive
  have pprod:M.IsCartesianProduct I p.val w w:=by
    change M.IsCartesianProduct I p.val w0.val w0.val
    exact image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) (Subtype.val:N.Domain→M.Domain) ni nf pp
  have eq:=Z.1.eq_of_same_members p.val P fun a=>(pprod a).trans (prod a).symm
  exact eq ▸ p.property

variable {w η C A : M.Domain} {Φ : List Lr_formula}
include CM in
/-- Reverse old-real membership for the SAME actual evaluated hull.
An arbitrary real of the high old-rank extension by a born bounded
prefix is already in a genuine later low stage. In particular the
original arbitrary name is never assumed to lie in that low stage. -/
theorem zhu_reverse_low_birth
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {L:M.Domain}(fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {n P R b P0 R0 K D0 y:M.Domain}(nw:M.mem n w)
    (old:Fp_stage_d Z w η n P R b)
    (pe:Rd_entry_d P P0 S.F0)
    (Bhigh:ZhuLowBackground CM D0 P0 R0 K)
    (wd:M.mem w D0)(dW:M.MemberSubset D0 S.W0)
    (born:ZhuLowBorn CM w η S.X S.W0 S.F0 K)
    (yHigh:M.mem y Bhigh.Y)(rel:ZhuNatRelation w y):
    ZhuLowBorn CM w η S.X S.W0 S.F0 y:=by
  obtain ⟨i,k,l,j,si,sj,iw,kw,lw,jw,sk,sl,sj',ni,B,KY,_⟩:=
    zhu_born_stage_pair CM S hw fn woodin inc nw born born
  have ij:M.mem i j:=by
    have kj:M.mem k j:=(sj' k).mpr (.inl sl.predecessor_mem)
    exact ((hw.isOrdinal (ZF.modelsKP Z)).mem jw).transitive k kj i sk.predecessor_mem
  -- directly use transitivity of the natural j
  have ijδ:=zhu_stage_mono CM hw fn woodin inc i j si.delta sj.delta ij si.edge sj.edge
  obtain ⟨wi,_,hwi,wiδ,ri,_,_,_⟩:=woodin i si.delta si.edge
  obtain ⟨wj,_,hwj,wjδ,rj,_,_,_⟩:=woodin j sj.delta sj.edge
  have wδi:M.mem w si.delta:=hwi.eq_l Z.1 hw ▸ wiδ
  have wδj:M.mem w sj.delta:=hwj.eq_l Z.1 hw ▸ wjδ
  have cut t κ (tn:M.mem t n)(tk:Rd_entry_d t κ η):M.mem κ si.delta:=
    zhu_stage_mono CM hw fn woodin inc t i κ si.delta (ni t tn) tk si.edge
  have pRank:=zhu_prefix_rank_bound CM hw old sj.rank rj.isLimitOrdinal ijδ ri.isCardinal.1 wδi nw cut
  obtain ⟨w0,wW,we⟩:=S.F0iso.function.2.1 w S.omegaIn
  have ws:M.MemberSubset w S.X:=fun r rw=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem rw
  have eqw:w=w0:=mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z)) ws (fun _ h=>h) ((S.F0read w w0).mp we).2
  have we':Rd_entry_d w w S.F0:=eqw.symm ▸ we
  obtain ⟨A1,A0,ae,ap,ap0⟩:=zhu_captured_product CM S hw we' we'
  have wv:=ZF.v_ordinal_mem_l I Z sj.rank wδj
  have aRank:=ZF.v_product_mem_l I Z sj.rank rj.isLimitOrdinal wv wv ap
  obtain ⟨Q1,Q0,qe,prod,prod0⟩:=zhu_captured_product CM S hw ae pe
  have qRank:=ZF.v_product_mem_l I Z sj.rank rj.isLimitOrdinal aRank pRank prod
  have aHigh:M.mem A0 D0:=zhu_bg_natural_product CM Bhigh wd ap0
  have ysub:M.MemberSubset y A0:=fun p py=>by
    obtain ⟨r,rw,s,sw,pair⟩:=rel p py
    exact (ap0 p).mpr ⟨r,rw,s,sw,pair⟩
  obtain ⟨Vote,vD,vtype,vread⟩:=zhu_bg_small_trace CM Bhigh aHigh yHigh ysub
  have vsub:M.MemberSubset Vote Q0:=fun p pv=>by
    obtain ⟨a,q,aa,qq,pair⟩:=vtype p pv
    exact (prod0 p).mpr ⟨a,aa,q,qq,pair⟩
  have vLow:M.mem Vote B.D:=zhu_low_all_subsets CM S hw sj.rank qRank B.rankEdge qe (dW _ vD) vsub
  have aLow:M.mem A0 B.D:=(S.F0iso.member A1 sj.rankSet A0 B.D ae B.rankEdge).mp aRank
  have gg:=ZhuLowBackground.ground_filter CM B.data.base
  have yLow:=zhu_bg_read_small_trace CM B.data.base (gg.1 _ aLow) (gg.1 _ vLow) KY vread
  exact zhu_low_stage_born CM iw jw ij B yLow

#print axioms zhu_reverse_low_birth
end UltimateL.RouteCol
