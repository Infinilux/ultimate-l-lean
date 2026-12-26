import AvgTreeTracks
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

set_predicate AvgPrefixGood / avgPrefixGood_m (n Y F Kt b H d) in M using J,Z.1 :=
  ⟪∃ p G,Formula.satisfies_isRestriction_iff(p,b,n)∧
    Formula.satisfies_isRestriction_iff(G,H,n)∧AvgGoodAt(n,Y,F,Kt,p,G,d)⟫

theorem avg_prefix_measure {w D Λ U δ k B X Y F FB Kt T b H n:M.Domain}
    (hw:M.IsOmega w)(nw:M.mem n w)(ultra:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (bs:Fseq_space_d J w B FB)(bf:M.IsSetFunctionFromTo J b w B)
    (hf:M.IsSetFunctionFromTo J H w X)(sects:∀f,M.mem f X→M.IsSetFunctionFromTo J f D Λ)
    (rk:RelBoundedRank Z X U δ k)(rank:AvgRankAt b H k)
    (br:Branch_d FB T b)
    (law:∀p,M.mem p T↔M.mem p FB∧AvgNode w B Y F X U Kt k p):
    ∃A,M.mem A U∧∀d,M.mem d A↔M.mem d D∧AvgPrefixGood Z n Y F Kt b H d:=by
  obtainₛ p,pr:=⟪b ↾ n⟫ using J
  obtainₛ G,gr:=⟪H ↾ n⟫ using J
  have nwsub: M.MemberSubset n w:=(hw.isOrdinal K).transitive.memberSubset nw
  have pf:=pr.isSetFunctionFromTo bf nwsub
  have gf:=gr.isSetFunctionFromTo hf nwsub
  have pt:=br p ((bs p).mpr ⟨n,nw,pf⟩) ((ds_restrict_iff_l J pf bf.1).mp pr)
  obtain ⟨_,m,_,pf',H',hf',rank',C,cu,good⟩:=(law p).mp pt
  obtain rfl:=pf.2.1.eq Z.1 (fn0_function_l K pf').2.1
  have gj:=avg_rank_restrict Z pr gr rank
  obtain ⟨E,eu,eq⟩:=avg_rep_agrees Z hw nw ultra cc rk pf rank' gj
  obtain ⟨L,lu,lc,le⟩:=ultra.1.2.2.2 C E cu eu
  obtainₛ A,ar:=⟪d∈D | AvgPrefixGood(n,Y,F,Kt,b,H,d)⟫
  refine ⟨A,ultra.1.2.2.1 L A lu (fun d ld=>?_ ) (fun d da=>((ar d).mp da).1),ar⟩
  obtain ⟨t,dt,q,qF,qt,qf,read⟩:=good d (lc d ld)
  have new:=avg_local_transfer Z pf (fn0_function_l K hf') sects (eq d (le d ld)) read
  exact (ar d).mpr ⟨ultra.1.1 L lu d ld,p,G,pr,gr,t,dt,q,qF,qt,qf,new⟩

theorem avg_prefix_common {w D Λ U δ k B X Y F FB Kt T b H:M.Domain}
    (hw:M.IsOmega w)(ultra:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (bs:Fseq_space_d J w B FB)(bf:M.IsSetFunctionFromTo J b w B)
    (hf:M.IsSetFunctionFromTo J H w X)(sects:∀f,M.mem f X→M.IsSetFunctionFromTo J f D Λ)
    (rk:RelBoundedRank Z X U δ k)(rank:AvgRankAt b H k)
    (br:Branch_d FB T b)
    (law:∀p,M.mem p T↔M.mem p FB∧AvgNode w B Y F X U Kt k p):
    ∃A,M.mem A U∧∀d,M.mem d A→∀n,M.mem n w→AvgPrefixGood Z n Y F Kt b H d:=by
  obtainₛ (point) G,gf,gr:=⟪n∈w ↦ A∈U | ∀d,d∈A↔d∈D∧AvgPrefixGood(n,Y,F,Kt,b,H,d)⟫ using J
  case value=>
    intro n nw
    obtain ⟨A,au,ar⟩:=avg_prefix_measure Z hw nw ultra cc bs bf hf sects rk rank br law
    exact ⟨A,au,ar,fun C cr=>Z.1.eq_of_same_members _ _ (fun d=>(ar d).trans (cr d).symm)⟩
  obtain ⟨A,au,ar⟩:=avg_cc_intersection Z hw ultra cc gf
  refine ⟨A,au,?_⟩
  intro d da n nw
  obtain ⟨C,_,nc⟩:=gf.2.2 n nw
  exact (((gr n C).mp nc).2 d |>.mp (((ar d).mp da).2 n nw C nc)).2

theorem avg_left_projection {w B Y b H d q x:M.Domain}
    (bf:M.IsSetFunctionFromTo J b w B)(qf:M.IsSetFunctionFromTo J q w Y)
    (xp:M.IsLeftFunctionProjection J x b w w)(localAt:AvgLocalAt b H d q):
    M.IsLeftFunctionProjection J x q w w:=by
  refine ⟨xp.1,fun i a=>⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨m,r,im,mp⟩:=(xp.2 i a).mp ia
    obtain ⟨f,a',r',v,b',ih,mp',dv,bp,ib⟩:=localAt i m im
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M mp mp'
    exact ⟨b',v,ib,bp⟩
  · rintro ⟨b',v,ib,bp⟩
    obtain ⟨m,_,im⟩:=bf.2.2 i (qf.input_mem_of_pairMember ib)
    obtain ⟨f,a',r,v',u,ih,mp,dv,up,iu⟩:=localAt i m im
    obtain rfl:=qf.1.2 i u b' iu ib
    have eq:=kpair_injective_l M up bp
    exact (xp.2 i a).mpr ⟨m,r,im,eq.1 ▸ mp⟩

#print axioms avg_prefix_measure
#print axioms avg_prefix_common
#print axioms avg_left_projection
end UltimateL.RouteCol.AvgTree
