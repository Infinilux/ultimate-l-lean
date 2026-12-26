import UBEffectiveAnalyticDense
import UBEffectiveZhuMeasure
import UBPointedFrameImage
import UBPointedPosetAbsolute
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate EffAnalyticAt / effAnalyticAt_m (R F N T y) in M using J :=
  ⟪∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t)⟫

set_predicate EffAnalyticOnly / effAnalyticOnly_m (w R H F N T) in M using J,Z.1 :=
  ⟪Tree_d(F,T)∧∀ c∈R,∃y∈R,(∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t))∧VpRudLe(w,H,c,y)⟫

set_predicate EffAnalyticIncl / effAnalyticIncl_m (R F N T U) in M using J :=
  ⟪∀y∈R,(∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t))→(∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,U,t))⟫

include Z in
theorem eff_analytic_poset {w R H F E L A N D b C P:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (base:EffGameBase Z w H F E L A)
    (np:Npair_d J w N)
    (positive:∀p,ZhuPositive (M:=M) b D C p↔EffPositive w R H p)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p):
    ∃Q O k,(∀T,M.mem T Q↔EffAnalyticOnly Z w R H F N T)∧
    (∀T U,Rd_entry_d T U O↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z R F N T U)∧
    M.IsSetFunctionFromTo J k Q P∧
    (∀T p,Rd_entry_d T p k→EffAnalyticBody Z R F N T p)∧
    (∀T U p q,Rd_entry_d T p k→Rd_entry_d U q k→(Rd_entry_d T U O↔M.MemberSubset p q))∧
    M.IsSetRelation J O∧
    ∀p,M.mem p P→∃T q,M.mem T Q∧Rd_entry_d T q k∧M.MemberSubset q p:=by
  obtainₛ Q,qr:=⟪T∈𝒫(F) | EffAnalyticOnly(w,R,H,F,N,T)⟫ using J
  have qlaw T : M.mem T Q↔EffAnalyticOnly Z w R H F N T:=
    (qr T).trans ⟨And.right,fun h=>⟨h.1.1,h⟩⟩
  obtainₛ O,orel,orr:=⟪T,U∈Q | EffAnalyticIncl(R,F,N,T,U)⟫ using J
  obtainₛ (point) k,kf,kr:=⟪T∈Q ↦ p∈P | EffAnalyticBody(R,F,N,T,p)⟫ using J
  case value=>
    intro T TQ
    obtain ⟨p,pb⟩:=eff_analytic_body_exists Z (R:=R) (F:=F) (N:=N) (T:=T)
    have pos:EffPositive w R H p:=by
      intro c cr
      obtain ⟨y,yr,yt,cy⟩:=((qlaw T).mp TQ).2 c cr
      exact ⟨y,yr,(pb y).mpr ⟨yr,yt⟩,cy⟩
    exact ⟨p,(pc p).mpr ⟨fun y yp=>((pb y).mp yp).1,(positive p).mpr pos⟩,
      pb,fun q qb=>Z.1.eq_of_same_members _ _ fun y=>(pb y).trans (qb y).symm⟩
  have body T p (tp:Rd_entry_d T p k):EffAnalyticBody Z R F N T p:=((kr T p).mp tp).2
  refine ⟨Q,O,k,qlaw,orr,kf,body,?_,orel.1,?_⟩
  · intro T U p q tp uq
    refine (orr T U).trans ⟨?_,?_⟩
    · rintro ⟨_,_,sub⟩ y yp
      obtain ⟨yr,yt⟩:=(body T p tp y).mp yp
      exact (body U q uq y).mpr ⟨yr,sub y yr yt⟩
    · intro sub
      exact ⟨kf.input_mem_of_pairMember tp,kf.input_mem_of_pairMember uq,
        fun y yr yt=>((body U q uq y).mp (sub y ((body T p tp y).mpr ⟨yr,yt⟩))).2⟩
  · intro p pp
    obtain ⟨T,q,tree,ar,sub,pos⟩:=eff_analytic_dense Z real ad base np ((positive p).mp ((pc p).mp pp).2)
    have tq:M.mem T Q:=(qlaw T).mpr ⟨tree,fun c cr=>by
      obtain ⟨y,yr,yq,cy⟩:=pos c cr
      exact ⟨y,yr,((ar y).mp yq).2,cy⟩⟩
    obtain ⟨u,up,tu⟩:=kf.2.2 T tq
    exact ⟨T,u,tq,tu,fun y yu=>sub y ((ar y).mpr ((body T u tu y).mp yu))⟩

#print axioms eff_analytic_poset
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
