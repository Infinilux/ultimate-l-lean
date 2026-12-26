import ColumnZhuRankFiber
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate ZhuTrackDrop / zhuTrackDrop_m (v q) in M :=
  ⟪∃a p k h,kpair0_sat_l(v,a,k)∧kpair0_sat_l(k,p,h)∧kpair0_sat_l(q,a,p)⟫
set_predicate ZhuTrackRank / zhuTrackRank_m (v h) in M :=
  ⟪∃a p k,kpair0_sat_l(v,a,k)∧kpair0_sat_l(k,p,h)⟫
set_predicate ZhuTrackDiag / zhuTrackDiag_m (q d) in M :=
  ⟪∃a p l,kpair0_sat_l(q,a,p)∧kpair0_sat_l(p,d,l)⟫

structure ZhuRankTrackFrame (w Λ P Q β A Y drop hmap dmap:M.Domain):Prop where
  pairP:M.IsCartesianProduct J P w Λ
  pairQ:M.IsCartesianProduct J Q w P
  pairA:M.IsCartesianProduct J A P β
  pairY:M.IsCartesianProduct J Y w A
  dropFn:M.IsSetFunctionFromTo J drop Y Q
  rankFn:M.IsSetFunctionFromTo J hmap Y β
  diagFn:M.IsSetFunctionFromTo J dmap Q w
  dropRead:∀v q,Rd_entry_d v q drop↔M.mem v Y∧ZhuTrackDrop v q
  rankRead:∀v h,Rd_entry_d v h hmap↔M.mem v Y∧ZhuTrackRank v h
  diagRead:∀q d,Rd_entry_d q d dmap↔M.mem q Q∧ZhuTrackDiag q d

include Z in
theorem zhu_rank_track_frame {w Λ P Q β:M.Domain}
    (pp:M.IsCartesianProduct J P w Λ)(qp:M.IsCartesianProduct J Q w P):
    ∃A Y drop hmap dmap,ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap:=by
  obtainₛ A,ap:=⟪P×β⟫ using J
  obtainₛ Y,yp:=⟪w×A⟫ using J
  obtainₛ (point) drop,lf,lr:=⟪v∈Y ↦ q∈Q | ZhuTrackDrop(v,q)⟫ using J
  case value =>
    intro v vy
    obtain ⟨a,aw,k,ka,vk⟩:=(yp v).mp vy
    obtain ⟨p,pp,h,hβ,kh⟩:=(ap k).mp ka
    obtain ⟨q,qp'⟩:=J.total a p
    refine ⟨q,(qp q).mpr ⟨a,aw,p,pp,qp'⟩,⟨a,p,k,h,vk,kh,qp'⟩,?_⟩
    rintro q' ⟨a',p',k',h',vk',kh',qp''⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M vk vk'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M kh kh'
    exact kpair_unique_l M Z.1 qp' qp''
  obtainₛ (point) hmap,hf,hr:=⟪v∈Y ↦ h∈β | ZhuTrackRank(v,h)⟫ using J
  case value =>
    intro v vy
    obtain ⟨a,aw,k,ka,vk⟩:=(yp v).mp vy
    obtain ⟨p,pp,h,hβ,kh⟩:=(ap k).mp ka
    refine ⟨h,hβ,⟨a,p,k,vk,kh⟩,?_⟩
    rintro h' ⟨a',p',k',vk',kh'⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M vk vk'
    exact (kpair_injective_l M kh kh').2
  obtainₛ (point) dmap,df,dr:=⟪q∈Q ↦ d∈w | ZhuTrackDiag(q,d)⟫ using J
  case value =>
    intro q qQ
    obtain ⟨a,aw,p,pP,ap'⟩:=(qp q).mp qQ
    obtain ⟨d,dw,l,lΛ,dl⟩:=(pp p).mp pP
    refine ⟨d,dw,⟨a,p,l,ap',dl⟩,?_⟩
    rintro d' ⟨a',p',l',ap'',dl'⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M ap' ap''
    exact (kpair_injective_l M dl dl').1
  exact ⟨A,Y,drop,hmap,dmap,pp,qp,ap,yp,lf,hf,df,lr,hr,dr⟩

include Z in
theorem zhu_rank_track_pair {w Λ P Q β A Y drop hmap dmap q h:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (qQ:M.mem q Q)(hβ:M.mem h β):
    ∃v,M.mem v Y∧Rd_entry_d v q drop∧Rd_entry_d v h hmap∧
      ∀u,Rd_entry_d u q drop→Rd_entry_d u h hmap→u=v:=by
  obtain ⟨a,aw,p,pP,qp⟩:=(frame.pairQ q).mp qQ
  obtain ⟨k,kh⟩:=J.total p h
  obtain ⟨v,vk⟩:=J.total a k
  have vy:=(frame.pairY v).mpr ⟨a,aw,k,(frame.pairA k).mpr ⟨p,pP,h,hβ,kh⟩,vk⟩
  refine ⟨v,vy,(frame.dropRead v q).mpr ⟨vy,a,p,k,h,vk,kh,qp⟩,
    (frame.rankRead v h).mpr ⟨vy,a,p,k,vk,kh⟩,?_⟩
  intro u uq uh
  obtain ⟨_,a',p',k',h',uk,kh',qp'⟩:=(frame.dropRead u q).mp uq
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M qp qp'
  obtain ⟨_,a'',p'',k'',uk',kh''⟩:=(frame.rankRead u h).mp uh
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M uk uk'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M kh' kh''
  obtain rfl:=kpair_unique_l M Z.1 kh' kh
  exact kpair_unique_l M Z.1 uk vk

include Z in
theorem zhu_rank_track_join {w Λ P Q β A Y drop hmap dmap b h:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (bf:M.IsSetFunctionFromTo J b w Q)(hf:M.IsSetFunctionFromTo J h w β):
    ∃c,M.IsSetFunctionFromTo J c w Y∧Fseq_recode_d J drop c b∧Fseq_recode_d J hmap c h:=by
  obtainₛ (point) c,cf,cr:=⟪n∈w ↦ v∈Y | ∃q u,rd_entry0_sat_l(n,q,b)∧rd_entry0_sat_l(n,u,h)∧
      rd_entry0_sat_l(v,q,drop)∧rd_entry0_sat_l(v,u,hmap)⟫ using J
  case value =>
    intro n nw
    obtain ⟨q,qQ,nq⟩:=bf.2.2 n nw
    obtain ⟨u,uβ,nu⟩:=hf.2.2 n nw
    obtain ⟨v,vy,vq,vu,unique⟩:=zhu_rank_track_pair Z frame qQ uβ
    refine ⟨v,vy,⟨q,u,nq,nu,vq,vu⟩,?_⟩
    rintro v' ⟨q',u',nq',nu',vq',vu'⟩
    obtain rfl:=bf.1.2 n q q' nq nq'
    obtain rfl:=hf.1.2 n u u' nu nu'
    exact (unique v' vq' vu').symm
  refine ⟨c,cf,⟨bf.1.1,fun n q=>⟨?_,?_⟩⟩,⟨hf.1.1,fun n u=>⟨?_,?_⟩⟩⟩
  · intro nq
    obtain ⟨v,_,nv⟩:=cf.2.2 n (bf.input_mem_of_pairMember nq)
    obtain ⟨_,q',u,nq',nu,vq,vu⟩:=(cr n v).mp nv
    exact ⟨v,nv,bf.1.2 n q' q nq' nq▸vq⟩
  · rintro ⟨v,nv,vq⟩
    obtain ⟨_,q',u,nq',nu,vq',vu⟩:=(cr n v).mp nv
    exact frame.dropFn.1.2 v q' q vq' vq▸nq'
  · intro nu
    obtain ⟨v,_,nv⟩:=cf.2.2 n (hf.input_mem_of_pairMember nu)
    obtain ⟨_,q,u',nq,nu',vq,vu⟩:=(cr n v).mp nv
    exact ⟨v,nv,hf.1.2 n u' u nu' nu▸vu⟩
  · rintro ⟨v,nv,vu⟩
    obtain ⟨_,q,u',nq,nu',vq,vu'⟩:=(cr n v).mp nv
    exact frame.rankFn.1.2 v u' u vu' vu▸nu'

#print axioms zhu_rank_track_frame
#print axioms zhu_rank_track_pair
#print axioms zhu_rank_track_join
end UltimateL.RouteCol
