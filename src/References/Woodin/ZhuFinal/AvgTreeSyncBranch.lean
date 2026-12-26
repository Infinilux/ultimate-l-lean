import AvgTreeSyncMaps

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

/-- A recoded branch has the same literal left projection whenever the
    letter map preserves that coordinate. -/
theorem avg_sync_left_iff {w Q Y g b p x:M.Domain}
    (gf:M.IsSetFunctionFromTo J g Y Q)(bf:M.IsSetFunctionFromTo J b w Y)
    (rec:Fseq_recode_d J g b p)
    (keep:∀v q,Rd_entry_d v q g→∃a d c,KPair_d M v a d∧KPair_d M q a c):
    M.IsLeftFunctionProjection J x b w w↔M.IsLeftFunctionProjection J x p w w:=by
  have coords i a:
      (∃v d,Rd_entry_d i v b∧KPair_d M v a d)↔
      (∃q c,Rd_entry_d i q p∧KPair_d M q a c):=by
    constructor
    · rintro ⟨v,d,iv,vd⟩
      obtain ⟨q,_,vq⟩:=gf.2.2 v (bf.output_mem_of_pairMember iv)
      obtain ⟨a',d',c,vd',qc⟩:=keep v q vq
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M vd vd'
      exact ⟨q,c,(rec.2 i q).mpr ⟨v,iv,vq⟩,qc⟩
    · rintro ⟨q,c,iq,qc⟩
      obtain ⟨v,iv,vq⟩:=(rec.2 i q).mp iq
      obtain ⟨a',d,c',vd,qc'⟩:=keep v q vq
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M qc qc'
      exact ⟨v,d,iv,vd⟩
  exact ⟨fun bx=>⟨bx.1,fun i a=>(bx.2 i a).trans (coords i a)⟩,
    fun px=>⟨px.1,fun i a=>(px.2 i a).trans (coords i a).symm⟩⟩

theorem avg_sync_branch_join {w Ω P Y Q l r b c x:M.Domain}
    (pp:M.IsCartesianProduct J P Ω Ω)(yp:M.IsCartesianProduct J Y w P)
    (qp:M.IsCartesianProduct J Q w Ω)
    (lf:M.IsSetFunctionFromTo J l Y Q)(rf:M.IsSetFunctionFromTo J r Y Q)
    (lr:∀v p,Rd_entry_d v p l↔M.mem v Y∧AvgSyncL v p)
    (rr:∀v p,Rd_entry_d v p r↔M.mem v Y∧AvgSyncR v p)
    (bf:M.IsSetFunctionFromTo J b w Q)(cf:M.IsSetFunctionFromTo J c w Q)
    (bx:M.IsLeftFunctionProjection J x b w w)(cx:M.IsLeftFunctionProjection J x c w w):
    ∃v,M.IsSetFunctionFromTo J v w Y∧Fseq_recode_d J l v b∧Fseq_recode_d J r v c:=by
  obtainₛ (point) v,vf,vr:=⟪n∈w ↦ a∈Y | ∃p q,rd_entry0_sat_l(n,p,b)∧rd_entry0_sat_l(n,q,c)∧
     rd_entry0_sat_l(a,p,l)∧rd_entry0_sat_l(a,q,r)⟫ using J
  case value=>
    intro n nw
    obtain ⟨p,pq,np⟩:=bf.2.2 n nw
    obtain ⟨q,qq,nq⟩:=cf.2.2 n nw
    obtain ⟨a,aw,u,uΩ,pa⟩:=(qp p).mp pq
    obtain ⟨a',aw',u',u'Ω,qa⟩:=(qp q).mp qq
    obtain rfl:=bx.1.1.2 n a' a ((cx.2 n a').mpr ⟨q,u',nq,qa⟩) ((bx.2 n a).mpr ⟨p,u,np,pa⟩)
    obtain ⟨v,vy,vl,vr⟩:=avg_sync_maps_onto Z pp yp qp lr rr pq qq ⟨_,u,u',pa,qa⟩
    refine ⟨v,vy,⟨p,q,np,nq,vl,vr⟩,?_⟩
    rintro v' ⟨p',q',np',nq',vl',vr'⟩
    obtain rfl:=bf.1.2 n p' p np' np
    obtain rfl:=cf.1.2 n q' q nq' nq
    exact avg_sync_maps_inj Z lr rr vl vr vl' vr'
  refine ⟨v,vf,⟨bf.1.1,fun n p=>⟨?_,?_⟩⟩,⟨cf.1.1,fun n q=>⟨?_,?_⟩⟩⟩
  · intro np
    obtain ⟨a,_,na⟩:=vf.2.2 n (bf.input_mem_of_pairMember np)
    obtain ⟨_,p',q,np',nq,al,ar⟩:=(vr n a).mp na
    exact ⟨a,na,(bf.1.2 n p' p np' np)▸al⟩
  · rintro ⟨a,na,al⟩
    obtain ⟨_,p',q,np',nq,al',ar⟩:=(vr n a).mp na
    exact (lf.1.2 a p' p al' al)▸np'
  · intro nq
    obtain ⟨a,_,na⟩:=vf.2.2 n (cf.input_mem_of_pairMember nq)
    obtain ⟨_,p,q',np,nq',al,ar⟩:=(vr n a).mp na
    exact ⟨a,na,(cf.1.2 n q' q nq' nq)▸ar⟩
  · rintro ⟨a,na,ar⟩
    obtain ⟨_,p,q',np,nq',al,ar'⟩:=(vr n a).mp na
    exact (rf.1.2 a q' q ar' ar)▸nq'

theorem avg_sync_left_keep {Y l v p:M.Domain}
    (lr:∀v p,Rd_entry_d v p l↔M.mem v Y∧AvgSyncL v p)(hit:Rd_entry_d v p l):
    ∃a d c,KPair_d M v a d∧KPair_d M p a c:=by
  obtain ⟨_,a,b,c,d,av,bc,ab⟩:=(lr v p).mp hit
  exact ⟨a,d,b,av,ab⟩

theorem avg_sync_right_keep {Y r v p:M.Domain}
    (rr:∀v p,Rd_entry_d v p r↔M.mem v Y∧AvgSyncR v p)(hit:Rd_entry_d v p r):
    ∃a d c,KPair_d M v a d∧KPair_d M p a c:=by
  obtain ⟨_,a,b,c,d,av,bc,ac⟩:=(rr v p).mp hit
  exact ⟨a,d,c,av,ac⟩

#print axioms avg_sync_left_iff
#print axioms avg_sync_branch_join
#print axioms avg_sync_left_keep
#print axioms avg_sync_right_keep
end UltimateL.RouteCol.AvgTree
