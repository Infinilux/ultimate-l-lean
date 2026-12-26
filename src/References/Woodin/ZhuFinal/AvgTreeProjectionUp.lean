import AvgTreeChooseBranches
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

theorem avg_rank_branch_exists {w B X U δ k x H:M.Domain}
    (bp:M.IsCartesianProduct J B w δ)
    (xf:M.IsSetFunctionFromTo J x w w)(hf:M.IsSetFunctionFromTo J H w X)
    (rk:RelBoundedRank Z X U δ k):
    ∃b,M.IsSetFunctionFromTo J b w B∧M.IsLeftFunctionProjection J x b w w∧AvgRankAt b H k:=by
  obtainₛ (point) b,bf,br:=⟪i∈w ↦ m∈B | ∃a r f,rd_entry0_sat_l(i,a,x)∧
    rd_entry0_sat_l(i,f,H)∧rd_entry0_sat_l(f,r,k)∧kpair0_sat_l(m,a,r)⟫ using J
  case value=>
    intro i iw
    obtain ⟨a,aw,ia⟩:=xf.2.2 i iw
    obtain ⟨f,fX,iff'⟩:=hf.2.2 i iw
    obtain ⟨r,rδ,fr⟩:=rk.fn.2.2 f fX
    obtain ⟨m,mp⟩:=J.total a r
    refine ⟨m,(bp m).mpr ⟨a,aw,r,rδ,mp⟩,⟨a,r,f,ia,iff',fr,mp⟩,?_⟩
    rintro m' ⟨a',r',f',ia',if',fr',mp'⟩
    have ae:=xf.1.2 i a' a ia' ia
    subst a'
    have fe:=hf.1.2 i f' f if' iff'
    subst f'
    have re:=rk.fn.1.2 f r' r fr' fr
    subst r'
    exact kpair_unique_l M Z.1 mp mp'
  refine ⟨b,bf,⟨xf,fun i a=>⟨?_,?_⟩⟩,?_⟩
  · intro ia
    obtain ⟨m,_,im⟩:=bf.2.2 i (xf.input_mem_of_pairMember ia)
    obtain ⟨_,a',r,f,ia',iff',fr,mp⟩:=(br i m).mp im
    have eq:=xf.1.2 i a' a ia' ia
    exact ⟨m,r,im,eq ▸ mp⟩
  · rintro ⟨m,r,im,mp⟩
    obtain ⟨_,a',r',f,ia,iff',fr,mp'⟩:=(br i m).mp im
    exact (kpair_injective_l M mp' mp).1 ▸ ia
  · intro i m im
    obtain ⟨_,a,r,f,ia,iff',fr,mp⟩:=(br i m).mp im
    exact ⟨f,a,r,iff',mp,fr⟩

theorem avg_picked_local {w D Λ X A C H b q d x z:M.Domain}
    (cf:M.IsSetFunction J C)(da:M.mem d A)(dd:M.mem d D)
    (dq:Rd_entry_d d q C)(qp:M.IsLeftFunctionProjection J x q w w)
    (xp:M.IsLeftFunctionProjection J x b w w)
    (hf:M.IsSetFunctionFromTo J H w X)
    (sects:∀f,M.mem f X→M.IsSetFunctionFromTo J f D Λ)
    (pick:∀i f,Rd_entry_d i f H→∀d v,Rd_entry_d d v f→AvgPickValue A C i z d v)
    (rank:∀i m,Rd_entry_d i m b→∃f a r,Rd_entry_d i f H∧KPair_d M m a r):
    AvgLocalAt b H d q:=by
  intro i m im
  obtain ⟨f,a,r,ih,mp⟩:=rank i m im
  obtain ⟨v,_,dv⟩:=(sects f (hf.output_mem_of_pairMember ih)).2.2 d dd
  rcases pick i f ih d v dv with ⟨_,q',p,a',dq',ip,pv⟩|⟨bad,_⟩
  · have eq:=cf.2 d q' q dq' dq
    subst q'
    have ia:Rd_entry_d i a x:=(xp.2 i a).mpr ⟨m,r,im,mp⟩
    have ia':Rd_entry_d i a' x:=(qp.2 i a').mpr ⟨p,v,ip,pv⟩
    have eq:=xp.1.1.2 i a' a ia' ia
    exact ⟨f,a,r,v,p,ih,mp,dv,eq ▸ pv,ip⟩
  · exact (bad da).elim

theorem avg_projection_up {w D Λ U δ k B X Y F FB Kt T x:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Λ)(ne:∃z,M.mem z Λ)
    (ultra:Maximal_d (ℳ:=M) D U)
    (bp:M.IsCartesianProduct J B w δ)(yp:M.IsCartesianProduct J Y w Λ)
    (bs:Fseq_space_d J w B FB)(fs:Fseq_space_d J w Y F)
    (sects:∀f,M.mem f X↔M.IsSetFunctionFromTo J f D Λ)
    (rk:RelBoundedRank Z X U δ k)(kt:M.IsSetFunction J Kt)
    (law:∀p,M.mem p T↔M.mem p FB∧AvgNode w B Y F X U Kt k p)
    (xf:M.IsSetFunctionFromTo J x w w)
    (hit:∃A,M.mem A U∧∀d,M.mem d A→∃t,Rd_entry_d d t Kt∧Tp_projection_d J w w Y F t x):
    Tp_projection_d J w w B FB T x:=by
  obtain ⟨A,au,h⟩:=hit
  obtain ⟨z,zΛ⟩:=ne
  obtain ⟨W,C,space,cf,cr⟩:=avg_branch_array Z hw ord yp fs kt h
  obtain ⟨H,hf,pick⟩:=avg_section_array Z yp space cf zΛ sects
  obtain ⟨b,bf,xp,rank⟩:=avg_rank_branch_exists Z bp xf hf rk
  refine ⟨b,bf,?_,xp⟩
  intro p pFB pb
  obtain ⟨n,nw,pf⟩:=(bs p).mp pFB
  have pr: M.IsRestrictionOf J p b n:=(ds_restrict_iff_l J pf bf.1).mpr pb
  have nwsub: M.MemberSubset n w:=(hw.isOrdinal K).transitive.memberSubset nw
  obtainₛ G,gr:=⟪H ↾ n⟫ using J
  have gf:=gr.isSetFunctionFromTo hf nwsub
  refine (law p).mpr ⟨pFB,n,nw,fn0_of_function_l K pf,G,fn0_of_function_l K gf,
    avg_rank_restrict Z pr gr rank,A,au,?_⟩
  intro d da
  have dd:=ultra.1.1 A au d da
  obtain ⟨q,_,dq⟩:=cf.2.2 d da
  obtain ⟨_,t,dt,left⟩:=(cr d q).mp dq
  have localAt:=avg_picked_local Z cf.1 da dd dq left.1.2.2 xp hf
    (fun f fX=>(sects f).mp fX) pick (fun i m im=>by
      obtain ⟨f,a,r,ih,mp,_⟩:=rank i m im
      exact ⟨f,a,r,ih,mp⟩)
  obtainₛ q₀,qr:=⟪q ↾ n⟫ using J
  have q₀f:=qr.isSetFunctionFromTo left.1.1 nwsub
  have q₀F: M.mem q₀ F:=(fs q₀).mpr ⟨n,nw,q₀f⟩
  exact ⟨t,dt,q₀,q₀F,left.1.2.1 q₀ q₀F ((ds_restrict_iff_l J q₀f left.1.1.1).mp qr),
     fn0_of_function_l K q₀f,avg_local_restrict Z pr gr qr localAt⟩

#print axioms avg_rank_branch_exists
#print axioms avg_picked_local
#print axioms avg_projection_up
end UltimateL.RouteCol.AvgTree
