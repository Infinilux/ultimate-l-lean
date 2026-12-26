import AvgTreeMeasure
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

theorem avg_local_transfer {D Λ n B X p H H' d q:M.Domain}
    (pf:M.IsSetFunctionFromTo J p n B)
    (hf:M.IsSetFunctionFromTo J H n X)
    (sects:∀g,M.mem g X→M.IsSetFunctionFromTo J g D Λ)
    (agree:∀i,M.mem i n→AvgHereEq H H' i d)
    (law:AvgLocalAt p H d q):
    AvgLocalAt p H' d q:=by
  intro i m im
  obtain ⟨f,a,r,v,b,ih,mp,dv,bp,ib⟩:=law i m im
  obtain ⟨g,h,u,ig,ih',du,du'⟩:=agree i (pf.input_mem_of_pairMember im)
  have eq:=hf.1.2 i g f ig ih
  subst g
  have eqv: u=v :=(sects f (hf.output_mem_of_pairMember ih)).1.2 d u v du dv
  subst u
  exact ⟨h,a,r,v,b,ih',mp,du',bp,ib⟩

theorem avg_local_unique {D Λ n B X Y p H d q q':M.Domain}
    (pf:M.IsSetFunctionFromTo J p n B)(hf:M.IsSetFunctionFromTo J H n X)
    (sects:∀g,M.mem g X→M.IsSetFunctionFromTo J g D Λ)
    (qf:M.IsSetFunctionFromTo J q n Y)(q'f:M.IsSetFunctionFromTo J q' n Y)
    (r:AvgLocalAt p H d q)(s:AvgLocalAt p H d q'):q=q':=by
  have same i (in':M.mem i n):∃b,Rd_entry_d i b q∧Rd_entry_d i b q':=by
    obtain ⟨m,_,im⟩:=pf.2.2 i in'
    obtain ⟨f,a,k,v,b,ih,mp,dv,bp,ib⟩:=r i m im
    obtain ⟨f',a',k',v',b',ih',mp',dv',bp',ib'⟩:=s i m im
    have ef:=hf.1.2 i f' f ih' ih
    subst f'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M mp mp'
    have ev: v'=v := (sects f (hf.output_mem_of_pairMember ih)).1.2 d v' v dv' dv
    subst v'
    obtain rfl:=kpair_unique_l M Z.1 bp bp'
    exact ⟨b,ib,ib'⟩
  exact qf.1.1.eq_of_pairMember_iff Z.1 q'f.1.1 (fun i b=>⟨fun ib=>by
    obtain ⟨v,iv,iv'⟩:=same i (qf.input_mem_of_pairMember ib)
    exact qf.1.2 i v b iv ib ▸ iv',fun ib=>by
    obtain ⟨v,iv,iv'⟩:=same i (q'f.input_mem_of_pairMember ib)
    exact q'f.1.2 i v b iv' ib ▸ iv⟩)

theorem avg_local_word_exists {w D Λ δ n B X Y p H d:M.Domain}
    (bp:M.IsCartesianProduct J B w δ)(yp:M.IsCartesianProduct J Y w Λ)
    (pf:M.IsSetFunctionFromTo J p n B)(hf:M.IsSetFunctionFromTo J H n X)
    (sects:∀g,M.mem g X→M.IsSetFunctionFromTo J g D Λ)(dd:M.mem d D):
    ∃ q,M.IsSetFunctionFromTo J q n Y∧AvgLocalAt p H d q:=by
  obtainₛ (point) q,qf,qr:=⟪i∈n ↦ b∈Y | ∃ m f a r v,
     rd_entry0_sat_l(i,m,p)∧rd_entry0_sat_l(i,f,H)∧
     kpair0_sat_l(m,a,r)∧rd_entry0_sat_l(d,v,f)∧kpair0_sat_l(b,a,v)⟫ using J
  case value=>
    intro i in'
    obtain ⟨m,mB,im⟩:=pf.2.2 i in'
    obtain ⟨f,fX,ih⟩:=hf.2.2 i in'
    obtain ⟨a,aw,r,rδ,mp⟩:=(bp m).mp mB
    obtain ⟨v,vΛ,dv⟩:=(sects f fX).2.2 d dd
    obtain ⟨b,bu⟩:=J.total a v
    refine ⟨b,(yp b).mpr ⟨a,aw,v,vΛ,bu⟩,⟨m,f,a,r,v,im,ih,mp,dv,bu⟩,?_⟩
    rintro b' ⟨m',f',a',r',v',im',ih',mp',dv',bp'⟩
    obtain rfl:=pf.1.2 i m' m im' im
    have ef:=hf.1.2 i f' f ih' ih
    subst f'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M mp mp'
    have ev: v'=v :=(sects f fX).1.2 d v' v dv' dv
    subst v'
    exact kpair_unique_l M Z.1 bu bp'
  refine ⟨q,qf,?_⟩
  intro i m im
  obtain ⟨b,_,ib⟩:=qf.2.2 i (pf.input_mem_of_pairMember im)
  obtain ⟨_,m',f,a,r,v,im',ih,mp,dv,bu⟩:=(qr i b).mp ib
  obtain rfl:=pf.1.2 i m' m im' im
  exact ⟨f,a,r,v,b,ih,mp,dv,bu,ib⟩

theorem avg_choose_reps {w U δ k B X b:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)
    (bp:M.IsCartesianProduct J B w δ)(bf:M.IsSetFunctionFromTo J b w B)
    (rk:RelBoundedRank Z X U δ k):
    ∃ H,M.IsSetFunctionFromTo J H w X∧AvgRankAt b H k:=by
  obtainₛ V,vr:=⟪w∪X⟫
  obtainₛ P,_rel,pr:=⟪i,f∈V | ∃ m a r,rd_entry0_sat_l(i,m,b)∧
    kpair0_sat_l(m,a,r)∧rd_entry0_sat_l(f,r,k)⟫ using J
  have total i (iw:M.mem i w):∃ f,M.mem f X∧Rd_entry_d i f P:=by
    obtain ⟨m,mB,im⟩:=bf.2.2 i iw
    obtain ⟨a,_,r,rδ,mp⟩:=(bp m).mp mB
    obtain ⟨f,fX,fr⟩:=rk.onto r rδ
    exact ⟨f,fX,(pr i f).mpr ⟨(vr i).mpr (.inl iw),(vr f).mpr (.inr fX),m,a,r,im,mp,fr⟩⟩
  obtain ⟨H,hf,sel⟩:=dc_uniformize_l Z hw dc total
  refine ⟨H,fn0_function_l K hf,?_⟩
  intro i m im
  obtain ⟨f,_,if'⟩:=hf.2.1 i ((bf.input_mem_of_pairMember im))
  obtain ⟨_,_,m',a,r,im',mp,fr⟩:=(pr i f).mp (sel i f if')
  obtain rfl:=bf.1.2 i m' m im' im
  exact ⟨f,a,r,if',mp,fr⟩

#print axioms avg_local_transfer
#print axioms avg_local_unique
#print axioms avg_local_word_exists
#print axioms avg_choose_reps
end UltimateL.RouteCol.AvgTree
