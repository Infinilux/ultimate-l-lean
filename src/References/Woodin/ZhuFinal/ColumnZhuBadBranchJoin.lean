import ColumnZhuGlobalCertFrame
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
theorem zhu_bad_letter_maps_onto {w Q C P G H A Y l r f g m a b i j k:M.Domain}
    (frame:ZhuBadLetterFrame Z w Q C P G H A Y l r f g m)
    (aC:M.mem a C)(bC:M.mem b C)(iw:M.mem i w)(jw:M.mem j w)(kw:M.mem k w)
    (share:∃y u t,KPair_d M a y u∧KPair_d M b y t):
    ∃v,M.mem v Y∧Rd_entry_d v a l∧Rd_entry_d v b r∧Rd_entry_d v i f∧Rd_entry_d v j g∧Rd_entry_d v k m∧
      ∀v',Rd_entry_d v' a l→Rd_entry_d v' b r→Rd_entry_d v' i f→Rd_entry_d v' j g→Rd_entry_d v' k m→v'=v:=by
  obtain ⟨v,vy,read,unique⟩:=zhu_bad_letter_join Z frame.space aC bC iw jw kw share
  obtain ⟨va,vb,vi,vj,vk⟩:=(frame.read v a b i j k vy).mpr read
  refine ⟨v,vy,va,vb,vi,vj,vk,?_⟩
  intro v' va' vb' vi' vj' vk'
  exact unique v' ((frame.read v' a b i j k (frame.lFn.input_mem_of_pairMember va')).mp ⟨va',vb',vi',vj',vk'⟩)

include Z in
theorem zhu_bad_letter_common {w Q C P G H A Y l r f g m v a:M.Domain}
    (frame:ZhuBadLetterFrame Z w Q C P G H A Y l r f g m)
    (va:Rd_entry_d v a l):
    ∃y k u,KPair_d M v y k∧KPair_d M a y u:=by
  have vy:=frame.lFn.input_mem_of_pairMember va
  obtain ⟨b,bC,vb⟩:=frame.rFn.2.2 v vy
  obtain ⟨i,iw,vi⟩:=frame.fFn.2.2 v vy
  obtain ⟨j,jw,vj⟩:=frame.gFn.2.2 v vy
  obtain ⟨k,kw,vk⟩:=frame.mFn.2.2 v vy
  obtain ⟨y,z,p,h,u,t,q,vz,zh,pt,hq,qm,au,bt⟩:=(frame.read v a b i j k vy).mp ⟨va,vb,vi,vj,vk⟩
  exact ⟨y,z,u,vz,au⟩

include Z in
theorem zhu_bad_letter_common_right {w Q C P G H A Y l r f g m v b:M.Domain}
    (frame:ZhuBadLetterFrame Z w Q C P G H A Y l r f g m)
    (vb:Rd_entry_d v b r):
    ∃y k t,KPair_d M v y k∧KPair_d M b y t:=by
  have vy:=frame.rFn.input_mem_of_pairMember vb
  obtain ⟨a,aC,va⟩:=frame.lFn.2.2 v vy
  obtain ⟨i,iw,vi⟩:=frame.fFn.2.2 v vy
  obtain ⟨j,jw,vj⟩:=frame.gFn.2.2 v vy
  obtain ⟨k,kw,vk⟩:=frame.mFn.2.2 v vy
  obtain ⟨y,z,p,h,u,t,q,vz,zh,pt,hq,qm,au,bt⟩:=(frame.read v a b i j k vy).mp ⟨va,vb,vi,vj,vk⟩
  exact ⟨y,z,t,vz,bt⟩

include Z in
theorem zhu_bad_branch_join {w Q C P G H A Y l r f g m a b i j k y:M.Domain}
    (frame:ZhuBadLetterFrame Z w Q C P G H A Y l r f g m)
    (af:M.IsSetFunctionFromTo J a w C)(bf:M.IsSetFunctionFromTo J b w C)
    (ifn:M.IsSetFunctionFromTo J i w w)(jf:M.IsSetFunctionFromTo J j w w)(kf:M.IsSetFunctionFromTo J k w w)
    (ay:M.IsLeftFunctionProjection J y a w w)(by':M.IsLeftFunctionProjection J y b w w):
    ∃v,M.IsSetFunctionFromTo J v w Y∧Fseq_recode_d J l v a∧Fseq_recode_d J r v b∧
      Fseq_recode_d J f v i∧Fseq_recode_d J g v j∧Fseq_recode_d J m v k:=by
  obtainₛ (point) v,vf,vr:=⟪n∈w ↦ c∈Y | ∃p q x u t,
      rd_entry0_sat_l(n,p,a)∧rd_entry0_sat_l(n,q,b)∧rd_entry0_sat_l(n,x,i)∧
      rd_entry0_sat_l(n,u,j)∧rd_entry0_sat_l(n,t,k)∧rd_entry0_sat_l(c,p,l)∧
      rd_entry0_sat_l(c,q,r)∧rd_entry0_sat_l(c,x,f)∧rd_entry0_sat_l(c,u,g)∧rd_entry0_sat_l(c,t,m)⟫ using J
  case value =>
    intro n nw
    obtain ⟨p,pC,np⟩:=af.2.2 n nw
    obtain ⟨q,qC,nq⟩:=bf.2.2 n nw
    obtain ⟨x,xw,nx⟩:=ifn.2.2 n nw
    obtain ⟨u,uw,nu⟩:=jf.2.2 n nw
    obtain ⟨t,tw,nt⟩:=kf.2.2 n nw
    obtain ⟨y₀,yw,p₀,pQ,pp⟩:=(frame.space.source p).mp pC
    obtain ⟨y₁,y'w,q₀,qQ,qq⟩:=(frame.space.source q).mp qC
    have eq:=ay.1.1.2 n y₀ y₁ ((ay.2 n y₀).mpr ⟨p,p₀,np,pp⟩) ((by'.2 n y₁).mpr ⟨q,q₀,nq,qq⟩)
    have share:∃y u t,KPair_d M p y u∧KPair_d M q y t:=⟨y₀,p₀,q₀,pp,eq.symm▸qq⟩
    obtain ⟨c,cy,cp,cq,cx,cu,ct,unique⟩:=zhu_bad_letter_maps_onto Z frame pC qC xw uw tw share
    refine ⟨c,cy,⟨p,q,x,u,t,np,nq,nx,nu,nt,cp,cq,cx,cu,ct⟩,?_⟩
    rintro c' ⟨p',q',x',u',t',np',nq',nx',nu',nt',cp',cq',cx',cu',ct'⟩
    obtain rfl:=af.1.2 n p p' np np'
    obtain rfl:=bf.1.2 n q q' nq nq'
    obtain rfl:=ifn.1.2 n x x' nx nx'
    obtain rfl:=jf.1.2 n u u' nu nu'
    obtain rfl:=kf.1.2 n t t' nt nt'
    exact (unique c' cp' cq' cx' cu' ct').symm
  refine ⟨v,vf,⟨af.1.1,fun n p=>⟨?_,?_⟩⟩,⟨bf.1.1,fun n q=>⟨?_,?_⟩⟩,
    ⟨ifn.1.1,fun n x=>⟨?_,?_⟩⟩,⟨jf.1.1,fun n u=>⟨?_,?_⟩⟩,⟨kf.1.1,fun n t=>⟨?_,?_⟩⟩⟩
  · intro np
    obtain ⟨c,_,nc⟩:=vf.2.2 n (af.input_mem_of_pairMember np)
    obtain ⟨_,p',q,x,u,t,np',nq,nx,nu,nt,cp',cq,cx,cu,ct⟩:=(vr n c).mp nc
    exact ⟨c,nc,af.1.2 n p' p np' np▸cp'⟩
  · rintro ⟨c,nc,cp⟩
    obtain ⟨_,p',q,x,u,t,np',nq,nx,nu,nt,cp',cq,cx,cu,ct⟩:=(vr n c).mp nc
    exact frame.lFn.1.2 c p' p cp' cp▸np'
  · intro nq
    obtain ⟨c,_,nc⟩:=vf.2.2 n (bf.input_mem_of_pairMember nq)
    obtain ⟨_,p,q',x,u,t,np,nq',nx,nu,nt,cp,cq',cx,cu,ct⟩:=(vr n c).mp nc
    exact ⟨c,nc,bf.1.2 n q' q nq' nq▸cq'⟩
  · rintro ⟨c,nc,cq⟩
    obtain ⟨_,p,q',x,u,t,np,nq',nx,nu,nt,cp,cq',cx,cu,ct⟩:=(vr n c).mp nc
    exact frame.rFn.1.2 c q' q cq' cq▸nq'
  · intro nx
    obtain ⟨c,_,nc⟩:=vf.2.2 n (ifn.input_mem_of_pairMember nx)
    obtain ⟨_,p,q,x',u,t,np,nq,nx',nu,nt,cp,cq,cx',cu,ct⟩:=(vr n c).mp nc
    exact ⟨c,nc,ifn.1.2 n x' x nx' nx▸cx'⟩
  · rintro ⟨c,nc,cx⟩
    obtain ⟨_,p,q,x',u,t,np,nq,nx',nu,nt,cp,cq,cx',cu,ct⟩:=(vr n c).mp nc
    exact frame.fFn.1.2 c x' x cx' cx▸nx'
  · intro nu
    obtain ⟨c,_,nc⟩:=vf.2.2 n (jf.input_mem_of_pairMember nu)
    obtain ⟨_,p,q,x,u',t,np,nq,nx,nu',nt,cp,cq,cx,cu',ct⟩:=(vr n c).mp nc
    exact ⟨c,nc,jf.1.2 n u' u nu' nu▸cu'⟩
  · rintro ⟨c,nc,cu⟩
    obtain ⟨_,p,q,x,u',t,np,nq,nx,nu',nt,cp,cq,cx,cu',ct⟩:=(vr n c).mp nc
    exact frame.gFn.1.2 c u' u cu' cu▸nu'
  · intro nt
    obtain ⟨c,_,nc⟩:=vf.2.2 n (kf.input_mem_of_pairMember nt)
    obtain ⟨_,p,q,x,u,t',np,nq,nx,nu,nt',cp,cq,cx,cu,ct'⟩:=(vr n c).mp nc
    exact ⟨c,nc,kf.1.2 n t' t nt' nt▸ct'⟩
  · rintro ⟨c,nc,ct⟩
    obtain ⟨_,p,q,x,u,t',np,nq,nx,nu,nt',cp,cq,cx,cu,ct'⟩:=(vr n c).mp nc
    exact frame.mFn.1.2 c t' t ct' ct▸nt'

#print axioms zhu_bad_letter_maps_onto
#print axioms zhu_bad_branch_join
end UltimateL.RouteCol
