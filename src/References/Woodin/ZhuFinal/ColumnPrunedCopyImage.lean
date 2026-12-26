import ColumnPrunedPrefixCode
import ColumnPrunedPacketImage

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 5000000

theorem pruned_copy_image {μ U G C L Q S f A E N₀ T:N.Domain}
    (copy:SmallBooleanCopy W μ U G C L Q S f A E N₀ T):
    SmallBooleanCopy Z (e.map μ) (e.map U) (e.map G) (e.map C) (e.map L) (e.map Q)
      (e.map S) (e.map f) (e.map A) (e.map E) (e.map N₀) (e.map T):=by
  let en:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have inj:=KP.kp_injection_image_l k K e.map e.inj e.full copy.code
  have orig: M.MemberSubset (e.map S) (e.map U):=(image_subset_iff_l e.map e.inj e.full).mpr copy.orig
  have closed p (ps:M.mem p (e.map S)) q (qu:M.mem q (e.map U)) (qp:Rd_entry_d q p (e.map G)):M.mem q (e.map S):=by
    obtain ⟨a,as',rfl⟩:=(e.full S p).mp ps
    obtain ⟨b,bu,rfl⟩:=(e.full U q).mp qu
    exact e.mem.mpr (copy.closed a as' b bu ((en b a G).mpr qp))
  refine ⟨orig,closed,inj,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u
    constructor
    · intro ua
      obtain ⟨v,va,rfl⟩:=(e.full A u).mp ua
      obtain ⟨vm,p,ps,pv⟩:=(copy.carrier v).mp va
      exact ⟨e.mem.mpr vm,e.map p,e.mem.mpr ps,(en p v f).mp pv⟩
    · rintro ⟨um,p,ps,pu⟩
      obtain ⟨u',um',rfl⟩:=(e.full μ u).mp um
      obtain ⟨p',ps',rfl⟩:=(e.full S p).mp ps
      exact e.mem.mpr ((copy.carrier u').mpr ⟨um',p',ps',(en p' u' f).mpr pu⟩)
  · intro u v
    constructor
    · intro uv
      obtain ⟨u',v',uv',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full uv
      obtain ⟨ua,va,p,q,pu,qv,pq⟩:=(copy.edge u' v').mp uv'
      exact ⟨e.mem.mpr ua,e.mem.mpr va,e.map p,e.map q,(en p u' f).mp pu,(en q v' f).mp qv,(en p q G).mp pq⟩
    · rintro ⟨ua,va,p,q,pu,qv,pq⟩
      obtain ⟨u',ua',rfl⟩:=(e.full A u).mp ua
      obtain ⟨v',va',rfl⟩:=(e.full A v).mp va
      obtain ⟨p',t,pt,rfl,te⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full pu
      obtain rfl:=e.inj te
      obtain ⟨q',s,qs,rfl,se⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full qv
      obtain rfl:=e.inj se
      exact (en t s E).mp ((copy.edge t s).mpr ⟨ua',va',p',q',pt,qs,(en p' q' G).mpr pq⟩)
  · intro u
    constructor
    · intro un
      obtain ⟨t,tn,rfl⟩:=(e.full N₀ u).mp un
      obtain ⟨ta,p,pt,pc⟩:=(copy.neg t).mp tn
      exact ⟨e.mem.mpr ta,e.map p,(en p t f).mp pt,e.mem.mpr pc⟩
    · rintro ⟨ua,p,pu,pc⟩
      obtain ⟨t,ta,rfl⟩:=(e.full A u).mp ua
      obtain ⟨p',pp,rfl⟩:=(e.full C p).mp pc
      exact e.mem.mpr ((copy.neg t).mpr ⟨ta,p',(en p' t f).mpr pu,pp⟩)
  · intro u t
    constructor
    · intro ut
      obtain ⟨u',t',ut',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full ut
      obtain ⟨ua,tq,p,pu,pt⟩:=(copy.label u' t').mp ut'
      exact ⟨e.mem.mpr ua,e.mem.mpr tq,e.map p,(en p u' f).mp pu,(en p t' L).mp pt⟩
    · rintro ⟨ua,tq,p,pu,pt⟩
      obtain ⟨u',ua',rfl⟩:=(e.full A u).mp ua
      obtain ⟨t',tq',rfl⟩:=(e.full Q t).mp tq
      obtain ⟨p',v,pv,rfl,ev⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full pu
      obtain rfl:=e.inj ev
      exact (en v t' T).mp ((copy.label v t').mpr ⟨ua',tq',p',pv,(en p' t' L).mpr pt⟩)
  · intro p pe
    obtain ⟨q,qe,rfl⟩:=(e.full E p).mp pe
    obtain ⟨u,v,uv⟩:=copy.edgeRel q qe
    exact ⟨e.map u,e.map v,image_kpair_l e.map e.full uv⟩
  · intro p pt
    obtain ⟨q,qt,rfl⟩:=(e.full T p).mp pt
    obtain ⟨u,v,uv⟩:=copy.labelRel q qt
    exact ⟨e.map u,e.map v,image_kpair_l e.map e.full uv⟩
  · intro p t pt
    obtain ⟨p',t',pt',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full pt
    exact e.mem.mpr (copy.allLabels p' t' pt')

theorem pruned_seq_image {n:Nat} {rows:Fin n→N.Domain} {H:N.Domain}
    (seq:Wt_seq_d I rows H):Wt_seq_d J (fun i=>e.map (rows i)) (e.map H):=by
  refine ⟨?_,?_⟩
  · intro p ph
    obtain ⟨q,qh,rfl⟩:=(e.full H p).mp ph
    obtain ⟨a,b,ab⟩:=seq.1 q qh
    exact ⟨e.map a,e.map b,image_kpair_l e.map e.full ab⟩
  · intro i A
    constructor
    · intro ia
      obtain ⟨i',A',ia',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full ia
      obtain ⟨j,nj,rfl⟩:=(seq.entries i' A').mp ia'
      exact ⟨j,image_num_l e.map e.inj e.full W.1 Z.1 nj,rfl⟩
    · rintro ⟨j,nj,rfl⟩
      obtain ⟨i',ni'⟩:=num_exists_l k j.val
      have ie:=num_unique_l Z.1 (image_num_l e.map e.inj e.full W.1 Z.1 ni') nj
      exact ie ▸ (bool_entry_image Z W e).mp ((seq.entries i' (rows j)).mpr ⟨j,ni',rfl⟩)

/-- The true surrounding AD truth (on every real, not only HOD reals)
of the literal selected small prefix packet. -/
theorem pruned_prefix_image_read {w U G C L Q cap d z h:N.Domain} {R:M.Domain}
    (data:PrunedPrefixCode W w U G C L Q cap d z h)
    (wf:Wf_rel_d (e.map U) (e.map G)) :
    ∀x,M.mem x R→∀V,Bsem_d J (e.map U) (e.map G) (e.map C) (e.map L) x V→
      (Formula.satisfies (⟨fun i=>[e.map data.P,x].get i,fun _=>e.map data.P⟩:Env M 2)
        (vpPay_m (packedCellRead_m (.bound 0) (.bound 1)))↔
        ∃q,Rd_entry_d (e.map z) q (e.map h)∧M.mem q V∧
          ∀j,M.mem j (e.map z)→∀t,Rd_entry_d j t (e.map h)→¬M.mem t V):=by
  let en:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have copy:=pruned_copy_image Z W e data.copy
  have wf':=small_boolean_copy_wf Z copy wf
  have pk:=pruned_rank_packet_image Z W e data.packet
  have seq₀:=pruned_seq_image Z W e data.seq
  have eqrows:(fun i:Fin 9=>e.map ([data.μ,data.A,data.N,data.ce,data.cl,data.cj,d,data.zs,data.co].get i))=
      (fun i:Fin 9=>[e.map data.μ,e.map data.A,e.map data.N,e.map data.ce,e.map data.cl,e.map data.cj,e.map d,e.map data.zs,e.map data.co].get i):=by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))))) i
  have seq:=eqrows ▸ seq₀
  have on: M.IsOrdinal (e.map data.n):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp data.on
  have ob: M.IsOrdinal (e.map data.bnd):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp data.ob
  have bd i A (ia:Rd_entry_d i A (e.map data.H)):M.MemberSubset A (e.map data.bnd):=by
    obtain ⟨i',A',ia',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full ia
    exact (image_subset_iff_l e.map e.inj e.full).mpr (data.bd i' A' ia')
  have rows i q (iq:Rd_entry_d i q (e.map h)):M.mem q (e.map data.S):=by
    obtain ⟨i',q',iq',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full iq
    exact e.mem.mpr (data.roots i' q' iq')
  have compose i t:Rd_entry_d i t (e.map data.j)↔
      ∃q,Rd_entry_d i q (e.map h)∧Rd_entry_d q t (e.map data.f):=by
    constructor
    · intro it
      obtain ⟨i',t',it',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full it
      obtain ⟨q,iq,qt⟩:=(data.compose i' t').mp it'
      exact ⟨e.map q,(en i' q h).mp iq,(en q t' data.f).mp qt⟩
    · rintro ⟨q,iq,qt⟩
      obtain ⟨i',q',iq',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full iq
      obtain ⟨q'',t',qt',eq,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full qt
      have qq:=e.inj eq
      exact (en i' t' data.j).mp ((data.compose i' t').mpr ⟨q',iq',qq ▸ qt'⟩)
  intro x xr V sem
  obtain ⟨W',sw,read⟩:=small_boolean_copy_truth Z copy sem
  have pay:=packed_cell_pointwise Z (R:=R) on ob bd seq pk wf' x xr
  refine pay.symm.trans ⟨?_,?_⟩
  · rintro ⟨V',sv,t,zt,tv,first⟩
    obtain ⟨_,_,uniq⟩:=bsem_exists_unique_l J Z wf' (e.map data.N) (e.map data.T) x
    obtain rfl:V'=W':=(uniq _ sv).trans (uniq _ sw).symm
    obtain ⟨q,zq,qt⟩:=(compose _ _).mp zt
    refine ⟨q,zq,(read q t qt).mp tv,fun j jz r jr rv=>?_⟩
    obtain ⟨u,_,ru⟩:=copy.code.1.2.2 r (rows j r jr)
    exact first j jz u ((compose j u).mpr ⟨r,jr,ru⟩) ((read r u ru).mpr rv)
  · rintro ⟨q,zq,qv,first⟩
    obtain ⟨t,_,qt⟩:=copy.code.1.2.2 q (rows _ _ zq)
    refine ⟨W',sw,t,(compose _ _).mpr ⟨q,zq,qt⟩,(read q t qt).mpr qv,fun j jz t jt tv=>?_⟩
    obtain ⟨r,jr,rt⟩:=(compose j t).mp jt
    exact first j jz r jr ((read r t rt).mp tv)

#print axioms pruned_prefix_image_read
end UltimateL.RouteCol
