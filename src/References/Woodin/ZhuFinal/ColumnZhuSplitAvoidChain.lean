import ColumnZhuSplitTreeGraph
import AvgTreeSyncPick
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate ZhuAvoidStep / zhuAvoidStep_m (E w C p q) in M :=
  ⟪∃i∈w,∃j∈w,∃s∈C,∃t∈C,∃x,
     kpair0_sat_l(p,i,s)∧kpair0_sat_l(q,j,t)∧KP.succ0_sat_l(j,i)∧
     rd_entry0_sat_l(i,x,E)∧s⊆t∧s≠t∧ZhuWordMiss(t,x)⟫

set_predicate ZhuAvoidIndexed / zhuAvoidIndexed_m (V C D n) in M :=
  ⟪∀p∈V,rd_entry0_sat_l(n,p,D)→∃s∈C,kpair0_sat_l(p,n,s)⟫

include Z in
theorem zhu_split_avoid_chain {w R Q F T G C E s:M.Domain}
    (real:Baire_d J w R)(dc:Dc_d J w)
    (fs:Fseq_space_d J w Q F)(tree:Tree_d F T)
    (graph:∀s u v,ZhuSplit G s u v↔
      M.mem s T∧M.mem u T∧M.mem v T∧ZhuGrowSplit s u v)
    (en:M.IsSetFunctionFromTo J E w R)(sub:M.MemberSubset C T)(sc:M.mem s C)
    (safe:∀s,M.mem s C→∃u,M.mem u C∧∃v,M.mem v C∧ZhuSplit G s u v):
    ∃H,M.IsSetFunctionFromTo J H w C∧
      ∀i j a b,M.SuccessorOf j i→Rd_entry_d i a H→Rd_entry_d j b H→
        M.MemberSubset a b∧a≠b∧∀x,Rd_entry_d i x E→ZhuWordMiss b x:=by
  have hw:=real.1
  obtain ⟨V,vr⟩:=ZF.exists_cartesianProduct Z J w C
  obtain ⟨o,oe,ow⟩:=hw.1.1
  obtain ⟨root,rt⟩:=J.total o s
  have rv: M.mem root V:=(vr root).mpr ⟨o,ow,s,sc,rt⟩
  obtainₛ L,_rel,lr:=⟪p,q∈V | ZhuAvoidStep(E,w,C,p,q)⟫ using J
  have serial p (pv:M.mem p V):∃q,M.mem q V∧Rd_entry_d p q L:=by
    obtain ⟨i,iw,a,ac,pa⟩:=(vr p).mp pv
    obtain ⟨j,sj,jw⟩:=hw.1.2 i iw
    obtain ⟨x,xR,ix⟩:=en.2.2 i iw
    obtain ⟨u,uc,v,vc,split⟩:=safe a ac
    have grow:=((graph a u v).mp split).2.2.2
    have child:∃b,M.mem b C∧M.MemberSubset a b∧(¬∀q,M.mem q a↔M.mem q b)∧ZhuWordMiss b x:=by
      rcases zhu_split_avoid_one Z hw fs tree ((real.2 x).mp xR) (sub u uc) grow with miss|miss
      · exact ⟨u,uc,grow.1,grow.2.2.1,miss⟩
      · exact ⟨v,vc,grow.2.1,grow.2.2.2.1,miss⟩
    obtain ⟨b,bc,ab,ne,miss⟩:=child
    obtain ⟨q,qb⟩:=J.total j b
    have qv: M.mem q V:=(vr q).mpr ⟨j,jw,b,bc,qb⟩
    exact ⟨q,qv,(lr p q).mpr ⟨pv,qv,i,iw,j,jw,a,ac,b,bc,x,pa,qb,sj,ix,ab,ne,miss⟩⟩
  obtain ⟨D,df,d0,chain⟩:=dc V L root rv serial
  have indexed:∀ n,M.mem n w→ZhuAvoidIndexed V C D n:=by
    apply hw.induction (fun n=>ZhuAvoidIndexed V C D n)
    · obtainₛ A,ar:=⟪n∈w | ZhuAvoidIndexed(V,C,D,n)⟫
      exact ⟨A,ar⟩
    · intro z ze p pv zp
      have eq:z=o:=Z.1.eq_of_same_members _ _ (fun q=>⟨fun qz=>(ze q qz).elim,fun qo=>(oe q qo).elim⟩)
      subst z
      have pr:=df.1.2 o p root zp (d0 o oe)
      exact ⟨s,sc,pr.symm▸rt⟩
    · intro n nw ih m sm q qv mq
      obtain ⟨p,pv,np⟩:=df.2.2 n nw
      obtain ⟨a,ac,pa⟩:=ih p pv np
      obtain ⟨_,_,i,_,j,_,a',_,b,bc,x,pa',qb,sj,ix,ab,ne,miss⟩:=(lr p q).mp (chain n m p q sm np mq)
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pa pa'
      obtain rfl:=Structure.SuccessorOf.eq Z.1 sj sm
      exact ⟨b,bc,qb⟩
  obtainₛ (point) H,hf,hr:=⟪n∈w ↦ a∈C | ∃p∈V,rd_entry0_sat_l(n,p,D)∧kpair0_sat_l(p,n,a)⟫ using J
  case value =>
    intro n nw
    obtain ⟨p,pv,np⟩:=df.2.2 n nw
    obtain ⟨a,ac,pa⟩:=indexed n nw p pv np
    refine ⟨a,ac,⟨p,pv,np,pa⟩,?_⟩
    rintro b ⟨q,qv,nq,qb⟩
    obtain rfl:=df.1.2 n q p nq np
    exact (kpair_injective_l M pa qb).2
  refine ⟨H,hf,?_⟩
  intro i j a b sj ia jb
  obtain ⟨_,p,pv,ip,pa⟩:=(hr i a).mp ia
  obtain ⟨_,q,qv,jq,qb⟩:=(hr j b).mp jb
  obtain ⟨_,_,i',_,j',_,a',_,b',_,x,pa',qb',_,ix,ab,ne,miss⟩:=(lr p q).mp (chain i j p q sj ip jq)
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pa pa'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M qb qb'
  refine ⟨ab,fun eq=>ne (fun t=>by rw [eq]),?_⟩
  intro y iy
  exact en.1.2 i x y ix iy ▸ miss

#print axioms zhu_split_avoid_chain
end UltimateL.RouteCol
