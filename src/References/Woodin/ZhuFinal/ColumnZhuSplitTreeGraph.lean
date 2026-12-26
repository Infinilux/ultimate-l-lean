import ColumnZhuSplitPathUnion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/-- Incompatibility is in the actual REAL coordinate of ordinal tree
letters, not simply inequality of ordinal witnesses. -/
set_predicate ZhuRealDisagree / zhuRealDisagree_m (u v) in M :=
  ⟪∃i a b c d e f,rd_entry0_sat_l(i,a,u)∧rd_entry0_sat_l(i,b,v)∧
    kpair0_sat_l(a,c,e)∧kpair0_sat_l(b,d,f)∧c≠d⟫

set_predicate ZhuGrowSplit / zhuGrowSplit_m (s u v) in M :=
  ⟪s⊆u∧s⊆v∧s≠u∧s≠v∧ZhuRealDisagree(u,v)⟫

set_predicate ZhuSplitGraphNode / zhuSplitGraphNode_m (T p) in M :=
  ⟪∃s∈T,∃u∈T,∃v∈T,∃q,kpair0_sat_l(p,s,q)∧kpair0_sat_l(q,u,v)∧ZhuGrowSplit(s,u,v)⟫

include Z in
theorem zhu_split_graph (T:M.Domain):
    ∃G,∀s u v,ZhuSplit G s u v↔
      M.mem s T∧M.mem u T∧M.mem v T∧ZhuGrowSplit s u v:=by
  obtainₛ P,pp:=⟪T × T⟫ using J
  obtainₛ Q,qp:=⟪T × P⟫ using J
  obtainₛ G,read:=⟪p∈Q|ZhuSplitGraphNode(T,p)⟫
  refine ⟨G,fun s u v=>⟨?_,?_⟩⟩
  · rintro ⟨p,pg,q,ps,qu⟩
    obtain ⟨_,s',ss,u',uu,v',vv,q',ps',qu',split⟩:=(read p).mp pg
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M ps ps'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M qu qu'
    exact ⟨ss,uu,vv,split⟩
  · rintro ⟨ss,uu,vv,split⟩
    obtain ⟨q,qu⟩:=J.total u v
    obtain ⟨p,ps⟩:=J.total s q
    exact ⟨p,(read p).mpr ⟨(qp p).mpr ⟨s,ss,q,(pp q).mpr ⟨u,uu,v,vv,qu⟩,ps⟩,
      s,ss,u,uu,v,vv,q,ps,qu,split⟩,q,ps,qu⟩

theorem zhu_grow_split_prefix {s t u v:M.Domain}
    (st:M.MemberSubset s t)(sp:ZhuGrowSplit t u v):ZhuGrowSplit s u v:=by
  obtain ⟨tu,tv,nu,nv,dis⟩:=sp
  refine ⟨fun q qs=>tu q (st q qs),fun q qs=>tv q (st q qs),?_,?_,dis⟩
  · intro eq
    exact nu (fun q=>⟨tu q,fun h=>st q ((eq q).mpr h)⟩)
  · intro eq
    exact nv (fun q=>⟨tv q,fun h=>st q ((eq q).mpr h)⟩)

set_predicate ZhuWordMiss / zhuWordMiss_m (s x) in M :=
  ⟪∃i a c e b,rd_entry0_sat_l(i,a,s)∧kpair0_sat_l(a,c,e)∧
    rd_entry0_sat_l(i,b,x)∧c≠b⟫

theorem zhu_word_miss_up {s t x:M.Domain}(st:M.MemberSubset s t)(miss:ZhuWordMiss s x):
    ZhuWordMiss t x:=by
  obtain ⟨i,a,c,e,b,ia,pair,ib,ne⟩:=miss
  obtain ⟨p,pa,ps⟩:=ia
  exact ⟨i,a,c,e,b,⟨p,pa,st p ps⟩,pair,ib,ne⟩

include Z in
theorem zhu_split_avoid_one {w Q F T s u v x:M.Domain}
    (hw:M.IsOmega w)(fs:Fseq_space_d J w Q F)(tree:Tree_d F T)
    (xf:M.IsSetFunctionFromTo J x w w)(uT:M.mem u T)
    (split:ZhuGrowSplit s u v):ZhuWordMiss u x∨ZhuWordMiss v x:=by
  obtain ⟨_,_,_,_,i,a,b,c,d,e,f,ia,ib,ac,bd,ne⟩:=split
  obtain ⟨n,nw,uf⟩:=(fs u).mp (tree.1 u uT)
  have iw:=hw.transitive K n nw i (uf.input_mem_of_pairMember ia)
  obtain ⟨p,_,ip⟩:=xf.2.2 i iw
  by_cases eq:c=p
  · exact .inr ⟨i,b,d,f,p,ib,bd,ip,fun dp=>ne (fun q=>⟨fun h=>(dp q).mpr (eq▸h),fun h=>eq.symm▸(dp q).mp h⟩)⟩
  · exact .inl ⟨i,a,c,e,p,ia,ac,ip,fun h=>eq (Z.1.eq_of_same_members _ _ h)⟩

theorem zhu_no_miss_projection {w b s x:M.Domain}
    (st:M.MemberSubset s b)
    (xp:M.IsLeftFunctionProjection J x b w w):¬ZhuWordMiss s x:=by
  rintro ⟨i,a,c,e,d,ia,pair,id,ne⟩
  obtain ⟨p,pa,ps⟩:=ia
  have ic:Rd_entry_d i c x:=(xp.2 i c).mpr ⟨a,e,⟨p,pa,st p ps⟩,pair⟩
  exact ne (fun q=>by rw [xp.1.1.2 i c d ic id])

#print axioms zhu_split_graph
#print axioms zhu_grow_split_prefix
#print axioms zhu_split_avoid_one
#print axioms zhu_no_miss_projection
end UltimateL.RouteCol
