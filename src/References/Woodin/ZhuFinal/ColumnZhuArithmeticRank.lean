import ColumnZhuArithmeticDiagram
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

omit Z in
theorem zhu_raw_pair_components {T c a b:M.Domain}(tr:M.TransitiveSet T)(ct:M.mem c T)(p:KPair_d M c a b):
    M.mem a T∧M.mem b T:=by
  obtain ⟨s,t,_,q,tt⟩:=p
  have tT:=tr c ct t ((tt t).mpr (.inr rfl))
  exact ⟨tr t tT a ((q a).mpr (.inl rfl)),tr t tT b ((q b).mpr (.inr rfl))⟩

include Z in
theorem zhu_raw_diagram_rank {w z f g one b r d c u P H D T F NP C L:M.Domain}
    (np:Npair_d J w NP)(nr:∀i j k,Np_d J NP i j k↔Rd_entry_d k i f∧Rd_entry_d k j g)
    (wo:M.IsSetCodedWellOrder J L C)(rc:M.mem r C)
    (pr:M.IsPredecessorSet J P L C r)
    (clean:∀p,M.mem p H→∃a,M.mem a P∧∃v,M.mem v P∧KPair_d M p a v)
    (rel:∀a v,Rd_entry_d a v H↔M.mem a P∧M.mem v P∧Rd_entry_d a v L)
    (h:ZhuRawCert w z f g one b r d c u P H D T F):
    ∃a,M.IsWellOrderCollapseValue J L C r a∧ZhuDiagramRank Z w NP one d a:=by
  obtain ⟨iso,pc,pu,raw⟩:=h
  have ps:M.MemberSubset P C:=fun v vp=>((pr v).mp vp).1
  have hwo:M.IsSetCodedWellOrder J H P:=by
    refine ⟨⟨?_,⟨?_,?_⟩,?_⟩,?_⟩
    · intro p ph
      obtain ⟨a,_,v,_,p⟩:=clean p ph
      exact ⟨a,v,p⟩
    · intro a ap edge
      exact wo.linear.2.1.1 a (ps a ap) ((rel a a).mp edge).2.2
    · intro a ap v vp t tp av vt
      exact (rel a t).mpr ⟨ap,tp,wo.linear.2.1.2 a (ps a ap) v (ps v vp) t (ps t tp)
        ((rel a v).mp av).2.2 ((rel v t).mp vt).2.2⟩
    · intro a ap v vp
      rcases wo.linear.2.2 a (ps a ap) v (ps v vp) with eq|av|va
      · exact .inl eq
      · exact .inr (.inl ((rel a v).mpr ⟨ap,vp,av⟩))
      · exact .inr (.inr ((rel v a).mpr ⟨vp,ap,va⟩))
    · intro B bp ne
      obtain ⟨v,vb,min⟩:=wo.least B (fun a ab=>ps a (bp a ab)) ne
      exact ⟨v,vb,fun t tb=>(min t tb).elim .inl (fun vt=>.inr ((rel v t).mpr ⟨bp v vb,bp t tb,vt⟩))⟩
  obtain ⟨a,type,_⟩:=ZF.wellOrderType_existsUnique Z J hwo
  have oa:=type.isOrdinal Z J hwo
  obtain ⟨G,g,ran⟩:=type
  have gb:M.IsSetBijectionFromTo J G P a:=by
    refine ⟨⟨⟨g.1,g.2.1,?_⟩,g.isSetInjective Z J hwo⟩,?_⟩
    · intro v vp
      obtain ⟨q,vq⟩:=(g.2.1 v).mp vp
      exact ⟨q,(ran q).mpr ⟨v,vq⟩,vq⟩
    · intro q qa
      obtain ⟨v,vq⟩:=(ran q).mp qa
      exact ⟨v,(g.2.1 v).mpr ⟨q,vq⟩,vq⟩
  have cmp {v t i j:M.Domain}(vi:Rd_entry_d v i G)(tj:Rd_entry_d t j G):
      Rd_entry_d v t H↔M.mem i j:=by
    have vp:=gb.1.1.input_mem_of_pairMember vi
    have tp:=gb.1.1.input_mem_of_pairMember tj
    refine ⟨fun vt=>(g.2.2.2 t tp j tj i).mpr ⟨v,vp,vt,vi⟩,?_⟩
    intro ij
    obtain ⟨p,pp,pt,pi⟩:=(g.2.2.2 t tp j tj i).mp ij
    exact (gb.1.2 p v i pi vi) ▸ pt
  have va:M.IsWellOrderCollapseValue J L C r a:=by
    refine ⟨P,G,pr,⟨g.1,g.2.1,pr.isInitialSegment wo rc,?_⟩,ran⟩
    intro t tp j tj i
    refine (g.2.2.2 t tp j tj i).trans ?_
    exact exists_congr fun v=>and_congr_right fun vp=>
      and_congr ((rel v t).trans ((and_iff_right vp).trans (and_iff_right tp))) Iff.rfl
  have ct: M.mem c T:=(iso.fn_l.bound_l iso.root_l).2
  have tr:=iso.2.2.2.1
  have ut: M.mem u T:=(zhu_raw_pair_components tr ct pc).2
  have pt: M.mem P T:=(zhu_raw_pair_components tr ut pu).1
  have onto {v:M.Domain}(vp:M.mem v P):∃i,M.mem i w∧Rd_entry_d i v F:=by
    obtain ⟨i,id,iv⟩:=iso.2.2.2.2.2.1 v (tr P pt v vp)
    exact ⟨i,iso.1 i id,iv⟩
  have active i (iw:M.mem i w):ZhuDiagActive Z NP one d i↔∃v,M.mem v P∧Rd_entry_d i v F:=by
    refine (zhu_raw_diagram_read Z np nr iw iw raw).trans ?_
    exact ⟨fun ⟨v,vp,_,_,iv,_,_⟩=>⟨v,vp,iv⟩,fun ⟨v,vp,iv⟩=>⟨v,vp,v,vp,iv,iv,.inl rfl⟩⟩
  obtainₛ E,er:=⟪i∈w | ∃v∈P,rd_entry0_sat_l(i,v,F)⟫
  have dr:ZhuDiagCarrier Z w NP one d E:=fun i=> (er i).trans (and_congr_right fun iw=>(active i iw).symm)
  obtainₛ (point) M0,mf,mr:=⟪i∈E ↦ j∈a | ∃v∈P,rd_entry0_sat_l(i,v,F)∧rd_entry0_sat_l(v,j,G)⟫ using J
  case value =>
    intro i ie
    obtain ⟨_,v,vp,iv⟩:=(er i).mp ie
    obtain ⟨j,ja,vj⟩:=gb.1.1.2.2 v vp
    refine ⟨j,ja,⟨v,vp,iv,vj⟩,?_⟩
    rintro t ⟨s,sp,is,st⟩
    obtain rfl: v=s:=(fn0_function_l K iso.fn_l).1.2 i v s iv is
    exact gb.1.1.1.2 v j t vj st
  have mb:M.IsSetBijectionFromTo J M0 E a:=by
    refine ⟨⟨mf,?_⟩,?_⟩
    · intro i j k ik jk
      obtain ⟨_,v,_,iv,vk⟩:=(mr i k).mp ik
      obtain ⟨_,t,_,jt,tk⟩:=(mr j k).mp jk
      obtain rfl: v=t:=gb.1.2 v t k vk tk
      exact iso.inj_l iv jt
    · intro j ja
      obtain ⟨v,vp,vj⟩:=gb.2 j ja
      obtain ⟨i,iw,iv⟩:=onto vp
      have ie: M.mem i E:=(er i).mpr ⟨iw,v,vp,iv⟩
      exact ⟨i,ie,(mr i j).mpr ⟨ie,v,vp,iv,vj⟩⟩
  refine ⟨a,va,oa,E,M0,dr,mb,?_⟩
  intro i j k l ik jl
  obtain ⟨ie,v,vp,iv,vk⟩:=(mr i k).mp ik
  obtain ⟨je,t,tp,jt,tl⟩:=(mr j l).mp jl
  have iw:=((er i).mp ie).1
  have jw:=((er j).mp je).1
  have qr: (∃m,Np_d J NP i j m∧Rd_entry_d m one d)↔i=j∨Rd_entry_d v t H:=by
    refine (zhu_raw_diagram_read Z np nr iw jw raw).trans ?_
    constructor
    · rintro ⟨a,_,b,_,ia,jb,h⟩
      obtain rfl: v=a:=(fn0_function_l K iso.fn_l).1.2 i v a iv ia
      obtain rfl: t=b:=(fn0_function_l K iso.fn_l).1.2 j t b jt jb
      exact h
    · intro h
      exact ⟨v,vp,t,tp,iv,jt,h⟩
  refine ⟨?_,?_⟩
  · rintro ⟨ne,m,ijm,mone⟩
    exact (cmp vk tl).mp (((qr.mp ⟨m,ijm,mone⟩)).resolve_left (fun eq=>ne (fun x=>by rw [eq])))
  · intro kl
    have ne:¬ M.SameMembers i j:=fun e=>by
      have same:=Z.1.eq_of_same_members _ _ e
      have eq:=mf.1.2 i k l ik (same.symm▸jl)
      exact KP.mem_irrefl_d K k (eq.symm▸kl)
    obtain ⟨m,ijm,mone⟩:=qr.mpr (.inr ((cmp vk tl).mpr kl))
    exact ⟨ne,m,ijm,mone⟩

#print axioms zhu_raw_diagram_rank
end UltimateL.RouteCol
