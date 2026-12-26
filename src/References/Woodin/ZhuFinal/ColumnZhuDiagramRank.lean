import ColumnZhuDiagramGuard
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
/-- The entire finite guard on a full diagram d and an ordinal track h
gives an actual ordinal type bounded by its alphabet. -/
theorem zhu_guard_actual_rank {w P one d h β:M.Domain}
    (np:Npair_d J w P)(df:M.IsSetFunctionFromTo J d w w)
    (hf:M.IsSetFunctionFromTo J h w β)(ord:M.IsOrdinal β)
    (guard:ZhuDiagramGuard Z P one d h):
    ∃a,M.MemberSubset a β∧ZhuDiagramRank Z w P one d a:=by
  obtainₛ D,dr:=⟪i∈w | ZhuDiagActive(P,one,d,i)⟫ using J
  obtainₛ B,br:=⟪v∈β | ∃i∈D,rd_entry0_sat_l(i,v,h)⟫
  have sub:M.MemberSubset B β:=fun b hb=>((br b).mp hb).1
  obtain ⟨a,m,mr⟩:=or_subset_rank_l J Z ord sub
  have bound: M.MemberSubset a β:=(or_subset_rank_below_l J Z ord sub mr).2
  have mf:=mr.2.1.1.1
  have comp {i j u v} (id:M.mem i D)(jd:M.mem j D)(iu:Rd_entry_d i u h)(jv:Rd_entry_d j v h):=
    zhu_guard_diagram_compare Z np df hf ord guard ((dr i).mp id).2 ((dr j).mp jd).2 iu jv
  obtainₛ (point) g,gf,gr:=⟪i∈D ↦ s∈a | ∃v∈B,rd_entry0_sat_l(i,v,h)∧rd_entry0_sat_l(v,s,m)⟫ using J
  case value =>
    intro i id
    obtain ⟨v,vβ,iv⟩:=hf.2.2 i ((dr i).mp id).1
    have vb:= (br v).mpr ⟨vβ,i,id,iv⟩
    obtain ⟨s,sa,vs⟩:=mf.2.2 v vb
    refine ⟨s,sa,⟨v,vb,iv,vs⟩,?_⟩
    rintro t ⟨u,ub,iu,ut⟩
    obtain rfl:=hf.1.2 i u v iu iv
    exact mf.1.2 u s t vs ut
  have bij:M.IsSetBijectionFromTo J g D a:=by
    refine ⟨⟨gf,?_⟩,?_⟩
    · intro i j s ig jg
      obtain ⟨id,v,vb,iv,vs⟩:=(gr i s).mp ig
      obtain ⟨jd,u,ub,ju,us⟩:=(gr j s).mp jg
      have vu:=mr.2.1.1.2 v u s vs us
      exact (comp id jd iv ju).1.mpr vu
    · intro s sa
      obtain ⟨v,vb,vs⟩:=mr.2.1.2 s sa
      obtain ⟨_,i,id,iv⟩:=(br v).mp vb
      exact ⟨i,id,(gr i s).mpr ⟨id,v,vb,iv,vs⟩⟩
  refine ⟨a,bound,mr.1,D,g,dr,bij,?_⟩
  intro i j s t ig jg
  obtain ⟨id,v,vb,iv,vs⟩:=(gr i s).mp ig
  obtain ⟨jd,u,ub,ju,ut⟩:=(gr j t).mp jg
  have rel:M.mem v u↔M.mem s t:=by
    refine ⟨fun vu=>(mr.2.2 u t ut s).mpr ⟨v,vb,vu,vs⟩,?_⟩
    intro st
    obtain ⟨p,pb,pu,ps⟩:=(mr.2.2 u t ut s).mp st
    exact mr.2.1.1.2 p v s ps vs ▸ pu
  exact (comp id jd iv ju).2.trans rel

include Z in
theorem zhu_diagram_rank_unique {w P one d a b:M.Domain}
    (r:ZhuDiagramRank Z w P one d a)(s:ZhuDiagramRank Z w P one d b):a=b:=by
  obtain ⟨oa,D,f,dr,fb,fr⟩:=r
  obtain ⟨ob,E,g,er,gb,gr⟩:=s
  obtain rfl:D=E:=Z.1.eq_of_same_members _ _ (fun i=>(dr i).trans (er i).symm)
  -- Compare the two actual ordinal positions for every diagram index.
  obtainₛ Bad,bread:=⟪i∈a | ∃j∈D,∃v,rd_entry0_sat_l(j,i,f)∧rd_entry0_sat_l(j,v,g)∧i≠v⟫
  have same j i v (ji:Rd_entry_d j i f)(jv:Rd_entry_d j v g):i=v:=by
    apply Classical.byContradiction
    intro ne
    obtain ⟨i₀,ib,min⟩:=KP.mem_minimal_exists_d K
      ⟨i,(bread i).mpr ⟨fb.1.1.output_mem_of_pairMember ji,j,fb.1.1.input_mem_of_pairMember ji,v,ji,jv,
        ne⟩⟩
    obtain ⟨i₀a,j₀,j₀D,v₀,j₀i,j₀v,bad⟩:=(bread i₀).mp ib
    have lower {k p q} (kp:Rd_entry_d k p f)(kq:Rd_entry_d k q g)(pi:M.mem p i₀):p=q:=by
      apply Classical.byContradiction
      intro no
      exact min p ((bread p).mpr ⟨fb.1.1.output_mem_of_pairMember kp,k,fb.1.1.input_mem_of_pairMember kp,q,kp,kq,
        no⟩) pi
    apply bad
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pi
      obtain ⟨k,kD,kp⟩:=fb.2 p (oa.transitive i₀ i₀a p pi)
      obtain ⟨q,qb,kq⟩:=gb.1.1.2.2 k kD
      exact (lower kp kq pi).symm ▸ (gr k j₀ q v₀ kq j₀v).mp ((fr k j₀ p i₀ kp j₀i).mpr pi)
    · intro pv
      obtain ⟨k,kD,kq⟩:=gb.2 p (ob.transitive v₀ (gb.1.1.output_mem_of_pairMember j₀v) p pv)
      obtain ⟨q,qa,kp⟩:=fb.1.1.2.2 k kD
      have qi: M.mem q i₀:=(fr k j₀ q i₀ kp j₀i).mp ((gr k j₀ p v₀ kq j₀v).mpr pv)
      exact lower kp kq qi ▸ qi
  apply Z.1.eq_of_same_members
  intro i
  constructor
  · intro ia
    obtain ⟨j,jD,ji⟩:=fb.2 i ia
    obtain ⟨v,vb,jv⟩:=gb.1.1.2.2 j jD
    exact (same j i v ji jv).symm▸vb
  · intro ib
    obtain ⟨j,jD,jv⟩:=gb.2 i ib
    obtain ⟨v,va,ji⟩:=fb.1.1.2.2 j jD
    exact same j v i ji jv▸va

#print axioms zhu_guard_actual_rank
#print axioms zhu_diagram_rank_unique
end UltimateL.RouteCol
