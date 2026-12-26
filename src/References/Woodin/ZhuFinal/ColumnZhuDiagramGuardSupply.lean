import ColumnZhuDiagramRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_diagram_rank_guard {w P one d a β o:M.Domain}
    (np:Npair_d J w P)(df:M.IsSetFunctionFromTo J d w w)
    (rank:ZhuDiagramRank Z w P one d a)(sub:M.MemberSubset a β)(oβ:M.mem o β):
    ∃h,M.IsSetFunctionFromTo J h w β∧ZhuDiagramGuard Z P one d h:=by
  obtain ⟨oa,D,f,dr,fb,fr⟩:=rank
  obtainₛ (point) h,hf,hr:=⟪i∈w ↦ v∈β | rd_entry0_sat_l(i,v,f)∨(i∉D∧v=o)⟫ using J
  case value =>
    intro i iw
    by_cases id:M.mem i D
    · obtain ⟨v,va,iv⟩:=fb.1.1.2.2 i id
      refine ⟨v,sub v va,.inl iv,?_⟩
      rintro u (iu|⟨nd,_⟩)
      · exact fb.1.1.1.2 i v u iv iu
      · exact (nd id).elim
    · refine ⟨o,oβ,.inr ⟨id,rfl⟩,?_⟩
      rintro u (iu|⟨_,eq⟩)
      · exact (id (fb.1.1.input_mem_of_pairMember iu)).elim
      · exact eq.symm
  refine ⟨h,hf,?_⟩
  intro i j u v k c ai aj iu jv ij kc
  have id:= (dr i).mpr ⟨hf.input_mem_of_pairMember iu,ai⟩
  have jd:= (dr j).mpr ⟨hf.input_mem_of_pairMember jv,aj⟩
  have ifu:Rd_entry_d i u f:=(((hr i u).mp iu).2).elim (fun t=>t) (fun p=>(p.1 id).elim)
  have jfv:Rd_entry_d j v f:=(((hr j v).mp jv).2).elim (fun t=>t) (fun p=>(p.1 jd).elim)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro same
    have eq:=Z.1.eq_of_same_members _ _ same
    have eq' := fb.1.1.1.2 i u v ifu (eq.symm▸jfv)
    exact fun p=>by rw [eq']
  · intro same
    have eq:=Z.1.eq_of_same_members _ _ same
    have eq':=fb.1.2 i j u ifu (eq.symm▸jfv)
    exact fun p=>by rw [eq']
  · intro ne
    exact ⟨fun eq=>(fr i j u v ifu jfv).mp ⟨ne,k,ij,(Z.1.eq_of_same_members _ _ eq)▸kc⟩,
      fun uv=>by
        obtain ⟨_,m,ijm,mone⟩:=(fr i j u v ifu jfv).mpr uv
        have eq:=np_unique_l J np ij ijm
        have ceq:=df.1.2 k c one kc (eq.symm▸mone)
        exact fun p=>by rw [ceq]⟩

#print axioms zhu_diagram_rank_guard
end UltimateL.RouteCol
