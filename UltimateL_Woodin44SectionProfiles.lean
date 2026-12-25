import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionRank
import YesMetaZFC.SetTheory.Collapse.RelationRank
/-! Item 4 / positive tree.  In ZF, arbitrary negative-section
rank certificates can be replaced by one *canonical internal table*
of actual height functions on the very same sections, without choosing
certificates for all reals. An entry of this table is a rank in a tree
section, not an estimate of the size of the family of rank profiles. -/
namespace UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate SectionHeight / sectionHeight_m (w Q T y G) in M using I :=
  ⟪∃ C D, Mh_section_d(w,Q,T,y,C) ∧ Edge_d(w,C,D) ∧ Wr_d(C,D,G)⟫

include Z in
private theorem section_one {w Q T y C D : M.Domain}
    (a : Mh_section_d w Q T y C) (b : Mh_section_d w Q T y D) : C=D := by
  apply Z.1.eq_of_same_members
  intro s
  exact ⟨fun sc => (b.2 s (a.1 s sc)).mpr ((a.2 s (a.1 s sc)).mp sc),
    fun sd => (a.2 s (b.1 s sd)).mpr ((b.2 s (b.1 s sd)).mp sd)⟩

include Z in
private theorem wf_of_section_rank {w Q F C D α H : M.Domain} (hw : M.IsOmega w)
    (words : Fseq_space_d I w Q F) (tree : Tree_d F C) (edge : Edge_d I w C D)
    (rank : Cg_rank_d w Q C α H) : Wf_rel_d C D := by
  intro A sub ne
  obtain ⟨s,sa,last⟩ := rank.minimal_l Z sub ne
  refine ⟨s,sa,?_⟩
  intro t ta ts
  have ext := ((edge.2 s t).mp ts).2.2
  obtain ⟨n,nw,m,mw,sf,tf,succ,sub'⟩ :=
    (tb_step_l Z hw words (tree.1 s (sub s sa)) (tree.1 t (sub t ta))).mpr ext
  obtain rfl := last t ta sub'
  obtain rfl := (fn0_function_l K sf).2.1.eq Z.1 (fn0_function_l K tf).2.1
  exact KP.mem_irrefl_d K _ succ.predecessor_mem

set_option maxHeartbeats 1400000 in
theorem section_height_unique_exists {w Q F T y C α H : M.Domain} (hw : M.IsOmega w)
    (words : Fseq_space_d I w Q F) (tree : Tree_d F T)
    (sec : Mh_section_d w Q T y C) (rank : Cg_rank_d w Q C α H) :
    ∃ G, SectionHeight Z w Q T y G ∧ ∀ G', SectionHeight Z w Q T y G' → G'=G := by
  obtain ⟨D,edge⟩ := tree_edges_l I Z w C
  have wf := wf_of_section_rank Z hw words (sec.tree_l Z words tree) edge rank
  obtain ⟨_,G,_,_,_,orig⟩ := wr_exists_l I Z wf
  refine ⟨G,⟨C,D,sec,edge,orig⟩,?_⟩
  rintro G' ⟨C',D',s',e',g'⟩
  obtain rfl := section_one Z s' sec
  obtain rfl := tree_edges_unique_l I Z.1 e' edge
  exact wr_unique_l I Z wf g' orig

set_option maxHeartbeats 1800000 in
theorem section_height_table {w Q F T Y : M.Domain} (hw : M.IsOmega w)
    (words : Fseq_space_d I w Q F) (tree : Tree_d F T)
    (neg : ∀ y, M.mem y Y → ∃ C α H, Mh_section_d w Q T y C ∧ Cg_rank_d w Q C α H) :
    ∃ V P, M.IsSetFunctionFromTo I P Y V ∧
      ∀ y G, Rd_entry_d y G P ↔ M.mem y Y ∧ SectionHeight Z w Q T y G := by
  have un (y) (hy : M.mem y Y) := (neg y hy).elim (fun C h => h.elim (fun α h => h.elim
    (fun H a => section_height_unique_exists Z hw words tree a.1 a.2)))
  obtainₛ V,vv,P,fn,read := ⟪y ∈ Y ↦ G | SectionHeight(w,Q,T,y,G)⟫ using I
  case unique => intro y hy G G' a b; obtain ⟨g,_,u⟩ := un y hy; exact (u G a).trans (u G' b).symm
  exact ⟨V,P,fn,read⟩

theorem height_strict {w Q T y G a b u v : M.Domain} (h : SectionHeight Z w Q T y G)
    (ua : Rd_entry_d a u G) (vb : Rd_entry_d b v G) (ab : Step_d I w a b) : M.mem v u := by
  obtain ⟨C,D,_,edge,rank⟩ := h
  have ac := (rank.2.1 a).mpr ⟨u,ua⟩
  have bc := (rank.2.1 b).mpr ⟨v,vb⟩
  exact ((rank.2.2 a u ua).2 v).mpr ⟨b,v,bc,(edge.2 a b).mpr ⟨ac,bc,ab⟩,vb,.inl rfl⟩

set_predicate RankCell / rankCell_m (P y h v) in M :=
  ⟪∃ G, rd_entry0_sat_l(y,G,P) ∧ rd_entry0_sat_l(h,v,G)⟫
set_predicate ProfileRow / profileRow_m (Y P h L) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(L) ∧ ∀ y v, rd_entry0_sat_l(y,v,L) ↔ y ∈ Y ∧ RankCell(P,y,h,v)⟫

include Z in
theorem profile_row_unique {Y P h L L' : M.Domain}
    (a : ProfileRow Z Y P h L) (b : ProfileRow Z Y P h L') : L=L' :=
  a.1.eq_of_pairMember_iff Z.1 b.1 (fun y v => (a.2 y v).trans (b.2 y v).symm)

set_option maxHeartbeats 1200000 in
theorem profile_row_exists {Y P V w Q T : M.Domain} (pf : M.IsSetFunctionFromTo I P Y V)
    (ok : ∀ y G, Rd_entry_d y G P → SectionHeight Z w Q T y G) (h : M.Domain) :
    ∃ L, ProfileRow Z Y P h L := by
  obtainₛ D,dom := ⟪y ∈ Y | ∃ v, RankCell(P,y,h,v)⟫
  have unique {y v v'} (a : RankCell (M:=M) P y h v) (b : RankCell (M:=M) P y h v') : v=v' := by
    obtain ⟨G,yg,gv⟩ := a
    obtain ⟨G',yg',gv'⟩ := b
    obtain rfl := pf.1.2 y G G' yg yg'
    obtain ⟨C,D,_,_,rank⟩ := ok y G yg
    exact rank.1.2 h v v' gv gv'
  obtainₛ S,ss,L,fn,read := ⟪y ∈ D ↦ v | RankCell(P,y,h,v)⟫ using I
  refine ⟨L,fn.1.1,fun y v => (read y v).trans ?_⟩
  exact ⟨fun a => ⟨((dom y).mp a.1).1,a.2⟩,fun a => ⟨(dom y).mpr ⟨a.1,v,a.2⟩,a.2⟩⟩

set_option maxHeartbeats 1500000 in
theorem source_node_profiles {Y P V w Q T : M.Domain} (pf : M.IsSetFunctionFromTo I P Y V)
    (ok : ∀ y G, Rd_entry_d y G P → SectionHeight Z w Q T y G) :
    ∃ Rows Tbl, M.IsSetFunctionFromTo I Tbl T Rows ∧ M.IsSetSurjectiveOnto I Tbl T Rows ∧
      ∀ h L, Rd_entry_d h L Tbl ↔ M.mem h T ∧ ProfileRow Z Y P h L := by
  have ex := profile_row_exists Z pf ok
  obtainₛ Rows,rng,Tbl,fn,read := ⟪h ∈ T ↦ L | ProfileRow(Y,P,h,L)⟫ using I
  case unique => exact fun _ _ _ _ a b => profile_row_unique Z a b
  refine ⟨Rows,Tbl,fn,?_,read⟩
  intro L hL
  obtain ⟨h,ht,p⟩ := (rng L).mp hL
  exact ⟨h,ht,(read h L).mpr ⟨ht,p⟩⟩

#print axioms source_node_profiles
#print axioms section_height_table
#print axioms height_strict
end UltimateL.Woodin44.SectionProfiles
