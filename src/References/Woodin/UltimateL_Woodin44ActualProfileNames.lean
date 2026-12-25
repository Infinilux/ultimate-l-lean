import UltimateL_Woodin44ProfileRetag
import UltimateL_Woodin44LeftmostProfileTree
import UltimateL_WoodinGHRealSplit

/-! Native real names for the actual leftmost-source rows.
A real decodes by the parameter-free even/odd split; the first
component's fixed zero-th digit is the length, the other component
is the original positive input.  There is no choice of branches or
of a real representative for an arbitrary tagged profile. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhActualNamedNode / ghActualNamedNode_m (w Q H T R B S o a h) in M using Z, J, Z.1 :=
  ⟪h ∈ S ∧ ∃ c ∈ R, ∃ x ∈ R, ∃ n ∈ w, ∃ b,
    GhSplit(w,a,c,x) ∧ rd_entry0_sat_l(o,n,c) ∧ x ∈ B ∧ GhChartLeftmost(w,Q,H,T,x,b) ∧
    fn0_sat_l(n,Q,h) ∧ h ⊆ b⟫

theorem gh_actual_named_node_onto {w Q H T R B S o : M.Domain}
    (real : Baire_d J w R) (ow : M.mem o w) (sp : Fseq_space_d J w Q H)
    (core : GhActualLeftCore Z w Q H T R B S) {h : M.Domain} (hs : M.mem h S) :
    ∃ a, M.mem a R ∧ GhActualNamedNode Z w Q H T R B S o a h := by
  obtain ⟨hh,x,b,xr,xb,left,half⟩ := (core h).mp hs
  obtain ⟨n,nw,hf⟩ := (sp h).mp hh
  obtain ⟨c,cf,cr⟩ := ZF.exists_constantFunction Z J (source:=w) nw
  have cR := (real.2 c).mpr cf
  obtain ⟨a,ar,split⟩ := gh_split_pair Z real cR xr
  exact ⟨a,ar,hs,c,cR,x,xr,n,nw,b,split,(cr o n).mpr ⟨ow,rfl⟩,xb,left,
    fn0_of_function_l K hf,half⟩

theorem gh_actual_named_node_unique {w κ Q H T R B S o a h h' : M.Domain}
    (real : Baire_d J w R) (κo : M.IsOrdinal κ) (pair : M.IsCartesianProduct J Q w κ)
    (name : GhActualNamedNode Z w Q H T R B S o a h)
    (name' : GhActualNamedNode Z w Q H T R B S o a h') : h=h' := by
  obtain ⟨_,c,cr,x,_,n,_,b,split,on,_,left,hf,hb⟩ := name
  obtain ⟨_,d,_,y,_,m,_,b',split',om,_,left',gf,gb⟩ := name'
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 split split'
  obtain rfl : n=m := ((real.2 c).mp cr).1.2 o n m on om
  obtain rfl := gh_chart_leftmost_unique Z real.1 κo pair left left'
  apply hf.ext_l Z.1 gf
  intro i iw
  obtain ⟨v,_,iv⟩ := hf.2.1 i iw
  obtain ⟨v',_,iv'⟩ := gf.2.1 i iw
  have up (j value P : M.Domain) (r : Rd_entry_d j value P) (sub : M.MemberSubset P b) :
      Rd_entry_d j value b := by
    obtain ⟨k,hk,kj⟩ := r
    exact ⟨k,hk,sub k kj⟩
  have eq := left.1.1.1.2 i v v' (up i v h iv hb) (up i v' h' iv' gb)
  exact ⟨v,iv,eq ▸ iv'⟩

/-- An actual graph in D of exactly the valid names and all tagged
rows on the chosen leftmost core; invalid names simply have no graph
value here.  Distinct names for the same row are permitted. -/
theorem gh_actual_left_profile_names {w κ Q H T R B S o Col Tbl P Rows : M.Domain}
    (real : Baire_d J w R) (ow : M.mem o w) (κo : M.IsOrdinal κ)
    (pair : M.IsCartesianProduct J Q w κ) (sp : Fseq_space_d J w Q H)
    (core : GhActualLeftCore Z w Q H T R B S)
    (col : M.IsSetFunctionFromTo J Col S P) (tbl : M.IsSetFunctionFromTo J Tbl S Rows) :
    ∃ Names, M.IsSetFunction J Names ∧
      (∀ a v, Rd_entry_d a v Names ↔ M.mem a R ∧
        ∃ h, GhActualNamedNode Z w Q H T R B S o a h ∧ GhProfileNodeKey Col Tbl h v) ∧
      ∀ h v, M.mem h S → GhProfileNodeKey Col Tbl h v → ∃ a, M.mem a R ∧ Rd_entry_d a v Names := by
  obtain ⟨Keys,keys⟩ := ZF.exists_cartesianProduct Z J P Rows
  obtainₛ U,un := ⟪R ∪ Keys⟫
  obtainₛ Names,rel,rd := ⟪a,v ∈ U | a ∈ R ∧ ∃ h,
    GhActualNamedNode(w,Q,H,T,R,B,S,o,a,h) ∧ GhProfileNodeKey(Col,Tbl,h,v)⟫ using J
  have read a v : Rd_entry_d a v Names ↔ M.mem a R ∧
        ∃ h, GhActualNamedNode Z w Q H T R B S o a h ∧ GhProfileNodeKey Col Tbl h v := by
    refine (rd a v).trans ⟨fun h => h.2.2,?_⟩
    rintro ⟨ar,h,valid,key⟩
    obtain ⟨s,r,hs,hr,kp⟩ := (id key)
    exact ⟨(un a).mpr (.inl ar),(un v).mpr (.inr ((keys v).mpr ⟨s,col.output_mem_of_pairMember hs,r,tbl.output_mem_of_pairMember hr,kp⟩)),
      ar,h,valid,key⟩
  refine ⟨Names,⟨rel.1,?_⟩,read,?_⟩
  · intro a v v' av av'
    obtain ⟨_,h,nh,s,r,hs,hr,vp⟩ := (read a v).mp av
    obtain ⟨_,h',nh',s',r',hs',hr',vp'⟩ := (read a v').mp av'
    obtain rfl := gh_actual_named_node_unique Z real κo pair nh nh'
    obtain rfl := col.1.2 h s s' hs hs'
    obtain rfl := tbl.1.2 h r r' hr hr'
    exact kpair_unique_l M Z.1 vp vp'
  · intro h v hs key
    obtain ⟨a,ar,valid⟩ := gh_actual_named_node_onto Z real ow sp core hs
    exact ⟨a,ar,(read a v).mpr ⟨ar,h,valid,key⟩⟩

#print axioms gh_actual_named_node_onto
#print axioms gh_actual_named_node_unique
#print axioms gh_actual_left_profile_names
end UltimateL.Intro.RankMarker
