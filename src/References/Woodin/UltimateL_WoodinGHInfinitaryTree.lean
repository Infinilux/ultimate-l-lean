import UltimateL_WoodinGHInfinitaryIndex
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_option maxHeartbeats 1800000 in
/-- An ordinary ordinal-tree projection has an ordinal-indexed Boolean
diagram in ZF. The diagram and its cutoff are independent of x. -/
theorem gh_projection_boolean_diagram {w R S α Q F T : M.Domain}
    (real : Baire_d I w R) (words : Fseq_space_d I w w S)
    (op : M.IsOrdinal α) (prod : M.IsCartesianProduct I Q w α)
    (fs : Fseq_space_d I w Q F) (tree : Tree_d (M:=M) F T) :
    ∃ ν X H L Y i, M.IsOrdinal ν ∧ GhSmallDiagram (M:=M) ν S X H L Y ∧ M.mem i X ∧
      ∀ x, M.mem x R → ∀ V, Bsem_d I X H L Y x V → (Tp_projection_d I w w Q F T x ↔ M.mem i V) := by
  obtain ⟨ρ,h,ord,inj⟩ := gh_word_bound Z real.1 op prod fs
  obtain ⟨Λ,hart⟩ := ZF.exists_hartogsNumber Z I ρ
  obtain ⟨d,od,succ⟩ := KP.ordinal_successor_l K hart.1
  obtain ⟨z,hz,zw⟩ := real.1.1.1
  obtain ⟨o,suc,ow⟩ := real.1.1.2 z zw
  have ne : z ≠ o := fun eq => hz z (eq.symm ▸ suc.predecessor_mem)
  obtain ⟨U,ν,f,space,on',fi⟩ := gh_level_space Z real.1 ord inj od
  obtain ⟨E,C,B,g⟩ := gh_level_diagram Z w Q T S Λ z o space
  obtain ⟨root,lev⟩ := gh_level_exists Z z z Λ
  have ru := (space root).mpr ⟨z,zw,z,(fs z).mpr ⟨z,zw,ds_empty_fun_l I hz⟩,Λ,succ.predecessor_mem,lev⟩
  have wf := gh_level_wf Z g ne od
  obtain ⟨X,H,L,Y,i,diagram,ix,eval⟩ := gh_index_graph Z (C:=C) fi wf
    (fun a s _ p => ((g.lit a s).mp p).2.1) ru
  refine ⟨ν,X,H,L,Y,i,on',diagram,ix,?_⟩
  intro x xr W' ew
  obtain ⟨V,ev,_⟩ := bsem_exists_unique_l I Z wf C B x
  obtain ⟨A,sec⟩ := mh_section_exists_l Z.1 (ZF.separates_l Z) w Q T x
  have st := Mh_section_d.tree_l Z fs tree sec
  have fx := (real.2 x).mp xr
  have law := gh_level_law Z g ne ev real.1 fs words fx sec zw ow od succ
  have surv := gh_survival_iff_branch Z real.1 fs st ord inj hart od succ.predecessor_mem hz zw law
  have read : GhSurvives (M:=M) z V z Λ ↔ M.mem root V := by
    constructor
    · rintro ⟨a,av,p,pr,ap⟩
      obtain ⟨q,qr,rq⟩ := lev
      obtain rfl := I.unique pr qr
      exact I.unique ap rq ▸ av
    · exact fun rv => ⟨root,rv,lev⟩
  refine Iff.trans ?_ (surv.symm.trans (read.trans (eval x V W' ev ew)))
  constructor
  · rintro ⟨p,hp⟩
    have br := (mh_branch_iff_l Z real.1 fs).mpr hp
    exact ⟨p,hp.1,(Mh_section_d.branch_l Z real.1 fs sec hp.1 br.2.1).mpr br⟩
  · rintro ⟨p,pf,pb⟩
    exact ⟨p,(mh_branch_iff_l Z real.1 fs).mp
      ((Mh_section_d.branch_l Z real.1 fs sec pf (fn0_of_function_l K fx)).mp pb)⟩

/-- A Suslin representation in the same-real AD overmodel suffices.
The smaller model need not contain that tree. -/
theorem gh_local_infinity_borel_of_suslin {w R A : N.Domain}
    (inner : Im_d e.map) (nr : Baire_d J w R) (real : Baire_d I (e.map w) (e.map R))
    (ad : AD_d I) (ar : N.MemberSubset A R) {α Q F T : M.Domain}
    (op : M.IsOrdinal α) (prod : M.IsCartesianProduct I Q (e.map w) α)
    (fs : Fseq_space_d I (e.map w) Q F) (tree : Tree_d (M:=M) F T)
    (proj : ∀ x, Tp_projection_d I (e.map w) (e.map w) Q F T x ↔ M.mem x (e.map A)) :
    GhLocalInfinityBorel W R A := by
  obtain ⟨θ,th⟩ := theta_exists W R
  obtain ⟨S,words⟩ := ZF.fseq_space_exists_l J W nr.1 w
  have words' := image_fseq_l W Z e.map e.inj e.full nr.1 real.1 words
  obtain ⟨ν,X,H,L,Y,i,on',g,ix,read⟩ := gh_projection_boolean_diagram Z real words' op prod fs tree
  refine gh_local_infinity_borel_of_diagram Z W e inner nr th words real ad ar on' g.nodes g.wf ix ?_
    (fun x xr V ev => (proj x).symm.trans (read x xr V ev))
  rintro a s _ ⟨p,pr,pb⟩
  obtain ⟨_,_,_,ss,pr'⟩ := g.labels p pb
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
  exact ss

#print axioms gh_projection_boolean_diagram
#print axioms gh_local_infinity_borel_of_suslin
end UltimateL.Intro.RankMarker
