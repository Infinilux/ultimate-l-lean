import UltimateL_WoodinGHFixedTruthMinimum

/-! Both evaluators may change outside the base. Between two actual base
assignments a written value necessarily belongs to the base value set:
read that entry in the target assignment. This transports *all* fixed
prefixes and their internal minimum, not only a selected path. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w X A V R E U S D F m k g s a l h : M.Domain}
variable {W Y P U' S' D' : M.Domain}

set_option maxHeartbeats 5200000 in
theorem gh_fixed_edge_transfer (base : GhStableSpace Z w X A) (xw : M.MemberSubset X W)
    (ap : M.MemberSubset A P) (left : GhTruthRows Z A V R E W Y P F m)
    (right : GhTruthRows Z A U S D U' S' D' F m) (aa : M.mem a A) (ha : M.mem h A)
    (go : GhTruthEdge Z w V R E U S D F m s a l h) :
    GhTruthEdge Z w W Y P U' S' D' F m s a l h := by
  obtain ⟨sm,_,lm,ls,_,c,i,j,rd,ops⟩ := go
  have src := left s sm a aa
  have dst := right s sm a aa
  have src' := left l lm h ha
  have dst' := right l lm h ha
  refine ⟨sm,ap a aa,lm,ls,ap h ha,c,i,j,rd,?_⟩
  rcases ops with ⟨op,ir,jr,child,eq,sg⟩|⟨op,iw,child,⟨z,_,put⟩,sg⟩
  · left
    refine ⟨op,ir,jr,child,eq,?_⟩
    simpa only [GhRowSplit,← src,← dst,← src',← dst'] using sg
  right
  have zx := (base h ha).1.output_mem_of_pairMember ((put.2 i z).mpr (.inl ⟨rfl,rfl⟩))
  refine ⟨op,iw,child,⟨z,xw z zx,put⟩,?_⟩
  simpa only [GhRowSplit,← src,← dst,← src',← dst'] using sg

set_option maxHeartbeats 4900000 in
theorem gh_fixed_state_transfer (base : GhStableSpace Z w X A) (xw : M.MemberSubset X W)
    (ap : M.MemberSubset A P) (left : GhTruthRows Z A V R E W Y P F m)
    (right : GhTruthRows Z A U S D U' S' D' F m)
    (old : GhFixedTruthState Z w V R E U S D F m k g A s a) :
    GhFixedTruthState Z w W Y P U' S' D' F m k g A s a := by
  obtain ⟨T,prod⟩ := KP.kprod_exists_l K m A
  obtainₛ Q,sep := ⟪p ∈ T | ∀ j u, kpair0_sat_l(p,j,u) →
    GhFixedTruthState(w,W,Y,P,U',S',D',F,m,k,g,A,j,u)⟫ using J
  have read j u := gh_truth_read Z (r:=j) (u:=u) prod sep
  obtain ⟨⟨ga,_,path⟩,km,_,root,_⟩ := old
  have sign : GhRowSplit Z W Y P U' S' D' F m k g :=
    ⟨(left k km g ga).mp root.1,fun yes => root.2 ((right k km g ga).mpr yes)⟩
  have start : GhFixedTruthState Z w W Y P U' S' D' F m k g A k g :=
    ⟨⟨ga,ga,fun _ seed _ => seed⟩,gh_truth_start Z km (ap g ga) sign⟩
  have mark := (read k g).mpr ⟨km,ga,start⟩
  refine ((read s a).mp (path Q mark ?_)).2.2
  intro j b o t old step ta
  obtain ⟨_,ba,prev⟩ := (read j b).mp old
  have next := gh_fixed_edge_transfer Z base xw ap left right ba ta step
  exact (read o t).mpr ⟨next.2.2.1,ta,gh_prefix_extend Z prev next ta⟩

set_option maxHeartbeats 4700000 in
theorem gh_fixed_minimum_transfer (base : GhStableSpace Z w X A)
    (xv : M.MemberSubset X V) (xw : M.MemberSubset X W)
    (ae : M.MemberSubset A E) (ap : M.MemberSubset A P)
    (left : GhTruthRows Z A V R E W Y P F m) (right : GhTruthRows Z A U S D U' S' D' F m)
    (old : GhFixedTruthMinimum Z w V R E U S D F m k g A s a) :
    GhFixedTruthMinimum Z w W Y P U' S' D' F m k g A s a := by
  refine ⟨gh_fixed_state_transfer Z base xw ap left right old.1,?_⟩
  intro l h ls st
  apply old.2 l h ls
  exact gh_fixed_state_transfer Z base xv ae (fun j jm b ba => (left j jm b ba).symm)
    (fun j jm b ba => (right j jm b ba).symm) st

#print axioms gh_fixed_edge_transfer
#print axioms gh_fixed_state_transfer
#print axioms gh_fixed_minimum_transfer
end UltimateL.Intro.RankMarker
