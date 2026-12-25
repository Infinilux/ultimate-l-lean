import UltimateL_WoodinSTBranchTest

/-! Bounded tests of fixed-input fibres. The input and output
coordinates are the actual two digit maps of the repository. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTRead / ghSTRead_m (w l y c) in M using Z.1 :=
  ⟪fn0_sat_l(w,w,c) ∧ ∀ i ∈ w, ∀ a ∈ w,
    rd_entry0_sat_l(i,a,c) ↔ ∃ j ∈ w, rd_entry0_sat_l(i,j,l) ∧ rd_entry0_sat_l(j,a,y)⟫

theorem gh_st_read_delta {n} (w l y c : Term n) : (ghSTRead_m w l y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

set_predicate GhSTFixedPath / ghSTFixedPath_m (w p Q T l c y u) in M using Z :=
  ⟪GhSTBranch(w,p,Q,T,y,u) ∧ GhSTRead(w,l,y,c)⟫

theorem gh_st_fixed_path_delta {d} (w p Q T l c y u : Term d) :
    (ghSTFixedPath_m w p Q T l c y u).IsDelta0 :=
  .conj (gh_st_branch_delta ..) (gh_st_read_delta ..)

variable {w p Q T l c y u : M.Domain}
    (hw : M.IsOmega w) (lf : M.IsSetFunctionFromTo J l w w)
    (cf : M.IsSetFunctionFromTo J c w w)

include lf cf in
theorem gh_st_read (yf : Fn0_d w w y) :
    GhSTRead (M:=M) w l y c ↔ Re_d J l y c := by
  constructor
  · rintro ⟨_,atRow⟩
    refine ⟨cf.1.1,?_⟩
    intro i a
    constructor
    · intro ia
      obtain ⟨j,_,ij,ja⟩ := (atRow i (cf.input_mem_of_pairMember ia) a
        (cf.output_mem_of_pairMember ia)).mp ia
      exact ⟨j,ij,ja⟩
    rintro ⟨j,ij,ja⟩
    exact (atRow i (lf.input_mem_of_pairMember ij) a (yf.bound_l ja).2).mpr
      ⟨j,lf.output_mem_of_pairMember ij,ij,ja⟩
  intro re
  refine ⟨fn0_of_function_l K cf,?_⟩
  intro i _ a _
  refine (re.2 i a).trans ⟨?_,fun ⟨j,_,ij,ja⟩ => ⟨j,ij,ja⟩⟩
  rintro ⟨j,ij,ja⟩
  exact ⟨j,lf.output_mem_of_pairMember ij,ij,ja⟩

include hw lf cf in
theorem gh_st_fixed_path :
    GhSTFixedPath (M:=M) w p Q T l c y u ↔ GhTreeFiber Z w p Q T l c y u := by
  constructor
  · rintro ⟨node,read⟩
    exact ⟨(gh_st_branch Z hw).mp node,(gh_st_read Z lf cf node.1).mp read⟩
  rintro ⟨br,re⟩
  exact ⟨(gh_st_branch Z hw).mpr br,(gh_st_read Z lf cf br.1).mpr re⟩

#print axioms gh_st_fixed_path_delta
#print axioms gh_st_fixed_path
end UltimateL.Intro.RankMarker
