import UltimateL_WoodinGHDiagonalNodeChart

/-! A second bound below Θ, this time for the trees representing
the individual membership tests in a node chart. Definability from
the same parameter and the node is retained. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable (th : Theta J R θ) (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x)

set_predicate GhNodeSet / ghNodeSet_m (R G d Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ R ∧ ∃ B, rd_entry0_sat_l(x,B,G) ∧ d ∈ B⟫

set_predicate GhNodeSupport / ghNodeSupport_m (w R G a d p) in M using Z, Z.1, J :=
  ⟪∃ Q H Y T q, Formula.satisfies_isCartesianProduct_iff(Q,w,p) ∧
    fseq_space_sat_l(w,Q,H) ∧ GhNodeSet(R,G,d,Y) ∧
    GhTreeCode(w,R,Q,H,T,Y) ∧ GhValue(q,a,d,T)⟫

theorem gh_node_pool (fn : M.IsSetFunction J G)
    (onto : ∀ Y, M.MemberSubset Y F → ∃ r, M.mem r R ∧ Rd_entry_d r Y G) :
    GhPoolCover Z R F := by
  obtainₛ V,un := ⟪R ∪ F⟫
  obtainₛ L,rel,read := ⟪r,d ∈ V | ∃ Y, rd_entry0_sat_l(r,Y,G) ∧ d ∈ Y ∧
    ∀ s ∈ Y, GhEqual(s,d)⟫
  refine ⟨L,⟨rel.1,?_⟩,?_⟩
  · intro r d e rd re
    obtain ⟨_,_,Y,ry,_,single⟩ := (read _ _).mp rd
    obtain ⟨_,_,T,rt,et,_⟩ := (read _ _).mp re
    obtain rfl := fn.2 r Y T ry rt
    exact (single e et).symm
  intro d df
  obtainₛ Y,y := ⟪{d}⟫
  obtain ⟨r,rr,ry⟩ := onto Y (fun s sy => ((y s).mp sy).symm ▸ df)
  exact ⟨r,rr,(read _ _).mpr ⟨(un _).mpr (.inl rr),(un _).mpr (.inr df),Y,ry,
    (y d).mpr rfl,fun s sy => (y s).mp sy⟩⟩

include real ad dc th sub seed all in
set_option maxHeartbeats 2000000 in
theorem gh_node_support_bound (fn : M.IsSetFunction J G)
    (onto : ∀ Y, M.MemberSubset Y F → ∃ r, M.mem r R ∧ Rd_entry_d r Y G)
    (cols : GhDefinableColumns Z w R θ G a F) :
    ∃ η, M.mem η θ ∧ ∀ d, M.mem d F → ∃ p, M.mem p η ∧ GhNodeSupport Z w R G a d p := by
  obtainₛ V,un := ⟪F ∪ θ⟫
  obtainₛ W,_rel,law := ⟪d,p ∈ V | GhNodeSupport(w,R,G,a,d,p)⟫ using J
  have total d (df : M.mem d F) : ∃ p, M.mem p θ ∧ Rd_entry_d d p W := by
    obtainₛ Y,y := ⟪x ∈ R | ∃ B, rd_entry0_sat_l(x,B,G) ∧ d ∈ B⟫
    obtain ⟨b,pair,P,pt,I,U,idx,ou,pres,read⟩ := cols d df Y y
    obtain ⟨p,Q,H,T,small,pr,space,tree,ot,proj⟩ :=
      gh_ob_tree_of_presentation Z real ad dc th pt idx pres ou
    obtain ⟨q,ev⟩ := (ob_code_l J Z).mp ot
    refine ⟨p,small,(law d p).mpr ⟨(un _).mpr (.inl df),(un _).mpr (.inr small),
      Q,H,Y,T,q,pr,space,y,⟨tree,?_⟩,b,pair,ev⟩⟩
    intro x xr
    exact (proj x (fn0_of_function_l K ((real.2 x).mp xr))).trans
      ((read x).trans (and_iff_right xr)).symm
  obtain ⟨η,et,bd⟩ := gh_cover_rank_bound Z real sub seed all th (gh_node_pool Z fn onto) total
  refine ⟨η,et,?_⟩
  intro d df
  obtain ⟨p,pe,dp⟩ := bd d df
  exact ⟨p,pe,((law d p).mp dp).2.2⟩

#print axioms gh_node_pool
#print axioms gh_node_support_bound
end UltimateL.Intro.RankMarker
