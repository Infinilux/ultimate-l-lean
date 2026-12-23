import UltimateL_WoodinGHResponseCover
import UltimateL_WoodinGHColumnTree

/-! One presented universal incidence relation suffices for the full measure cover of the alphabet. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable {s v k d p t e o : M.Domain}

variable (th : Theta J R θ)

set_option maxHeartbeats 2100000 in
set_predicate GhMatrix / ghMatrix_m (w R θ P) in M using Z, J, Z.1 :=
  ⟪∃ D G Y, fseq_space_sat_l(w,P,D) ∧ Formula.satisfies_isFunction_iff(G) ∧
    (∀ B, B ⊆ D → ∃ v ∈ R, rd_entry0_sat_l(v,B,G)) ∧
    GhIncidence(w,R,D,G,Y) ∧ GhPresented(w,R,θ,Y)⟫

include real ad dc th in
set_option maxHeartbeats 1800000 in
theorem gh_incidence_cover (pt : M.mem P θ) (matrix : GhMatrix Z w R θ P) :
    GhMeasureCover Z w R P := by
  obtain ⟨D,G,Y,space,gf,cover,code,pres⟩ := matrix
  obtain ⟨N,np,_⟩ := gh_pairing_od Z real
  obtain ⟨B,avoids,total⟩ := gh_row_relation Z real ad dc np th pt space G
  obtain ⟨p,small,I,F,index,h,read⟩ := pres
  have tree := gh_column_tree Z real ad dc np read code th small index h avoids
  exact gh_cover_of_rows Z real ad np gf cover space avoids (gh_tree_choice Z real total tree)

#print axioms gh_incidence_cover
end UltimateL.Intro.RankMarker
