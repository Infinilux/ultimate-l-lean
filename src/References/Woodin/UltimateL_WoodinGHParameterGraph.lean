import UltimateL_WoodinGHParameterMember
import UltimateL_WoodinGHPairMap

/-! Pull back membership along a surjection, preserving every representative. A code real is accepted exactly when its two literal values form an edge. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable (range : GhDigitRange (M:=M) w C) (ef : Fn0_d w C E)
  (onto : M.IsSetSurjectiveOnto J E w C)
  (zw : M.mem z w) (ow : M.mem o w) (zo : z ≠ o)

variable (out : ∀ x, M.mem x R → ¬ M.mem x C)
  (law : ∀ u, M.mem u T ↔ u = R ∨ M.mem u R ∨ M.mem u C)
  (fn : M.IsSetFunctionFromTo J F R T)
  (read : ∀ x u, Rd_entry_d x u F ↔ M.mem x R ∧ GhParameterName (M:=M) w R f g E z o x u)

include real idx fn in
set_option maxHeartbeats 2700000 in
theorem gh_parameter_graph (tr : M.TransitiveSet T) (all : M.IsSetSurjectiveOnto J F R T) :
    ∃ P B, Wc_map_d R P T F ∧
      (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c B) ∧
      M.MemberSubset B R ∧
      ∀ a b c u v, GhCodePair w f g a b c → Rd_entry_d a u F → Rd_entry_d b v F →
        (M.mem c B ↔ M.mem u v) := by
  obtain ⟨B,P,sub,_,read,edge,wc⟩ := gh_forward_code Z real idx tr fn all
  refine ⟨P,B,wc,edge,read,sub,?_⟩
  intro a b c u v pair au bv
  have ar := fn.input_mem_of_pairMember au
  have br := fn.input_mem_of_pairMember bv
  constructor
  · intro cb
    exact (edge a b u v au bv).mp ((read a b).mpr ⟨ar,br,c,pair,cb⟩)
  intro uv
  obtain ⟨_,_,d,pair',db⟩ := (read a b).mp ((edge a b u v au bv).mpr uv)
  exact gh_pair_unique Z idx (fn0_of_function_l K ((real.2 a).mp ar))
    (fn0_of_function_l K ((real.2 b).mp br)) pair' pair ▸ db

#print axioms gh_parameter_graph
end UltimateL.Intro.RankMarker
