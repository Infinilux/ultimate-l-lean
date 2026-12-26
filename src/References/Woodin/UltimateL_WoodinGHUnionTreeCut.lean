import UltimateL_WoodinGHUnionNormCut
import UltimateL_WoodinGHShortCover
import UltimateL_WoodinGHSectionCofinal

/-! Trees over alphabets in the ordinal cut are absorbed by the same union, without requiring a complementary tree. A missed marked test therefore forces this cut strictly below Θ. -/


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

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)

include real idx ad dc th un height card in
set_option maxHeartbeats 2400000 in
theorem gh_union_short_matrix (pd : M.mem P δ) : GhMatrix Z w R θ P := by
  have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  obtain ⟨D,space⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtain ⟨ν,vd,inf,pv,_⟩ := ZF.common_cardinal_l J Z card.1 wd pd wd
  obtain ⟨η,H,ed,_,bij⟩ := ZF.small_enumeration_l J Z card vd
    (ZF.fseq_bound_l J Z real.1 inf pv space)
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨i,ie,_⟩ := bij.2 z ((space z).mpr ⟨z,zw,fn0_function_l K (gh_empty_word empty P)⟩)
  have eq : M.Equinumerous J η D := ⟨H,bij⟩
  have oe := card.1.mem ed
  exact gh_matrix_of_word_rank Z real ad dc th space (eq.symm Z J) oe
    ((gh_union_norm_iff Z real idx ad dc th un oe ⟨i,ie⟩).mp ((height η).mp ed).1)

include real idx ad dc th un in
theorem gh_union_one_tree (op : M.IsOrdinal P) (pu : M.mem P U)
    (er : M.MemberSubset E R) (tree : GhOrdinaryProjection Z w P E) : M.mem E U := by
  obtain ⟨δ,height,card,sub,_⟩ := gh_union_height Z real idx ad dc th un
  have pd := (height P).mpr ⟨pu,op⟩
  have pt := sub _ pd
  have mat := gh_union_short_matrix Z real idx ad dc th un height card pd
  have cover := gh_incidence_cover Z real ad dc th pt mat
  obtain ⟨Q,H,T,pair,space,tree,law⟩ := tree
  exact (gh_union_presented_iff Z real idx ad dc th un er).mpr
    (gh_wilson_tree Z dc real ad th pt pair space cover er tree law)

include un height card in
theorem gh_union_gap_height (gap : GhIndexedGap Z w R θ I x f g) : M.mem δ θ := by
  obtain ⟨A,S,ar,seed,all⟩ := gap.generator
  obtain ⟨E,er,pass⟩ := gap.start
  obtain ⟨κ,kt,bd⟩ := gh_omission_bounds_matrices Z gap.real gap.ad gap.dc gap.theta ar seed all
    gap.finite gap.minimum er (fun p => gap.miss ⟨decode,decode_closed,E,pass,p⟩)
  have no : ¬ M.mem κ δ := fun kd => bd κ kt (fun _ => id)
    (gh_union_short_matrix Z gap.real gap.idx gap.ad gap.dc gap.theta un height card kd)
  rcases KP.ordinal_trichotomy_l K card.1 (gap.theta.1.mem kt) with eq|lt|gt
  · exact eq.symm ▸ kt
  · exact gap.theta.1.transitive κ kt δ lt
  exact (no gt).elim

include un height card in
theorem gh_union_success_requires_long_tree (gap : GhIndexedGap Z w R θ I x f g)
    (er : M.MemberSubset E R) (pass : GhFixedGoal (M:=M) x f g E R)
    (op : M.IsOrdinal P) (tree : GhOrdinaryProjection Z w P E) : M.MemberSubset δ P := by
  rcases KP.ordinal_trichotomy_l K card.1 op with eq|lt|gt
  · exact eq ▸ fun _ => id
  · exact op.transitive.memberSubset lt
  have eu := gh_union_one_tree Z gap.real gap.idx gap.ad gap.dc gap.theta un op ((height _).mp gt).1 er tree
  exact (gap.miss ⟨decode,decode_closed,E,pass,
    (gh_union_presented_iff Z gap.real gap.idx gap.ad gap.dc gap.theta un er).mp eu⟩).elim

#print axioms gh_union_short_matrix
#print axioms gh_union_one_tree
#print axioms gh_union_gap_height
#print axioms gh_union_success_requires_long_tree
end UltimateL.Intro.RankMarker
