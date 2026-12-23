import UltimateL_WoodinGHUnionOrderCompare

/-! Any certificate forces the claimed comparison. A least right-hand rank prevents a false response. -/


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

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

set_predicate GhUnionExcess / ghUnionExcess_m (w R F G H d p k) in M using Z :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhUnionLink(w,R,H,d,p,a,b) ∧ rd_entry0_sat_l(b,k,G) ∧
    ∃ o, rd_entry0_sat_l(a,o,F) ∧ k ∈ o⟫

include Z in
theorem gh_union_raise (oi : M.IsOrdinal i) (oj : M.IsOrdinal j) (neg : ¬ M.mem i j)
    (kj : M.mem k j) : M.mem k i := by
  rcases KP.ordinal_trichotomy_l K oi oj with eq|lt|gt
  · exact eq.symm ▸ kj
  · exact (neg lt).elim
  exact oi.transitive _ gt _ kj

variable (left : GhUnionRanking Z w R P d η F) (right : GhUnionRanking Z w R P e ν G)

include left right in
theorem gh_union_response_excess (xi : Rd_entry_d x i F) (yj : Rd_entry_d y j G)
    (res : GhUnionResponse Z w R P H d e p x y) (neg : ¬ M.mem i j) :
    ∃ k, M.mem k j ∧ GhUnionExcess Z w R F G H d p k := by
  obtain ⟨a,ar,b,br,link,ax,by'⟩ := res
  obtain ⟨o,oe,ao⟩ := left.2.1.2.2 a ar
  obtain ⟨k,_,bk⟩ := right.2.1.2.2 b br
  have kj := (gh_union_order_read Z right bk yj).mp by'
  have oi := left.1.mem (left.2.1.output_mem_of_pairMember xi)
  have oj := right.1.mem (right.2.1.output_mem_of_pairMember yj)
  have ki := gh_union_raise Z oi oj neg kj
  exact ⟨k,kj,a,ar,b,br,link,bk,o,ao,gh_union_raise Z (left.1.mem oe) oi
    (fun lt => ax ((gh_union_order_read Z left ao xi).mpr lt)) ki⟩

include left right in
set_option maxHeartbeats 1850000 in
theorem gh_union_compare_sound (xi : Rd_entry_d x i F) (yj : Rd_entry_d y j G)
    (claim : GhUnionCompare Z w R P H d e x y) : M.mem i j := by
  obtain ⟨p,_,start,step⟩ := claim
  apply Classical.byContradiction
  intro neg
  obtainₛ X,read := ⟪k ∈ j | GhUnionExcess(w,R,F,G,H,d,p,k)⟫
  obtain ⟨k,kj,ex⟩ := gh_union_response_excess Z left right xi yj start neg
  obtain ⟨m,mx,min⟩ := KP.mem_minimal_exists_d K ⟨k,(read k).mpr ⟨kj,ex⟩⟩
  obtain ⟨mj,a,ar,b,br,link,bm,o,ao,mo⟩ := (read _).mp mx
  have me := left.1.transitive _ (left.2.1.output_mem_of_pairMember ao) _ mo
  obtain ⟨z,zr,zm⟩ := left.2.2.1 m me
  have res := step a ar b br link ((gh_union_order_read Z right bm yj).mpr mj)
    z zr ((gh_union_order_read Z left zm ao).mpr mo)
  obtain ⟨n,nm,fail⟩ := gh_union_response_excess Z left right zm bm res (KP.mem_irrefl_d K m)
  have oj := right.1.mem (right.2.1.output_mem_of_pairMember yj)
  exact min n ((read _).mpr ⟨oj.transitive _ mj _ nm,fail⟩) nm

#print axioms gh_union_raise
#print axioms gh_union_response_excess
#print axioms gh_union_compare_sound
end UltimateL.Intro.RankMarker
