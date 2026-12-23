import UltimateL_WoodinGHUnionOrderComplete

/-! Replace every malformed order by the empty strict relation, preserving all genuine ordinal rankings. -/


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

include real ad dc th in
set_option maxHeartbeats 3200000 in
theorem gh_union_order_clean (ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P)) :
    ∃ Q, GhUnionTriple Z w R θ (GhUnionOrder Z w R Q) ∧
      (∀ d, M.mem d R → ∃ η F, GhUnionRanking Z w R Q d η F) ∧
      ∀ d, M.mem d R → ∀ η F, GhUnionRanking Z w R P d η F → GhUnionRanking Z w R Q d η F := by
  obtain ⟨N,np,_⟩ := gh_pairing_od Z real
  obtainₛ Q,_rel,read := ⟪d,u ∈ R | GhUnionOrderValid(w,R,N,P,d) ∧ rd_entry0_sat_l(d,u,P)⟫ using J
  have cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P) := gh_union_order_test Z real ad dc th @ep
  have test : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b Q) := by
    apply gh_pc_restrict Z real read
    intro a b na nb
    exact gh_pc_and Z real ad dc th (gh_union_order_valid_pc Z real ad dc th np @cmp na) (ep na nb)
  have keep d (dr : M.mem d R) η F (rank : GhUnionRanking Z w R P d η F) :
      GhUnionRanking Z w R Q d η F := by
    refine ⟨rank.1,rank.2.1,rank.2.2.1,?_⟩
    intro x xr y yr
    refine Iff.trans ?_ (rank.2.2.2 x xr y yr)
    exact exists_congr fun u => and_congr_right fun ur => and_congr_right fun _ =>
      (read d u).trans ((and_iff_right dr).trans ((and_iff_right ur).trans
        (and_iff_right (gh_union_rank_valid Z real rank))))
  refine ⟨Q,gh_union_order_test Z real ad dc th @test,?_,keep⟩
  intro d dr
  by_cases valid : GhUnionOrderValid Z w R N P d
  · obtain ⟨η,F,rank⟩ := gh_union_valid_rank Z real dc np valid
    exact ⟨η,F,keep d dr η F rank⟩
  have empty {x y} : ¬ GhUnionOrder Z w R Q d x y := by
    rintro ⟨u,_,_,du⟩
    exact valid ((read _ _).mp du).2.2.1
  apply gh_union_valid_rank Z real dc np
  refine ⟨fun _ _ _ _ h => (empty h).elim,fun _ _ _ _ _ _ h => (empty h).elim,?_⟩
  rintro ⟨s,_,path⟩
  obtain ⟨i,_,iw⟩ := real.1.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,uv⟩ := path i iw
  exact empty uv

variable (height : GhUnionHeight (M:=M) U δ) (cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P))

include real idx ad dc th un height cmp in
theorem gh_union_rank_length (dr : M.mem d R) (rank : GhUnionRanking Z w R P d η F) :
    M.mem η δ := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have pc : GhBinaryTest Z w R θ (GhUnionOrder Z w R P d) := by
    intro a b na nb
    exact gh_pc_pin_real Z real ad dc th co dr (fun t c => GhUnionOrder Z w R P c (a t) (b t))
      (cmp co.2.1 (gh_real_comp Z real na co.1) (gh_real_comp Z real nb co.1))
  apply (height η).mpr
  refine ⟨gh_union_carrier_member Z real idx ad dc un ?_,rank.1⟩
  apply gh_union_of_binary Z real idx ad dc th rank.1.transitive rank.2.1 rank.2.2.1
    (test:=GhUnionOrder Z w R P d) @pc
  exact fun _ _ _ _ ax by' => gh_union_order_read Z rank ax by'

theorem gh_union_rank_unique (cover : GhUnionPairCover Z w R P H) (dr : M.mem d R)
    (a : GhUnionRanking Z w R P d η F) (b : GhUnionRanking Z w R P d ν G)
    (xi : Rd_entry_d x i F) (xj : Rd_entry_d x j G) : i = j := by
  have no := fun h => KP.mem_irrefl_d K i (gh_union_compare_sound Z a a xi xi (H:=H) h)
  rcases KP.ordinal_trichotomy_l K (a.1.mem (a.2.1.output_mem_of_pairMember xi))
      (b.1.mem (b.2.1.output_mem_of_pairMember xj)) with e|ij|ji
  · exact e
  · exact (no ((gh_union_compare_iff Z a b cover dr xi xj).mpr ij)).elim
  exact (no ((gh_union_compare_iff Z b a cover dr xj xi).mpr ji)).elim

#print axioms gh_union_order_clean
#print axioms gh_union_rank_length
#print axioms gh_union_rank_unique
end UltimateL.Intro.RankMarker
