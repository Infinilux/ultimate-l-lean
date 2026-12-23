import UltimateL_WoodinGHNormLimitChart
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G N κ η p q x y : M.Domain}

/- Keep the same input chart F through every limit. Its labels
are embedded by two zero routes, not by choosing representatives. -/
include real ad dc th idx in
theorem gh_rank_double_zero_lift
    (zw : M.mem z w) (fn : M.IsSetFunctionFromTo J F R S)
    (chart : GhNativeAt Z w R θ f g C H)
    (keep : ∀ a p q, M.mem a R → M.mem p R → M.mem q R →
      GhOmegaRoute (M:=M) w R f g z z p a → GhOmegaRoute (M:=M) w R f g z z q p →
      ∀ x, Rd_entry_d a x F → Rd_entry_d q x H) :
    GhStageLift Z w R θ f g F H := by
  let r := GhOmegaRoute (M:=M) w R f g z z
  let test a q := ∃ p, M.mem p R ∧ r p a ∧ r q p
  have pc : GhBinaryTest Z w R θ r := @gh_omega_route_pointclass _ Z w R θ f g z real ad dc th idx z zw
  obtain ⟨l,b,co⟩ := gh_coordinates Z real
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z chart
  apply gh_stage_lift_from_test Z real ad dc th idx (test:=test)
  · intro u v un vn
    apply gh_pc_ex Z real ad dc th co (body:=fun x p => r p (u x) ∧ r (v x) p)
    exact gh_pc_and Z real ad dc th (pc co.2.1 (gh_real_comp Z real un co.1))
      (pc (gh_real_comp Z real vn co.1) co.2.1)
  · intro a ar
    obtain ⟨p,pr,pa⟩ := gh_omega_route_onto (e:=z) Z real idx zw ar
    obtain ⟨q,qr,qp⟩ := gh_omega_route_onto (e:=z) Z real idx zw pr
    exact ⟨q,qr,p,pr,pa,qp⟩
  · rintro a q ar qr ⟨p,pr,pa,qp⟩ x
    have up := keep a p q ar pr qr pa qp
    refine ⟨up x,fun qx => ?_⟩
    obtain ⟨y,_,ay⟩ := fn.2.2 _ ar
    exact (fn0_function_l K wc.function).1.2 q y x (up y ay) qx ▸ ay

include real ad dc th idx in
set_option maxHeartbeats 1700000 in
theorem gh_rank_reassemble (level : Ja_d (M:=M) S β C)
    (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w)
    (zero : Ja_d (M:=M) S z S) (zb : M.mem z β)
    (seed : GhNativeAt Z w R θ f g S F)
    (single : ∀ p i j, Rd_entry_d p i N → Rd_entry_d p j N → i=j)
    (names : ∀ i, M.mem i β → ∃ p, M.mem p R ∧ Rd_entry_d p i N)
    (labels : GhRankLabels (M:=M) w R z f g S F N β L)
    (pc : GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g C L z C)) :
    ∃ H, GhIndexedJensenChart Z w R θ f g S β H ∧ GhStageLift Z w R θ f g F H := by
  let zk := ZF.models_kpi_l Z
  obtain ⟨_,_,_,wc,_,_,lit⟩ := gh_nativeAt_parts Z seed
  have fn := fn0_function_l K wc.function
  have sc := Relative.ja_mono_l S zk (level.1.transitive z zb) zero.2 level.2
  have tr := Relative.ja_transitive_l S zk wc.transitive level.2
  obtain ⟨D,table⟩ := gh_flat_table_exists Z w R z f g C L z C
  have sub p x (px : Rd_entry_d p x L) : M.mem x C := by
    obtain ⟨_,_,_,_,_,_,⟨_,tx⟩|⟨_,j,jb,_,jx⟩⟩ := (labels _ _).mp px
    · exact sc x (fn.output_mem_of_pairMember tx)
    · exact Relative.ja_mem_l S zk jb jx level.2
  have unique := gh_rank_table_single Z real idx ez zw
    ⟨S,Relative.ja_mem_l S zk zb zero.2 level.2⟩ sub (gh_rank_label_single Z real idx fn single labels) table
  have onto := gh_rank_genuine_range Z real idx level ⟨z,zb⟩ wc.onto names labels table
  obtain ⟨valid,edge⟩ := gh_flat_separate_comparison Z real ad dc th table unique @pc
  have bound p x (px : Rd_entry_d p x D) : M.mem p R ∧ M.mem x C :=
    ⟨((table _ _).mp px).1,((table _ _).mp px).2.1⟩
  have up a p q (ar : M.mem a R) (pr : M.mem p R) (qr : M.mem q R)
      (pa : GhOmegaRoute (M:=M) w R f g z z p a) (qp : GhOmegaRoute (M:=M) w R f g z z q p)
      x (ax : Rd_entry_d a x F) : Rd_entry_d q x D := by
    have px := (labels p x).mpr ⟨pr,z,zw,a,ar,pa,.inl ⟨ez,ax⟩⟩
    exact gh_flat_table_closed table q qr x (sub _ _ px) ⟨z,zw,p,pr,qp,.inl ⟨ez,px⟩⟩
  have mark x a (xr : M.mem x R) (xa : GhCodePair w f g x f a) : Rd_entry_d a x D := by
    have ar := (real.2 _).mpr (fn0_function_l K xa.1)
    have rt := gh_omega_route_literal (e:=z) Z real idx xr xa
    exact up a a a ar ar ar rt rt x (lit x a xr xa)
  obtain ⟨H,chart,keep⟩ := gh_flat_total_carrier_keep Z real ad dc th idx tr bound unique onto mark valid @edge
  exact ⟨H,⟨C,level.2,chart⟩,gh_rank_double_zero_lift Z real ad dc th idx zw fn chart
    (fun a p q ar pr qr pa qp x ax => keep q x (up a p q ar pr qr pa qp x ax))⟩

#print axioms gh_rank_double_zero_lift
#print axioms gh_rank_reassemble
end UltimateL.Intro.RankMarker
