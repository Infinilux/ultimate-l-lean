import UltimateL_WoodinGHPathPrefix
import UltimateL_WoodinGHSplitNames

/-! A violated rank inequality has a finite witness. In particular
checking this condition on approximating paths proves it for a limit
path without any appeal to external well-foundedness. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

set_predicate GhPathRanks / ghPathRanks_m (f g u r) in M :=
  ⟪∀ i j a c, rd_entry0_sat_l(i,a,r) → rd_entry0_sat_l(j,c,r) → Kc_edge_d(f,g,u,i,j) → a ∈ c⟫

variable (dn : GhRealName (M:=M) w d) (bf : Fn0_d w w b)

include dn bf in
theorem gh_path_bit (bit : Kc_bit_d f g (d b) i j) :
    ∃ n, M.mem n w ∧ ∀ c, Fn0_d w w c → GhNear (M:=M) n b c → Kc_bit_d f g (d c) i j := by
  obtain ⟨p,pf,t,tp,k,kt,ki,kj,q,qb,rest⟩ := bit
  obtain ⟨m,mw,same⟩ := dn.2.1 b bf q
  exact ⟨m,mw,fun c cf near =>
    ⟨p,pf,t,tp,k,kt,ki,kj,q,(same c cf near).mp qb,rest⟩⟩

include Z hw dn bf in
theorem gh_path_edge (edge : Kc_edge_d f g (d b) i j) :
    ∃ n, M.mem n w ∧ ∀ c, Fn0_d w w c → GhNear (M:=M) n b c → Kc_edge_d f g (d c) i j := by
  obtain ⟨bi,bj,ne,bij⟩ := edge
  obtain ⟨a,aw,sa⟩ := gh_path_bit dn bf bi
  obtain ⟨u,uw,su⟩ := gh_path_bit dn bf bj
  obtain ⟨v,vw,sv⟩ := gh_path_bit dn bf bij
  obtain ⟨m,mw,am,um⟩ := gh_path_bound Z hw aw uw
  obtain ⟨n,nw,mn,vn⟩ := gh_path_bound Z hw mw vw
  refine ⟨n,nw,fun c cf near => ?_⟩
  have h := gh_near_down mn near
  exact ⟨sa c cf (gh_near_down am h),su c cf (gh_near_down um h),ne,
    sv c cf (gh_near_down vn near)⟩

include Z hw dn bf in
theorem gh_path_rank_limit (rf : Fn0_d w δ r)
    (approx : ∀ n, M.mem n w → ∃ c s, Fn0_d w w c ∧ GhNear (M:=M) n b c ∧
      GhNear (M:=M) n r s ∧ GhPathRanks (M:=M) f g (d c) s) :
    GhPathRanks (M:=M) f g (d b) r := by
  intro i j a c ia jc edge
  obtain ⟨n,nw,persist⟩ := gh_path_edge Z hw dn bf edge
  obtain ⟨u,su,uw⟩ := hw.1.2 i (rf.bound_l ia).1
  obtain ⟨v,sv,vw⟩ := hw.1.2 j (rf.bound_l jc).1
  obtain ⟨m,mw,um,vm⟩ := gh_path_bound Z hw uw vw
  obtain ⟨p,pw,mp,np⟩ := gh_path_bound Z hw mw nw
  obtain ⟨e,s,ef,near,rs,ranks⟩ := approx p pw
  exact ranks i j a c ((rs i (mp _ (um _ su.predecessor_mem)) a).mp ia)
    ((rs j (mp _ (vm _ sv.predecessor_mem)) c).mp jc)
    (persist e ef (gh_near_down np near))

#print axioms gh_path_bit
#print axioms gh_path_edge
#print axioms gh_path_rank_limit
end UltimateL.Intro.RankMarker
