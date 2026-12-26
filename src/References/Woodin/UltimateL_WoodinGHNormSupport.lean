import UltimateL_WoodinGHRootEdgesOnly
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

/- For the canonical flat names, the incoming edges of the root
code the *whole* domain of the rank names below κ. Bounded fibres
alone cannot guarantee that this domain belongs to the pointclass. -/

include real ad dc th idx in
theorem gh_pc_omega_tag_image {i : M.Domain} (z : M.Domain) (iw : M.mem i w)
    {h : M.Domain → Prop} (hp : GhPointclass Z w R θ h) :
    GhPointclass Z w R θ (fun t => ∃ p, M.mem p R ∧ GhOmegaRoute (M:=M) w R f g z i p t ∧ h p) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have pc : GhBinaryTest Z w R θ (GhOmegaRoute (M:=M) w R f g z i) :=
    @gh_omega_route_pointclass _ Z w R θ f g z real ad dc th idx i iw
  exact gh_pc_ex Z real ad dc th co (body:=fun t p => GhOmegaRoute (M:=M) w R f g z i p t ∧ h p)
    (gh_pc_and Z real ad dc th (pc co.2.1 co.1) (gh_pc_subst Z real ad dc th co.2.1 hp))

include real ad dc th idx in
set_option maxHeartbeats 2000000 in
theorem gh_pc_norm_support_from_edges (ez : ∀ t, ¬ M.mem t z)
    (level : Ja_d (M:=M) S κ C) (lim : M.IsLimitOrdinal κ) (tr : M.TransitiveSet C)
    (labels : GhRankLabels (M:=M) w R z f g S F N κ L)
    (table : GhFlatTable (M:=M) w R z f g C L z C D)
    (onto : M.IsSetSurjectiveOnto J D R C)
    (edge : GhBinaryTest Z w R θ (GhEdgesInto (M:=M) D C)) :
    GhPointclass Z w R θ (fun t => ∃ i, M.mem i κ ∧ Rd_entry_d t i N) := by
  have nz : Num_d 0 z := ez
  have zw := num_mem_l Z.1 real.1 nz
  obtain ⟨j,nj⟩ := num_exists_l K 1
  have jw := num_mem_l Z.1 real.1 nj
  have dom := gh_pc_domain_from_root_edges Z real ad dc th tr
    (gh_limit_upper_neighbors Z level lim) onto @edge
  have pc := gh_pc_omega_tag_image Z real ad dc th idx z jw
    (gh_pc_omega_tag_image Z real ad dc th idx z zw dom)
  apply gh_pc_congr Z pc
  intro t tf
  have tr' := (real.2 t).mpr (fn0_function_l K tf)
  constructor
  · rintro ⟨p,pr,pt,q,_,qp,x,qx,_⟩
    obtain ⟨_,_,i,_,u,ur,r,body⟩ := (gh_flat_table_unfold Z table _ _).mp qx
    obtain ⟨e,e'⟩ := gh_omega_route_unique Z real idx ur pr r qp
    subst i
    subst u
    rcases body with ⟨_,px⟩|⟨n1,_⟩|⟨k,_,kn,_⟩
    · obtain ⟨_,i,_,u,ur,r,v⟩ := (labels p x).mp px
      obtain ⟨e,e'⟩ := gh_omega_route_unique Z real idx ur tr' r pt
      subst i
      subst u
      rcases v with ⟨n0,_⟩|⟨_,a,ak,ta,_⟩
      · have bad := num_injective_l K nj n0; omega
      · exact ⟨a,ak,ta⟩
    · have bad := num_injective_l K nz n1; omega
    · have bad := num_injective_l K nz kn; omega
  · rintro ⟨i,ik,ti⟩
    obtain ⟨X,ix⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l Z) i
    have xc := Relative.ja_mem_l S (ZF.models_kpi_l Z) ik ix level.2
    obtain ⟨p,pr,pt⟩ := gh_omega_route_onto (e:=z) Z real idx jw tr'
    obtain ⟨q,qr,qp⟩ := gh_omega_route_onto (e:=z) Z real idx zw pr
    have px := (labels p X).mpr ⟨pr,j,jw,t,tr',pt,.inr ⟨nj,i,ik,ti,ix⟩⟩
    exact ⟨p,pr,pt,q,qr,qp,X,gh_flat_table_closed table q qr X xc
      ⟨z,zw,p,pr,qp,.inl ⟨nz,px⟩⟩,xc⟩

#print axioms gh_pc_norm_support_from_edges

end UltimateL.Intro.RankMarker
