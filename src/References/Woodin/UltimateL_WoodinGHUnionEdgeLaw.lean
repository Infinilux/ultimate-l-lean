import UltimateL_WoodinGHUnionEdge

/-! Comparison of real tests with the actual collapse maps, including non-injective enumerations. -/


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


set_option maxHeartbeats 3300000 in
theorem gh_union_sim_iff (gf : M.IsSetFunctionFromTo J G R κ)
    (go : M.IsSetSurjectiveOnto J G R κ) (hf : M.IsSetFunctionFromTo J H R Y)
    (cf : M.IsSetFunctionFromTo J C R Y) (pp : Rd_entry_d p P C) (qq : Rd_entry_d q Q C)
    (dd : Rd_entry_d d D H) :
    GhUnionSim (M:=M) R G H C p q d ↔ GhUnionMatch (M:=M) κ P Q D := by
  constructor
  · intro sim i ik j jk ij
    obtain ⟨a,ar,ai⟩ := go _ ik
    obtain ⟨b,br,bj⟩ := go _ jk
    obtain ⟨forth,back⟩ := sim a ar b br ((gh_union_rel_iff Z gf hf dd ai bj).mpr ij)
    constructor
    · intro k kk ki
      obtain ⟨c,cr,ck⟩ := go _ kk
      obtain ⟨e,er,eb,ce⟩ := forth c cr ((gh_union_rel_iff Z gf cf pp ck ai).mpr ki)
      obtain ⟨l,lk,el⟩ := gf.2.2 _ er
      exact ⟨l,lk,(gh_union_rel_iff Z gf cf qq el bj).mp eb,(gh_union_rel_iff Z gf hf dd ck el).mp ce⟩
    intro l lk lj
    obtain ⟨e,er,el⟩ := go _ lk
    obtain ⟨c,cr,ca,ce⟩ := back e er ((gh_union_rel_iff Z gf cf qq el bj).mpr lj)
    obtain ⟨k,kk,ck⟩ := gf.2.2 _ cr
    exact ⟨k,kk,(gh_union_rel_iff Z gf cf pp ck ai).mp ca,(gh_union_rel_iff Z gf hf dd ck el).mp ce⟩
  intro sim a ar b br ab
  obtain ⟨i,ik,ai⟩ := gf.2.2 _ ar
  obtain ⟨j,jk,bj⟩ := gf.2.2 _ br
  obtain ⟨forth,back⟩ := sim i ik j jk ((gh_union_rel_iff Z gf hf dd ai bj).mp ab)
  constructor
  · intro c cr ca
    obtain ⟨k,kk,ck⟩ := gf.2.2 _ cr
    obtain ⟨l,lk,lj,kl⟩ := forth k kk ((gh_union_rel_iff Z gf cf pp ck ai).mp ca)
    obtain ⟨e,er,el⟩ := go _ lk
    exact ⟨e,er,(gh_union_rel_iff Z gf cf qq el bj).mpr lj,(gh_union_rel_iff Z gf hf dd ck el).mpr kl⟩
  intro e er eb
  obtain ⟨l,lk,el⟩ := gf.2.2 _ er
  obtain ⟨k,kk,ki,kl⟩ := back l lk ((gh_union_rel_iff Z gf cf qq el bj).mp eb)
  obtain ⟨c,cr,ck⟩ := go _ kk
  exact ⟨c,cr,(gh_union_rel_iff Z gf cf pp ck ai).mpr ki,(gh_union_rel_iff Z gf hf dd ck el).mpr kl⟩

set_option maxHeartbeats 2300000 in
theorem gh_union_edge_iff (pr : M.IsCartesianProduct J W κ κ) (py : M.IsPowerSetOf Y W)
    (gf : M.IsSetFunctionFromTo J G R κ) (go : M.IsSetSurjectiveOnto J G R κ)
    (hf : M.IsSetFunctionFromTo J H R Y) (ho : M.IsSetSurjectiveOnto J H R Y)
    (cf : M.IsSetFunctionFromTo J C R Y) (pp : Rd_entry_d p P C) (qq : Rd_entry_d q Q C)
    (xi : Rd_entry_d x i G) (yj : Rd_entry_d y j G)
    (wc : Wc_map_d κ P T F) (wc' : Wc_map_d κ Q V L)
    (iu : Rd_entry_d i u F) (jv : Rd_entry_d j v L) :
    GhUnionEdge (M:=M) R G H C p x q y ↔ M.mem u v := by
  rw [gh_union_member_iff Z pr wc wc' iu jv]
  constructor
  · rintro ⟨a,ar,ay,d,dr,sim,xa⟩
    obtain ⟨D,dy,dd⟩ := hf.2.2 _ dr
    obtain ⟨b,bk,ab⟩ := gf.2.2 _ ar
    exact ⟨b,bk,(gh_union_rel_iff Z gf cf qq ab yj).mp ay,D,(py _).mp dy,
      (gh_union_sim_iff Z gf go hf cf pp qq dd).mp sim,(gh_union_rel_iff Z gf hf dd xi ab).mp xa⟩
  rintro ⟨b,bk,bj,D,dw,sim,ib⟩
  obtain ⟨d,dr,dd⟩ := ho D ((py _).mpr dw)
  obtain ⟨a,ar,ab⟩ := go _ bk
  exact ⟨a,ar,(gh_union_rel_iff Z gf cf qq ab yj).mpr bj,d,dr,
    (gh_union_sim_iff Z gf go hf cf pp qq dd).mpr sim,(gh_union_rel_iff Z gf hf dd xi ab).mpr ib⟩

#print axioms gh_union_sim_iff
#print axioms gh_union_edge_iff
end UltimateL.Intro.RankMarker
