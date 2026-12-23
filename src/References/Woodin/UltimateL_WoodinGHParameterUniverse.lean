import UltimateL_WoodinGHParameterQuotient

/-! Collect all Steel–Trang carriers into a set, using uniqueness of the collapse on real relations. No choice of representatives or common rank bound is required. -/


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

include Z in
theorem gh_parameter_restrict (prod : M.IsCartesianProduct J W R R) (wc : Wc_map_d R P T F) :
    ∃ L, M.MemberSubset L W ∧ Wc_map_d R L T F := by
  obtainₛ L,read := ⟪p ∈ W | p ∈ P⟫
  refine ⟨L,fun p pl => ((read p).mp pl).1,wc.transitive,wc.function,wc.onto,?_⟩
  intro a ar u ut au v vt
  refine (wc.equation a ar u ut au v vt).trans ?_
  constructor
  · rintro ⟨b,br,⟨p,ba,pp⟩,bv⟩
    exact ⟨b,br,⟨p,ba,(read p).mpr ⟨(prod p).mpr ⟨b,br,a,ar,ba⟩,pp⟩⟩,bv⟩
  rintro ⟨b,br,⟨p,ba,pl⟩,bv⟩
  exact ⟨b,br,⟨p,ba,((read p).mp pl).2⟩,bv⟩

set_predicate GhSCSUniverse / ghSCSUniverse_m (w R f g U) in M using Z, Z.1, K, J :=
  ⟪∀ x, x ∈ U ↔ ∃ T, x ∈ T ∧ GhSCSQuotient(w,R,f,g,T)⟫

include real idx in
set_option maxHeartbeats 3800000 in
theorem gh_parameter_universe : ∃ U, GhSCSUniverse Z w R f g U := by
  obtainₛ W,prod := ⟪R × R⟫ using J
  obtainₛ D,sel := ⟪P ∈ 𝒫(W) | ∃ T F, wc_map_sat_l(R,P,T,F) ∧ GhSCSQuotient(w,R,f,g,T)⟫ using J
  obtainₛ A,ran,_G,_gf,_edge := ⟪P ∈ D ↦ T | ∃ F, wc_map_sat_l(R,P,T,F) ∧
    GhSCSQuotient(w,R,f,g,T)⟫ using J
  case unique =>
    rintro P _ T S ⟨F,h,_⟩ ⟨G,k,_⟩
    exact h.unique_l Z k
  obtainₛ U,un := ⟪⋃A⟫ using J
  refine ⟨U,?_⟩
  intro x
  constructor
  · intro xu
    obtain ⟨T,ta,xt⟩ := (un x).mp xu
    obtain ⟨_,_,_,_,q⟩ := (ran T).mp ta
    exact ⟨T,xt,q⟩
  rintro ⟨T,xt,q⟩
  obtain ⟨P,F,_,wc,_⟩ := gh_parameter_unquotient Z real idx q
  obtain ⟨L,lw,h⟩ := gh_parameter_restrict Z prod wc
  have ld := (sel L).mpr ⟨lw,T,F,h,q⟩
  exact (un x).mpr ⟨T,(ran T).mpr ⟨L,ld,F,h,q⟩,xt⟩

theorem gh_parameter_transitive (un : GhSCSUniverse Z w R f g U) : M.TransitiveSet U := by
  intro a au b ba
  obtain ⟨T,at',q⟩ := (un a).mp au
  have tr : M.TransitiveSet T := by
    obtain ⟨_,_,_,_,_,tr,_⟩ := q
    exact tr
  exact (un b).mpr ⟨T,tr a at' b ba,q⟩

include real idx in
theorem gh_parameter_members (un : GhSCSUniverse Z w R f g U) (xr : M.mem x R) :
    M.mem R U ∧ M.mem x U ∧ M.mem f U ∧ M.mem g U := by
  obtain ⟨T,rt,xt,ft,gt,s⟩ := gh_parameter_quotient Z real idx xr
  exact ⟨(un R).mpr ⟨T,rt,s⟩,(un x).mpr ⟨T,xt,s⟩,(un f).mpr ⟨T,ft,s⟩,(un g).mpr ⟨T,gt,s⟩⟩

#print axioms gh_parameter_restrict
#print axioms gh_parameter_universe
#print axioms gh_parameter_transitive
#print axioms gh_parameter_members
end UltimateL.Intro.RankMarker
