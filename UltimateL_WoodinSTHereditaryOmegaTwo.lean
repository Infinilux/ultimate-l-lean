import UltimateL_WoodinSTSmallHartogs

/-! The local hereditary test is bi-implicational with the actual
degree atlas's omega-two.  It does not compute the cardinals of H
or of the ambient AD model. The seed and x are unchanged. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "Kpi" => ZF.models_kpi_l Z

variable {w R η H S ξ x T d c : M.Domain}
   (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
   (card : M.IsCardinal J η) (we : M.mem w η) (hh : H_d J η H)
   (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)
   (xr : M.mem x R) (dx : GhSDegree S R x d) (seed : Seed (M:=M) S x T)

include real ad dc card we hh xe sub xr dx seed in
set_option maxHeartbeats 460000 in
theorem gh_st_hereditary_omega_two_of_degree
    (v : GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d c) :
    GhSTInnerTwo Z H T w c := by
  let W := la_model_zf_l T Z seed.transitive
  let w₀ : (relativeModel Z T).Domain := ⟨w,la_ordinal_l T Kpi seed.transitive (real.1.isOrdinal K)⟩
  have ow := (la_omega_l T Z seed.transitive real.1).isOrdinal (ZF.modelsKP W)
  have fx := (real.2 x).mp xr
  obtain ⟨oc,size,_⟩ := gh_larson_omega_two_degree_countable Z real ad dc
    (card.1.mem xe) sub xr dx seed v
  have ce := gh_st_countable_below Z card we oc size
  obtain ⟨h,b,first,second⟩ := (gh_larson_omega_two_read Z real.1 xr dx seed).mp v
  let c₀ : (relativeModel Z T).Domain := ⟨c,h⟩
  have be := card.1.transitive c ce b.val second.2.1
  have first' := gh_larson_hartogs_of_cardinal_successor W ow first
  have second' := gh_larson_hartogs_of_cardinal_successor W first.1.1 second
  have one := gh_st_inner_next_of_hartogs Z real.1 card we hh xe sub fx seed w₀ b we be first'
  have two := gh_st_inner_next_of_hartogs Z real.1 card we hh xe sub fx seed b c₀ be ce second'
  exact ⟨b.val,one.1,one,two⟩

include real ad dc card we hh xe sub xr dx seed in
theorem gh_st_hereditary_omega_two :
    GhSTInnerTwo Z H T w c ↔
    GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d c := by
  refine ⟨fun test => ?_,gh_st_hereditary_omega_two_of_degree Z real ad dc card we hh xe sub xr dx seed⟩
  let W := la_model_zf_l T Z seed.transitive
  have ow := (la_omega_l T Z seed.transitive real.1).isOrdinal (ZF.modelsKP W)
  obtain ⟨a,v,_⟩ := gh_larson_omega_two_value_exists_unique W ow
  have value := (gh_larson_omega_two_read Z real.1 (δ:=a.val) xr dx seed).mpr ⟨a.property,v⟩
  have other := gh_st_hereditary_omega_two_of_degree Z real ad dc card we hh xe sub xr dx seed value
  exact (gh_st_inner_two_unique Z other test) ▸ value

#print axioms gh_st_hereditary_omega_two_of_degree
#print axioms gh_st_hereditary_omega_two
end UltimateL.Intro.RankMarker
