import UltimateL_WoodinSTSelectedTest
import UltimateL_WoodinGHUnionHartogs
import UltimateL_WoodinGHParameterUniverse

/-! A wide product at the *union height* gives a specific total
relation with no presented uniformizer.  The ordinal η is obtained
by taking Hartogs of an infinite cardinal below the height. No
assumption is made that this height equals the supremum of widths. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ H S F f g U ζ ξ η : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (un : GhSCSUniverse Z w R f g U)
    (height : GhUnionHeight (M:=M) U ζ) (card : M.IsCardinal J ζ)

include real idx ad dc th un height card in
theorem gh_st_native_hereditary (xz : M.mem ξ ζ) :
    ∃ η H, M.mem η ζ ∧ M.IsCardinal J η ∧ M.mem w η ∧
      M.mem ξ η ∧ H_d J η H ∧ M.mem H U := by
  have wz := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  obtain ⟨κ,kz,inf,le,lw⟩ := ZF.common_cardinal_l J Z card.1 wz xz wz
  obtain ⟨η,hart⟩ := ZF.exists_hartogsNumber Z J κ
  have ku := ((height _).mp kz).1
  have hu := gh_union_hartogs Z real idx ad dc th un inf ku hart
  obtain ⟨H,hh⟩ := ZF.h_exists_l J Z (hart.isCardinal Z J)
  exact ⟨η,H,(height _).mpr ⟨hu,hart.1⟩,hart.isCardinal Z J,
    (hart.2 _ (real.1.isOrdinal K)).mpr lw,(hart.2 _ (card.1.mem xz)).mpr le,hh,
    gh_union_hereditary Z real idx ad dc th un inf ku hart hh⟩

def GhSTNamedFailure (w R θ H S F : M.Domain) : Prop :=
  GhBinaryTest Z w R θ (GhSTEnumRow (M:=M) H S w F) ∧
  (∀ x, M.mem x R → ∃ b, M.mem b R ∧ GhSTEnumRow (M:=M) H S w F x b) ∧
  ¬ ∃ G, GhSTChoice Z w R θ H S F G

include real idx ad dc th un height card in
set_option maxHeartbeats 2200000 in
theorem gh_st_uniform_obstruction (wide : GhSTUnionProduct Z w R U ζ) :
    ∃ ξ S η H Y P F π, M.mem ξ η ∧ M.MemberSubset S ξ ∧ M.mem S U ∧ M.mem η ζ ∧
      M.IsCardinal J η ∧ M.mem w η ∧ H_d J η H ∧ M.mem H U ∧ GhSTAtlas Z w R θ H Y P F π ∧
      GhSTNamedFailure Z w R θ H S F := by
  obtain ⟨S,ξ,D,μ,κ,z,W,V,Q,γ,q,xz,sub,_,su,degrees,mu,ultra,cc,prod,zg⟩ := wide
  obtain ⟨η,H,ez,card',we,xe,hh,hu⟩ := gh_st_native_hereditary Z real idx ad dc th un height card xz
  obtain ⟨Y,P,F,π,atls⟩ := gh_st_atlas Z real idx ad dc th un hu
  refine ⟨ξ,S,η,H,Y,P,F,π,xe,sub,su,ez,card',we,hh,hu,atls,
    gh_st_named_test Z real ad dc th card' we hh xe sub atls,
    fun _ xr => gh_st_named_total Z real ad dc card' we hh xe sub atls xr,?_⟩
  rintro ⟨G,choice⟩
  obtain ⟨L,table⟩ := gh_st_selected_table Z choice atls.map.function hh
  have rows := gh_st_selected_rows Z real ad dc card' we hh xe sub atls choice table
    (V:=V) (fun d a v => ((prod.values d a).mp v).2)
  have gz := gh_st_local_product_bound Z real ad dc th idx un height degrees mu ultra cc prod
    (gh_st_atlas_inner Z real ad dc th card' we hh xe sub atls) rows
    (gh_st_selected_test Z real ad dc th card' we hh atls choice table)
  exact KP.mem_irrefl_d K γ (prod.ordinal.ordinal.transitive ζ zg γ gz)

#print axioms gh_st_native_hereditary
#print axioms gh_st_uniform_obstruction
end UltimateL.Intro.RankMarker
