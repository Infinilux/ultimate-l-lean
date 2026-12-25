import UltimateL_WoodinSTTraceUniform
import UltimateL_WoodinGHTreeUniform

/-! A genuinely short tree is contained in a single hereditary
carrier of the union, including the tree itself (not merely all
of its nodes), every real, and every ordinal branch. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ f g U ζ H η p Q V T : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (un : GhSCSUniverse Z w R f g U)
    (height : GhUnionHeight (M:=M) U ζ) (card : M.IsCardinal J ζ)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q V)

include real idx ad dc th un height card pair space in
set_option maxHeartbeats 1300000 in
theorem gh_st_short_tree (pz : M.mem p ζ) (sub : M.MemberSubset T V) :
    ∃ η H, M.mem η ζ ∧ M.IsCardinal J η ∧ M.mem w η ∧ M.mem p η ∧
      H_d J η H ∧ M.mem H U ∧ M.mem w H ∧ M.mem p H ∧ M.mem Q H ∧ M.mem T H ∧
      M.MemberSubset R H ∧ ∀ y, Fn0_d w p y → M.mem y H := by
  have wz := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  obtain ⟨κ,kz,inf,le,lw⟩ := ZF.common_cardinal_l J Z card.1 wz pz wz
  obtain ⟨η,hart⟩ := ZF.exists_hartogsNumber Z J κ
  have ku := ((height _).mp kz).1
  have ez := (height _).mpr ⟨gh_union_hartogs Z real idx ad dc th un inf ku hart,hart.1⟩
  have ce := hart.isCardinal Z J
  obtain ⟨H,hh⟩ := ZF.h_exists_l J Z ce
  have hu := gh_union_hereditary Z real idx ad dc th un inf ku hart hh
  have we := (hart.2 _ (real.1.isOrdinal K)).mpr lw
  have pe := (hart.2 _ (card.1.mem pz)).mpr le
  have ke := (hart.2 _ inf.1.1).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))
  have lim := gh_st_hereditary_limit Z real.1 ce we
  have wh := ZF.h_ordinal_l J Z lim hh we
  have ph := ZF.h_ordinal_l J Z lim hh pe
  have qh := ZF.h_product_limit_l Z real.1 lim we hh wh ph pair
  obtain ⟨A,prod⟩ := ZF.exists_cartesianProduct Z J w Q
  have ah := ZF.h_product_limit_l Z real.1 lim we hh wh qh prod
  have size := ZF.fseq_bound_l J Z real.1 inf (ZF.infinite_product_l J Z real.1 inf lw le pair) space
  have vh : M.mem V H := by
    apply ZF.h_subsets_family_limit_l Z real.1 lim we hh ah ke size
    intro r rv t tr
    obtain ⟨n,nw,fn⟩ := (space r).mp rv
    obtain ⟨i,d,code⟩ := fn.1.1 t tr
    have hit : Rd_entry_d i d r := ⟨t,code,tr⟩
    obtain ⟨ni,dq⟩ := (fn0_of_function_l K fn).bound_l hit
    exact (prod t).mpr ⟨i,(real.1.isOrdinal K).transitive _ nw _ ni,d,dq,code⟩
  exact ⟨η,H,ez,ce,we,pe,hh,hu,wh,ph,qh,ZF.h_subsets_l J Z lim hh vh _ sub,
    gh_st_real_hereditary Z real ce we hh,
    fun _ fn => gh_st_hereditary_graph Z real.1 ce we hh we pe (fn0_function_l K fn)⟩

#print axioms gh_st_short_tree
end UltimateL.Intro.RankMarker
