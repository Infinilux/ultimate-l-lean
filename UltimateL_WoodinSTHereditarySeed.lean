import UltimateL_WoodinSTSmallWitness

/-! The same cardinal can be used to bound the relative witness
on the inside and the outside. We need the bound only for the seed
and for graphs between smaller ordinals, not an identification of
the two models' hereditary structures. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w η H A B F S ξ x T Y : M.Domain}
   (hw : M.IsOmega w) (card : M.IsCardinal J η) (we : M.mem w η)
   (hh : H_d J η H)

include hw card we in
theorem gh_st_hereditary_limit : M.IsLimitOrdinal η :=
  ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw)
    ⟨card,ZF.exists_inclusionInjection Z J (card.1.transitive.memberSubset we)⟩

include hw card we hh in
theorem gh_st_hereditary_graph (ae : M.mem A η) (be : M.mem B η)
    (fn : M.IsSetFunctionFromTo J F A B) : M.mem F H := by
  have lim := gh_st_hereditary_limit Z hw card we
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z J A B
  have ph := ZF.h_product_limit_l Z hw lim we hh
    (ZF.h_ordinal_l J Z lim hh ae) (ZF.h_ordinal_l J Z lim hh be) prod
  apply ZF.h_subsets_l J Z lim hh ph
  intro t tf
  obtain ⟨a,b,tag⟩ := fn.1.1 t tf
  obtain ⟨aa,bb⟩ := (fn0_of_function_l K fn).bound_l (show Rd_entry_d a b F from ⟨t,tag,tf⟩)
  exact (prod t).mpr ⟨a,aa,b,bb,tag⟩

include hw card we hh in
theorem gh_st_hereditary_seed (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)
    (fx : M.IsSetFunctionFromTo J x w w) (seed : Seed (M:=M) S x T) : M.mem T H := by
  have lim := gh_st_hereditary_limit Z hw card we
  have sh := ZF.h_subsets_l J Z lim hh (ZF.h_ordinal_l J Z lim hh xe) _ sub
  have xh := gh_st_hereditary_graph Z hw card we hh we we fx
  obtain ⟨p,pair,tc⟩ := seed
  have ph := ZF.h_pair_limit_l Z hw lim we hh sh xh pair
  obtain ⟨Q,a,tq,ae,sm⟩ := (hh p).mp ph
  have eq := tc_unique_l Z.1 tq tc
  exact eq ▸ (hh Q).mpr (ZF.hmem_of_subset_l J Z lim tq.1 (fun _ => id) ae sm)

include hw card we hh in
theorem gh_st_hereditary_cover (C : M.Models ZFC)
    (ah : M.mem A H) (yh : M.mem Y H) (hit : La_d A Y) :
    ∃ t, M.mem t H ∧ La0_d A t Y := by
  have lim := gh_st_hereditary_limit Z hw card we
  obtain ⟨p,pair⟩ := KP.exists_pair K A Y
  have ph := ZF.h_pair_limit_l Z hw lim we hh ah yh pair
  obtain ⟨Q,a,tq,ae,sm⟩ := (hh p).mp ph
  obtain ⟨κ,ke,inf,ak,_⟩ := ZF.common_cardinal_l J Z card.1 we ae we
  obtain ⟨D,t,tr,td,bd,read⟩ := gh_st_small_relative Z C hw inf tq.1
    (tq.1 _ tq.2.1 _ ((pair A).mpr (.inl rfl))) (tq.1 _ tq.2.1 _ ((pair Y).mpr (.inr rfl)))
    (ZF.exists_compositionInjection Z J sm.choose_spec ak.choose_spec) hit
  exact ⟨t,(hh t).mpr (ZF.hmem_of_transitive_l J Z tr td ke bd),read⟩

variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    {b L : N.Domain}

theorem gh_st_cardinal_back (c : M.IsCardinal J (e.map b)) :
    N.IsCardinal (kp_pair_l (ZF.modelsKP W)) b := by
  refine ⟨(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr c.1,?_⟩
  intro a ab eq
  have low := e.mem.mpr ab
  obtain ⟨u,inj,_⟩ := eq.symm W (kp_pair_l (ZF.modelsKP W))
  exact c.2 _ low (ZF.equinumerous_of_cardinalLessOrEqual Z J
    (ZF.exists_inclusionInjection Z J (c.1.transitive.memberSubset low))
    ⟨e.map u,image_injection_l e.map e.inj e.full inj⟩)

theorem gh_st_hereditary_up (inside : H_d (kp_pair_l (ZF.modelsKP W)) b L)
    (outside : H_d J (e.map b) H) : M.MemberSubset (e.map L) H := by
  intro y yl
  obtain ⟨x,xl,rfl⟩ := (e.full _ _).mp yl
  obtain ⟨U,a,tc,ab,u,inj⟩ := (inside x).mp xl
  exact (outside _).mpr (ZF.hmem_of_transitive_l J Z
    (image_transitive_l e.map e.full tc.1) (e.mem.mpr tc.2.1) (e.mem.mpr ab)
    ⟨e.map u,image_injection_l e.map e.inj e.full inj⟩)

#print axioms gh_st_hereditary_limit
#print axioms gh_st_hereditary_graph
#print axioms gh_st_hereditary_seed
#print axioms gh_st_hereditary_cover
#print axioms gh_st_cardinal_back
#print axioms gh_st_hereditary_up
end UltimateL.Intro.RankMarker
