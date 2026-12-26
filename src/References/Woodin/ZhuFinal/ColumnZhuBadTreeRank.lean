import ColumnZhuClassRelativeTruth
import UltimateL_WoodinGHWellorderedTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3000000

noncomputable def zhuRankTreeFormula:Formula 1 3:=
  .existsE (.existsE (cg_rank0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest))

theorem zhuRankTreeFormula_closed:zhuRankTreeFormula.FreeClosed:=
  cg_rank0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

include Z in
theorem zhuRankTreeFormula_read (ρ:Env M 3):
    Formula.satisfies ρ zhuRankTreeFormula↔
    ∃α f,Cg_rank_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) α f:=by
  simp only [zhuRankTreeFormula,Formula.satisfies_exists_iff,cg_rank0_sat_l K]
  rfl

include Z ZE in
/-- A genuine decreasing tree rank survives a full image. This does
not require AD/DC in the larger/lower relative model. -/
theorem zhu_tree_rank_full_image (e:FullMap M E) {w Q T α f:M.Domain}
    (rank:Cg_rank_d w Q T α f):
    Cg_rank_d (e.map w) (e.map Q) (e.map T) (e.map α) (e.map f):=by
  let ρ:Env M 5:=⟨fun i=>[w,Q,T,α,f].get i,fun _=>w⟩
  have h:Formula.satisfies ρ (cg_rank0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)):=
    (cg_rank0_sat_l K ρ _ _ _ _ _).mpr rank
  exact (cg_rank0_sat_l KE (image_env_l e.map ρ) _ _ _ _ _).mp
    ((delta0_image_l e.map e.inj e.full (cg_rank0_delta_l ..) ρ).mp h)

include Z ZE in
theorem zhu_ranked_tree_branchless (e:FullMap M E)
    {w Q T α f:M.Domain}{F':E.Domain}
    (hw:M.IsOmega w)(fs':Fseq_space_d JE (e.map w) (e.map Q) F')
    (tr':Tree_d F' (e.map T))(rank:Cg_rank_d w Q T α f):
    ∀b,E.IsSetFunctionFromTo JE b (e.map w) (e.map Q)→¬Branch_d F' (e.map T) b:=by
  have hw':E.IsOmega (e.map w):=image_omega_kp_l e.map e.inj e.full Z KE hw
  exact fun b bf=>Cg_rank_d.no_branch_l ZE hw' fs' tr' (zhu_tree_rank_full_image Z ZE e rank) bf

include Z in
/-- Ordinal alphabet words admit a literal ordinal injection in ZF. -/
theorem zhu_ordinal_word_inj {w α Q F:M.Domain}(hw:M.IsOmega w)
    (oa:M.IsOrdinal α)(pair:M.IsCartesianProduct J Q w α)(fs:Fseq_space_d J w Q F):
    ∃κ h,M.IsOrdinal κ∧M.IsSetInjectionFromTo J h F κ:=by
  have ow:=hw.isOrdinal K
  obtain ⟨κ,ck,wk,ak⟩:∃κ,M.IsCardinal J κ∧M.mem w κ∧M.mem α κ:=by
    rcases KP.ordinal_trichotomy_l K ow oa with eq|wa|aw
    · obtain ⟨κ,ck,wk⟩:=ZF.exists_cardinalAbove Z J ow
      exact ⟨κ,ck,wk,eq▸wk⟩
    · obtain ⟨κ,ck,ak⟩:=ZF.exists_cardinalAbove Z J oa
      exact ⟨κ,ck,ck.1.transitive α ak w wa,ak⟩
    · obtain ⟨κ,ck,wk⟩:=ZF.exists_cardinalAbove Z J ow
      exact ⟨κ,ck,wk,ck.1.transitive w wk α aw⟩
  have inf:M.IsInfiniteCardinal J w κ:=⟨ck,ZF.exists_inclusionInjection Z J (ck.1.transitive.memberSubset wk)⟩
  obtain ⟨h,hi⟩:=ZF.fseq_bound_l J Z hw inf (ZF.infinite_product_l J Z hw inf inf.2
    (ZF.exists_inclusionInjection Z J (ck.1.transitive.memberSubset ak)) pair) fs
  exact ⟨κ,h,ck.1,hi⟩

include Z in
theorem zhu_ordinal_tree_rank {w α Q F T:M.Domain}(hw:M.IsOmega w)
    (oa:M.IsOrdinal α)(pair:M.IsCartesianProduct J Q w α)(fs:Fseq_space_d J w Q F)(tree:Tree_d F T)
    (no:∀b,M.IsSetFunctionFromTo J b w Q→¬Branch_d F T b):
    ∃δ f,Cg_rank_d w Q T δ f:=by
  obtain ⟨κ,h,ok,hi⟩:=zhu_ordinal_word_inj Z hw oa pair fs
  obtain ⟨δ,f,r,_⟩:=gh_wellordered_tree_rank Z hw ok hi fs tree no
  exact ⟨δ,f,r⟩

#print axioms zhuRankTreeFormula_read
#print axioms zhu_tree_rank_full_image
#print axioms zhu_ranked_tree_branchless
#print axioms zhu_ordinal_tree_rank
end UltimateL.RouteCol
