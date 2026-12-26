import ColumnZhuSmallCodeCutoff
import ColumnPrunedThetaLocalInfinity
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.RouteUniform UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteOrdGame UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "J" => kp_pair_l k
set_option maxHeartbeats 2800000

include Z W in
theorem vp_non_scs_outer_tree_cutoff (e:FullMap N M) (inner:Im_d e.map)
    {w R θ z f g B:N.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (card:N.IsCardinal J θ) (wθ:N.mem w θ)
    (det:∀η,N.mem η θ→OrdinalPullbackDetAt W w η R)
    (ze:∀u,¬N.mem u z) (zw:N.mem z w) (idx:Kc_index_d J w f g)
    (upper:Baire_d I (e.map w) (e.map R)) (adM:AD_d I)
    (br:N.MemberSubset B R) (bad:¬GhTwoSuslin W w R B)
    {Λ Y F T:M.Domain} (oΛ:M.IsOrdinal Λ) (pair:M.IsCartesianProduct I Y (e.map w) Λ)
    (fs:Fseq_space_d I (e.map w) Y F) (tree:Tree_d F T)
    (read:∀x,M.mem x (e.map R)→(Tp_projection_d I (e.map w) (e.map w) Y F T x↔M.mem x (e.map B))):
    ∃ δ,N.mem δ θ∧N.IsLimitCardinal J δ∧N.mem w δ∧
      (∀η,N.IsOrdinal η→(∃u,N.mem u η)→(GhPresentedNorm W w R θ η↔N.mem η δ))∧
      (¬∃F,N.IsSetFunctionFromTo J F w δ∧∀a,N.mem a δ→∃i η,N.mem i w∧Rd_entry_d i η F∧N.mem a η)∧
      ∀η Q,N.mem η δ→N.MemberSubset Q η→∃P,(∀a,N.mem a P→N.IsOrdinal a)∧
        ∀x,N.mem x R→¬RelativeIncl (M:=N) R P Q x := by
  obtain ⟨μ,S,mθ,ss,readS⟩:=pruned_local_infinity_borel_bounded_of_ordinal_suslin Z W e inner real th card wθ upper adM br oΛ pair fs tree read
  have native:∃φ:Formula 1 2,φ.FreeClosed∧∀y,N.mem y R→(N.mem y B↔Formula.satisfies
      (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env N 2) (vpPay_m φ)) := by
    rcases readS with root|rank
    · let φ:=packedRootRead_m (.bound 0 : Term 2) (.bound 1)
      have closed:φ.FreeClosed:=packedRootRead_m_freeClosed _ _ rfl rfl
      refine ⟨φ,closed,fun y yr=>?_⟩
      obtain ⟨U,seed⟩:=seed_exists W S y
      let ρ : Env N 2:=⟨fun i=>[S,y].get i,fun _=>S⟩
      let V:=la_model_zf_l U W seed.transitive
      let η:Env (relativeModel W U) 2:=⟨fun i=>Fin.cases ⟨S,seed.contains_left W⟩
        (fun _=>⟨y,seed.contains_right W⟩) i,fun _=>⟨S,seed.contains_left W⟩⟩
      have h:Formula.satisfies η φ↔LocalRootRead W seed:=packedRootRead_sat_l V η (.bound 0) (.bound 1)
      exact (root y yr U seed).trans (h.symm.trans (vpPay_read W φ closed ρ seed).symm)
    · let φ:=packedRankRead_m (.bound 0 : Term 2) (.bound 1)
      have closed:φ.FreeClosed:=packedRankRead_m_freeClosed _ _ rfl rfl
      refine ⟨φ,closed,fun y yr=>?_⟩
      obtain ⟨U,seed⟩:=seed_exists W S y
      let ρ:Env N 2:=⟨fun i=>[S,y].get i,fun _=>S⟩
      let V:=la_model_zf_l U W seed.transitive
      let η:Env (relativeModel W U) 2:=⟨fun i=>Fin.cases ⟨S,seed.contains_left W⟩
        (fun _=>⟨y,seed.contains_right W⟩) i,fun _=>⟨S,seed.contains_left W⟩⟩
      have h:Formula.satisfies η φ↔LocalRankRead W seed:=packedRankRead_sat_l V η (.bound 0) (.bound 1)
      exact (rank y yr U seed).trans (h.symm.trans (vpPay_read W φ closed ρ seed).symm)
  obtain ⟨φ,cl,pay⟩:=native
  obtain ⟨δ,dt,lim,_,wd,sp,no,nonmax⟩:=vp_non_scs_code_cutoff W real ad dc th det ze zw idx mθ ss br bad φ cl pay
  exact ⟨δ,dt,lim,wd,sp,no,nonmax⟩
#print axioms vp_non_scs_outer_tree_cutoff
end UltimateL.RouteCol
