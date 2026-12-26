import ColumnZhuFixedOuterPreparation
import ColumnZhuFixedAlreadySCS
import ColumnZhuPreparedOuterForward
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 15000000
set_option maxRecDepth 8000

variable {Douter Vext:Structure.{0}}(ZD:Douter.Models ZF)(e:FullMap M Douter)(CVext:Vext.Models ZFC)(outer:FullMap M Vext)
local_alias "JD" => kp_pair_l (ZF.modelsKP ZD)
local_alias "JV" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CVext))

/-- Fixed original Σ²₁ decoder witness, with both genuine ordinary
Suslin alphabets below the original Θ, not that of the outer trace.
Only the witness E may change.  No derived-model reflection theorem
or callback occurs in the statement. -/
theorem zhu_actual_fixed_scs_reflection (inner:Im_d e.map)
    (count:∃l:Nat→M.Domain,Function.Surjective l)
    (outerOrd:∀a,Vext.IsOrdinal a→∃b,outer.map b=a)
    (outerCount:∃l:Nat→Vext.Domain,Function.Surjective l)
    (outerLarge:∀a,Vext.IsOrdinal a→∃m,Vext.mem a m∧Vext.IsRegularCardinal JV m∧Vext.IsStrongLimitCardinal JV m)
    {w R θ x f g E₀ A S:M.Domain}
    (real:Baire_d J w R)(adplus:PrincipalADPlus Z R)(th:Theta J R θ)
    (aSub:M.MemberSubset A R)(seed:Seed (M:=M) A R S)(all:∀a,La_d S a)
    (xr:M.mem x R)(idx:Kc_index_d J w f g)
    (es:M.MemberSubset E₀ R)(goal:GhFixedGoal (M:=M) x f g E₀ R)
    (upper:Baire_d JD (e.map w) (e.map R))(ad':AD_d JD)
    {Λ Y F T:Douter.Domain}(oΛ:Douter.IsOrdinal Λ)(pair:Douter.IsCartesianProduct JD Y (e.map w) Λ)
    (fs:Fseq_space_d JD (e.map w) Y F)(tree:Tree_d F T)
    (read:∀u,Douter.mem u (e.map R)→(Tp_projection_d JD (e.map w) (e.map w) Y F T u↔Douter.mem u (e.map E₀))):
    ∃B C α β,GhFixedGoal (M:=M) x f g B R∧M.MemberSubset B R∧GhTwoSuslin Z w R B∧Cm_d R B C∧
      M.mem α θ∧M.mem β θ∧GhOrdinaryProjection Z w α B∧GhOrdinaryProjection Z w β C:=by
  classical
  have adp:=adplus
  obtain ⟨w',θ',real',th',ad,dc',inf,det'⟩:=adp
  have we:w'=w:=real'.1.eq_l Z.1 real.1
  have dc:Dc_d J w:=we ▸ dc'
  by_cases scs:GhTwoSuslin Z w R E₀
  · exact zhu_fixed_already_scs Z real ad dc th goal scs
  obtain ⟨z,ze,zw⟩:=real.1.1.1
  obtain ⟨prep⟩:=zhu_fixed_outer_preparation Z ZD e inner real adplus th aSub seed all ze zw idx upper ad' es scs oΛ pair fs tree read
  have uo:∀u,M.mem u prep.code.U→M.IsOrdinal u:=fun u hu=>prep.code.ordδ.mem ((prep.code.code u).mp hu).1
  have fr:M.mem f R:=(real.2 f).mpr (fn0_function_l K idx.fst)
  have gr:M.mem g R:=(real.2 g).mpr (fn0_function_l K idx.snd)
  refine vp_fixed_goal_of_augmented_outer_zhu Z count CVext outer outerOrd outerCount outerLarge
    real th adplus prep.data.base.ordS' ze prep.data.base.maxS' uo seed aSub all xr fr gr es goal ?_
  exact zhu_prepared_outer_forward Z prep adplus es

#print axioms zhu_actual_fixed_scs_reflection
end UltimateL.RouteCol

