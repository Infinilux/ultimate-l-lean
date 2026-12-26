import UBMaximalAllTrace
import ColumnFixedCodeDegreeEquivalence
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- Actual 9.6.6, with the fixed ground ordinal code and its own
native invariant-cone rank. No degree-comparison hypothesis remains:
9.6.5 was proved by the bounded actual degree collapse. -/
theorem vp_fixed_code_all_real_sets
    {w R S U o γ Y I δ k T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ordS : ∀ a,M.mem a S→M.IsOrdinal a)
    (oγ : M.IsOrdinal γ) (wg : M.MemberSubset w γ) (sg : M.MemberSubset S γ)
    (rank : VpRankTable Z R S γ Y I δ k)
    (code : VpCodeImage (M:=M) R S I δ k U)
    (inf : LocalInfinityClause Z R)
    (max : ∀ P,(∀ q,M.mem q P → M.IsOrdinal q) →
      ∃ c,M.mem c R ∧ ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R P S y)
    (seed : Seed (M:=M) U R T) :
    ∀ A,M.MemberSubset A R → La_d T A :=
  vp_maximal_all_trace_representation Z real ad dc ordS oγ wg sg rank code inf max
    (fun x y xr yr=>fixed_code_degree_equivalence Z real ad dc ordS oγ wg sg rank code y x yr xr) seed

/-- The actual ordinal code S_infinity and its complete real-set
representation are proved to exist, without a supplied choice
of rank table, ordinal bound, or carrier. -/
theorem vp_actual_maximal_code_representation
    {w R S o : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ordS : ∀ a,M.mem a S→M.IsOrdinal a)
    (inf : LocalInfinityClause Z R)
    (max : ∀ P,(∀ q,M.mem q P → M.IsOrdinal q) →
      ∃ c,M.mem c R ∧ ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R P S y) :
    ∃ γ Y I δ k U T,M.IsOrdinal γ ∧ M.MemberSubset w γ ∧ M.MemberSubset S γ ∧
      VpRankTable Z R S γ Y I δ k ∧ VpCodeImage (M:=M) R S I δ k U ∧
      Seed (M:=M) U R T ∧ (∀ a,M.mem a U→M.IsOrdinal a) ∧
      (∀ A,M.MemberSubset A R→La_d T A) := by
  obtain ⟨P,pair⟩ := KP.exists_pair K w S
  obtain ⟨γ,oγ,bd⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) P
  have wg : M.MemberSubset w γ := fun a ha=>bd w ((pair w).mpr (.inl rfl)) a ha ((real.1.isOrdinal K).mem ha)
  have sg : M.MemberSubset S γ := fun a ha=>bd S ((pair S).mpr (.inr rfl)) a ha (ordS a ha)
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z J R γ
  obtain ⟨I,δ,k,rank⟩ := vp_rank_table_exists Z real ad dc space oγ ⟨z,wg z zw⟩
  obtain ⟨U,code⟩ := vp_code_image_exists Z R S I δ k
  obtain ⟨T,seed⟩ := seed_exists Z U R
  exact ⟨γ,Y,I,δ,k,U,T,oγ,wg,sg,rank,code,seed,fun a au=>rank.ordinal.mem ((code a).mp au).1,
    vp_fixed_code_all_real_sets Z real ad dc ordS oγ wg sg rank code inf max seed⟩

/-- Actual principal model representation following from the same
fixed maximal code; every object is in L(S_infinity,R), not just
its real subsets. -/
theorem vp_actual_maximal_principal
    {w R S o A T₀ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ordS : ∀ a,M.mem a S→M.IsOrdinal a)
    (inf : LocalInfinityClause Z R)
    (max : ∀ P,(∀ q,M.mem q P → M.IsOrdinal q) →
      ∃ c,M.mem c R ∧ ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R P S y)
    (seed : Seed (M:=M) A R T₀) (asub : M.MemberSubset A R) (principal : ∀ a,La_d T₀ a) :
    ∃ γ Y I δ k U T,M.IsOrdinal γ ∧ M.MemberSubset w γ ∧ M.MemberSubset S γ ∧
      VpRankTable Z R S γ Y I δ k ∧ VpCodeImage (M:=M) R S I δ k U ∧
      Seed (M:=M) U R T ∧ (∀ a,M.mem a U→M.IsOrdinal a) ∧ (∀ a,La_d T a) := by
  obtain ⟨γ,Y,I,δ,k,U,T,oγ,wg,sg,rank,code,useed,ou,all⟩ :=
    vp_actual_maximal_code_representation Z real ad dc ordS inf max
  exact ⟨γ,Y,I,δ,k,U,T,oγ,wg,sg,rank,code,useed,ou,
    vp_principal_from_all_real_sets Z useed seed asub all principal⟩

#print axioms vp_fixed_code_all_real_sets
#print axioms vp_actual_maximal_code_representation
#print axioms vp_actual_maximal_principal
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
