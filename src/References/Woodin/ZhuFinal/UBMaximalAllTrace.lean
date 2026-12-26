import UBMaximalTraceReflection
import UBMaximalTraceCone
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

/-- With the actual 9.6.5 degree equality, a maximal ordinal code
captures ALL sets of reals in the same actual L(S_infinity,R).
No countability or forcing assumptions remain. -/
theorem vp_maximal_all_trace_representation
    {w R S U o γ Y I δ k T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ordS : ∀ a,M.mem a S→M.IsOrdinal a)
    (oγ : M.IsOrdinal γ) (wg : M.MemberSubset w γ) (sg : M.MemberSubset S γ)
    (rank : VpRankTable Z R S γ Y I δ k)
    (code : VpCodeImage (M:=M) R S I δ k U)
    (inf : LocalInfinityClause Z R)
    (max : ∀ P,(∀ q,M.mem q P → M.IsOrdinal q) →
      ∃ c,M.mem c R ∧ ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R P S y)
    (same : ∀ x y,M.mem x R → M.mem y R → (RelLe S x y ↔ RelLe U x y))
    (seed : Seed (M:=M) U R T) :
    ∀ A,M.MemberSubset A R → La_d T A := by
  intro A asub
  obtain ⟨c,cr,cap⟩ := vp_maximal_computes_all_traces Z real ad dc ordS inf max A asub
  have capture x T' d a (xr : M.mem x R) (cx : RelLe S c x)
      (sx : Seed (M:=M) S x T') (deg : RelDegree R S x d)
      (ar : ∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y d) : La_d T' a := by
    obtain ⟨D,sd⟩ := seed_exists Z S d
    exact (relative_degree_factor Z real xr sx deg sd a).mpr (cap x d D a xr cx deg sd ar)
  exact vp_trace_representation Z real ad dc ordS oγ wg sg cr rank code capture asub same seed

include Z in
/-- If the source is the actual principal L(A0,R), all sets of reals
captured implies literal equality of the full constructible model,
not just equality at the real-set level. -/
theorem vp_principal_from_all_real_sets {U R T A0 T0 : M.Domain}
    (seed : Seed (M:=M) U R T) (seed0 : Seed (M:=M) A0 R T0)
    (asub : M.MemberSubset A0 R)
    (all : ∀ A,M.MemberSubset A R → La_d T A)
    (principal : ∀ x,La_d T0 x) : ∀ x,La_d T x :=
  fun x=>seed_mono_both Z seed0 (all A0 asub) (seed.contains_right Z) seed.transitive (principal x)

#print axioms vp_maximal_all_trace_representation
#print axioms vp_principal_from_all_real_sets
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
