import UBDerivedAugmentedOuterGoal
import ColumnZhuInitialSourceRead
import UltimateL_WoodinGHThetaRegular
import UltimateL_WoodinGHSteelTrangParameterCarrier
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

/-- The actual original high-case data, chosen BEFORE the inverse
Prikry construction. In particular the ordinal code Uold is already
a literal original N object built from the SAME certificate tree. -/
structure ZhuFixedOuterPreparation (w R θ z:M.Domain) where
  H:M.Domain
  h:M.Domain
  F:M.Domain
  idx:M.Domain
  L:M.Domain
  A:M.Domain
  NP:M.Domain
  D:M.Domain
  b:M.Domain
  C:M.Domain
  μ:M.Domain
  P:M.Domain
  O:M.Domain
  Q:M.Domain
  V:M.Domain
  k:M.Domain
  o:M.Domain
  τ:M.Domain
  eff:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C μ P O Q V k
  data:ZhuDecodedGoodData Z w R θ z
  code:ZhuGroundClassCode Z w R data.base.S' D b C μ z
  ow:M.mem o w
  qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F NP T∧EffOldTreeCode w R F idx o T
  top:M.mem F Q
  alltop:∀q,M.mem q Q→Rd_entry_d q F V
  name:EffDigitName Z w R F NP Q F τ

variable {E:Structure.{0}}(ZE:E.Models ZF)(e:FullMap M E)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)

include Z ZE in
theorem zhu_fixed_outer_preparation (inner:Im_d e.map)
    {w R θ z f g B A₀ T₀:M.Domain}
    (real:Baire_d J w R)(adplus:PrincipalADPlus Z R)(th:Theta J R θ)
    (sub0:M.MemberSubset A₀ R)(seed:Seed (M:=M) A₀ R T₀)(all:∀x,La_d T₀ x)
    (ze:∀u,¬M.mem u z)(zw:M.mem z w)(idx:Kc_index_d J w f g)
    (upper:Baire_d JE (e.map w) (e.map R))(ad':AD_d JE)
    (br:M.MemberSubset B R)(bad:¬GhTwoSuslin Z w R B)
    {Λ Y F T:E.Domain}(oΛ:E.IsOrdinal Λ)(pair:E.IsCartesianProduct JE Y (e.map w) Λ)
    (fs:Fseq_space_d JE (e.map w) Y F)(tree:Tree_d F T)
    (read:∀x,E.mem x (e.map R)→(Tp_projection_d JE (e.map w) (e.map w) Y F T x↔E.mem x (e.map B))):
    Nonempty (ZhuFixedOuterPreparation Z w R θ z):=by
  obtain ⟨w',θ',real',th',ad,dc',inf,det'⟩:=adplus
  have we:w'=w:=real'.1.eq_l Z.1 real.1
  have eqθ:θ'=θ:=Theta.unique Z th' th
  have dc:Dc_d J w:=we ▸ dc'
  have det:∀η,M.mem η θ→OrdinalPullbackDetAt Z w η R:=we ▸ eqθ ▸ det'
  have card: M.IsCardinal J θ:=(gh_theta_regular Z real sub0 seed all th).isCardinal
  have wθ:M.mem w θ:=by
    obtain ⟨z0,_,z0w⟩:=real.1.1.1
    obtainₛ (point) F0,ff,read0:=⟪x ∈ R ↦ i ∈ w | Rd_entry_d(z0,i,x)⟫ using J
    case value =>
      intro x xr
      obtain ⟨i,iw,xi⟩:=((real.2 x).mp xr).2.2 z0 z0w
      exact ⟨i,iw,xi,fun j h=>(real.2 x |>.mp xr).1.2 z0 i j xi h⟩
    have onto:M.IsSetSurjectiveOnto J F0 R w:=by
      intro i iw
      obtain ⟨x,xf,law⟩:=fn0_constant_l K (A:=w) iw
      have xr:=(real.2 x).mpr (fn0_function_l K xf)
      exact ⟨x,xr,(read0 x i).mpr ⟨xr,(law z0 i).mpr ⟨z0w,rfl⟩⟩⟩
    exact UltimateL.HODSeat.RelativeDegree.surjected_ordinal_below_theta Z th (real.1.isOrdinal K) ff onto
  obtain ⟨data⟩:=zhu_actual_original_decoded_source Z ZE e inner real ad dc th sub0 seed all card wθ det ze zw idx upper ad' br bad oΛ pair fs tree read
  obtain ⟨H,h,F,idx,L,A,N,D,b,C,μ,P,O,Q,V,k,o,τ,eff,ow,_,qr,top,alltop,name⟩:=eff_actual_named_common_source Z real ad dc ze zw
  obtain ⟨code⟩:=zhu_ground_class_code Z real.1 dc eff.B eff.ul eff.cc data.base.ordS' zw
  exact ⟨⟨H,h,F,idx,L,A,N,D,b,C,μ,P,O,Q,V,k,o,τ,eff,data,code,ow,qr,top,alltop,name⟩⟩

#print axioms zhu_fixed_outer_preparation
end UltimateL.RouteCol
