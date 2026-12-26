import UBDerivedVopenkaFinal
import ColumnVpODCountedSubset
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- Each genuine relative degree is countable in the AD universe.
We use a wellorder in HOD(S,x) for a single witness x only, never
an actual function selecting representatives of the degree quotient. -/
theorem vp_degree_counted {w R d : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : ∀ a,M.mem a S→M.IsOrdinal a)
    (witness : ∃ x,M.mem x R∧RelDegree R S x d) :
    ∃ f,M.IsSetFunctionFromTo J f w d ∧ M.IsSetSurjectiveOnto J f w d := by
  obtain ⟨x,xr,degree⟩ := witness
  obtain ⟨T,seed⟩ := seed_exists Z S x
  obtain ⟨_,r,_,eq,_⟩ := relative_degree_is_inner_reals Z real seed degree
  obtain ⟨p,pair⟩ := J.total S x
  have hd := relative_factor_all_hb Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair r.val r.property
  have hh : Hb_d p d := eq ▸ hd
  obtain ⟨q,a,g,ce⟩ := vp_canonical_enum Z p hh
  have xd := (degree x).mpr ⟨xr,rel_le_refl Z S x⟩
  obtain ⟨f,ff,fo⟩ := ordinal_enumerated_real_set_countable Z real ad dc
    (fun y yd=>((degree y).mp yd).1) ce.1.1 ce.1.2.1.1.1 ce.1.2.1.2 xd
  exact ⟨f,fn0_function_l K ff,fo⟩

#print axioms vp_degree_counted
end UltimateL.HODSeat.RelativeDegree.Vopenka
