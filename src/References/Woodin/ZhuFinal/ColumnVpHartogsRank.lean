import ColumnVpHODOmegaIndex
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_hartogs_rank_parameters {w R θ : M.Domain} (real : Baire_d I w R)
    (th : M.IsHartogsNumber I θ R) :
    ∃κ,M.IsInfiniteCardinal I w κ∧M.mem κ θ∧M.mem w θ∧
      M.CardinalLessOrEqual I R κ∧M.IsRegularCardinal I θ∧M.IsCardinal I θ∧
      (∀a,M.mem a θ→M.CardinalLessOrEqual I a κ)∧
      (∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b) := by
  obtain ⟨κ,card,b,bj⟩ := ZFC.cardinal_rep_l I C R
  obtain ⟨i,ii⟩ := vp_constant_real_injection C real
  obtain ⟨b',bj'⟩ := ZF.exists_inverseBijection Z I bj
  have inf : M.IsInfiniteCardinal I w κ := ⟨card,ZF.exists_compositionInjection Z I ii bj'.1⟩
  have κθ := (th.2 κ card.1).mpr ⟨b,bj.1⟩
  have wθ := (th.2 w (real.1.isOrdinal K)).mpr ⟨i,ii⟩
  have reg := vp_hartogs_real_regular C real th
  have θcard := reg.isCardinal
  have θinf : M.IsInfiniteCardinal I w θ := ⟨θcard,ZF.exists_inclusionInjection Z I (th.1.transitive w wθ)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I real.1 (ZF.omega_cardinal_l I Z real.1) θinf
  refine ⟨κ,inf,κθ,wθ,⟨b',bj'.1⟩,reg,θcard,?_,?_⟩
  · intro a aθ
    obtain ⟨f,ff⟩ := (th.2 a (th.1.mem aθ)).mp aθ
    exact ZF.exists_compositionInjection Z I ff bj'.1
  · exact lim.2.2

#print axioms vp_hartogs_rank_parameters
end UltimateL.RouteCol
