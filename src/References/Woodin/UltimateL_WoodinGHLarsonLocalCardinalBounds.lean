import UltimateL_WoodinGHLarsonPartitionBounds
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.PowerBound

/-! From the two local cardinal-arithmetic bounds to the sizes of the
actual forcing conditions and the actual partition indices. The
arithmetic itself, including where it holds on a cone, is not asserted. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_local_cardinal_bounds {w κ δ R X T H L F S U P Q B : M.Domain}
    (ow : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (Xsub : M.MemberSubset X R) (reals : M.CardinalLessOrEqual J R κ)
    (power : ∃ A, M.IsPowerSetOf A κ ∧ M.CardinalLessOrEqual J A δ)
    (f : GhLarsonLocalFamily Z w X T H L F S) (c : GhLarsonPartitionForcing Z w X S U P Q B) :
    M.CardinalLessOrEqual J P δ ∧ M.CardinalLessOrEqual J S δ := by
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z J Xsub
  obtain ⟨_,Rκ⟩ := reals
  obtain ⟨_,xκ⟩ := ZF.exists_compositionInjection Z J incl Rκ
  obtain ⟨A,pA,_,Aδ⟩ := power
  obtainₛ PX,pPX := ⟪𝒫(X)⟫
  obtainₛ XX,pXX := ⟪X × X⟫ using J
  obtainₛ PXX,pPXX := ⟪𝒫(XX)⟫
  obtain ⟨_,xxκ⟩ := ZF.infinite_product_l J Z ow inf ⟨_,xκ⟩ ⟨_,xκ⟩ pXX
  obtain ⟨_,pxκ⟩ := ZF.power_injection_l J Z pPX pA xκ
  obtain ⟨_,pxxκ⟩ := ZF.power_injection_l J Z pPXX pA xxκ
  obtain ⟨_,pPX⟩ := gh_larson_condition_powerset_bound Z c pPX
  obtain ⟨_,sPXX⟩ := gh_larson_partition_powerset_bound Z pXX pPXX f.parts
  obtain ⟨_,pA⟩ := ZF.exists_compositionInjection Z J pPX pxκ
  obtain ⟨_,sA⟩ := ZF.exists_compositionInjection Z J sPXX pxxκ
  exact ⟨ZF.exists_compositionInjection Z J pA Aδ,ZF.exists_compositionInjection Z J sA Aδ⟩

#print axioms gh_larson_local_cardinal_bounds
end UltimateL.Intro.RankMarker
