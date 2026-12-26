import RouteGLowCompiler
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Any true counted ordinal i admits a counted limit altitude strictly
above both i and ω. This is the actual maximum plus omega construction. -/
theorem counted_limit_rank_above {w i:M.Domain} (hw:M.IsOmega w) (oi:M.IsOrdinal i)
    (count:M.CardinalLessOrEqual J i w) :
    ∃α,M.IsLimitOrdinal α∧M.mem i α∧M.mem w α∧M.CardinalLessOrEqual J α w := by
  have ow:=hw.isOrdinal K
  obtain ⟨id,idf⟩:=ZF.exists_identityBijection Z J w
  have inf:M.IsInfiniteCardinal J w w:=⟨ZF.omega_cardinal_l J Z hw,id,idf.1⟩
  obtain ⟨t,ot,tc,si,sw⟩ : ∃t,M.IsOrdinal t∧M.CardinalLessOrEqual J t w∧
      (i=t∨M.mem i t)∧(w=t∨M.mem w t) := by
    rcases KP.ordinal_trichotomy_l K oi ow with eq|lt|gt
    · exact ⟨w,ow,inf.2,.inl eq,.inl rfl⟩
    · exact ⟨w,ow,inf.2,.inr lt,.inl rfl⟩
    · exact ⟨i,oi,count,.inl rfl,.inr gt⟩
  obtain ⟨α,add,_⟩:=ZF.ordinalAddition_existsUnique Z J t ow
  have lim: M.IsLimitOrdinal α := (ZF.ordinalAddition_isNormalOrdinalFunction Z J ot).limit_value
    (hw.isLimitOrdinal K) add
  obtain ⟨e,ze,ew⟩:=hw.1.1
  have ta:M.mem t α:=(ZF.ordinalAddition_mem_iff Z J ow add).mpr
    (.inr ⟨e,ew,(ZF.ordinalAddition_zero_iff Z J ze).mpr rfl⟩)
  exact ⟨α,lim,si.elim (fun eq=>eq.symm ▸ ta) (fun lt=>lim.1.transitive t ta i lt),
    sw.elim (fun eq=>eq.symm ▸ ta) (fun lt=>lim.1.transitive t ta w lt),
    ZF.oa_omega_size_l Z J hw inf tc add⟩
#print axioms counted_limit_rank_above
end UltimateL.RouteA
