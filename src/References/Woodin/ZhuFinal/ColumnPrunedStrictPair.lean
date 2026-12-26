import ColumnPrunedCardinalPair

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

/-- For EVERY uncountable cardinal ell, including successor cardinals
and possible singular successors, the entire canonical square of
a single strict smaller ordinal has bounded codes below ell.
Neither regularity nor existence of an intermediate cardinal is used. -/
theorem pruned_cardinal_pair_uniform_strict {w ell ν:M.Domain} (hw:M.IsOmega w)
    (card:M.IsCardinal J ell) (wBelow:M.mem w ell) (νell:M.mem ν ell):
    ∃ γ,M.mem γ ell∧∀ a b c,M.mem a ν→M.mem b ν→Oc_pair_d J a b c→M.mem c γ := by
  have oν:=card.1.mem νell
  obtain ⟨X,prod⟩:=ZF.exists_cartesianProduct Z J ν ν
  obtain ⟨R,rel,well⟩:=ZF.exists_canonicalOrdinalPairWellOrder Z J oν prod
  obtain ⟨γ,typ,_⟩:=ZF.wellOrderType_existsUnique Z J well
  have og:=typ.isOrdinal Z J well
  obtain ⟨v,cv,_⟩:=ZF.ordinalCardinal_existsUnique Z J oν
  have vell:M.mem v ell:=by
    rcases KP.ordinal_trichotomy_l K cv.1.1 oν with eq|lt|gt
    · exact eq.symm▸νell
    · exact card.1.transitive _ νell _ lt
    · exact (cv.1.2 ν gt (cv.2.symm Z J)).elim
  have small:∃ u,M.mem u ell∧M.CardinalLessOrEqual J X u := by
    rcases KP.ordinal_trichotomy_l K cv.1.1 (hw.isOrdinal K) with eq|lt|gt
    · have inf:M.IsInfiniteCardinal J w v:=⟨cv.1,ZF.exists_inclusionInjection Z J (eq▸fun _ h=>h)⟩
      exact ⟨v,vell,ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z J cv prod
        (ZF.infiniteCardinal_selfMultiplication Z J hw (ZF.omega_cardinal_l J Z hw) inf)⟩
    · obtain ⟨Y,pY⟩:=ZF.exists_cartesianProduct Z J v v
      obtain ⟨u,uw,⟨F,fi⟩⟩:=ZF.cartesianSquare_bounded_in_omega Z J hw lt pY
      obtain ⟨H,Hb⟩:=cv.2
      obtain ⟨G,Gb⟩:=ZF.equinumerous_cartesianProduct Z J pY prod Hb Hb
      obtain ⟨I,Ii⟩:=ZF.exists_inverseBijection Z J Gb
      exact ⟨u,card.1.transitive _ wBelow _ uw,ZF.exists_compositionInjection Z J Ii.1 fi⟩
    · have inf:M.IsInfiniteCardinal J w v:=⟨cv.1,ZF.exists_inclusionInjection Z J (cv.1.1.transitive.memberSubset gt)⟩
      exact ⟨v,vell,ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z J cv prod
        (ZF.infiniteCardinal_selfMultiplication Z J hw (ZF.omega_cardinal_l J Z hw) inf)⟩
  obtain ⟨u,uell,⟨F,fi⟩⟩:=small
  obtain ⟨G,gb⟩:=typ.equinumerous Z J well
  obtain ⟨H,hi⟩:=ZF.exists_inverseBijection Z J gb
  have gu:=ZF.exists_compositionInjection Z J hi.1 fi
  have gell:M.mem γ ell:=by
    rcases KP.ordinal_trichotomy_l K og card.1 with eq|lt|gt
    · exact (ZF.cardinal_not_le_member_l J Z card uell (eq▸gu)).elim
    · exact lt
    · obtain ⟨I,ii⟩:=ZF.exists_inclusionInjection Z J (og.transitive.memberSubset gt)
      obtain ⟨P,pi⟩:=gu
      exact (ZF.cardinal_not_le_member_l J Z card uell (ZF.exists_compositionInjection Z J ii pi)).elim
  refine ⟨γ,gell,fun a b c an bn code=>?_⟩
  obtain ⟨s,p,pp,cp⟩:=code
  have px:M.mem p X:=(prod p).mpr ⟨a,an,b,bn,pp⟩
  obtain ⟨T,coll,rng⟩:=typ
  exact (rng c).mpr ⟨p,oc_at_function_l J Z oν rel coll px cp⟩

#print axioms pruned_cardinal_pair_uniform_strict
end UltimateL.RouteCol
