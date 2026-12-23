import UltimateL_WoodinGHPresentedAdjunction

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse

variable {M : Structure.{0}}

set_predicate GhOmegaConstant / ghOmegaConstant_m (w i k) in M :=
  ⟪i ∈ w ∧ ∀ l ∈ w, rd_entry0_sat_l(l,i,k)⟫
set_predicate GhOmegaExplicit / ghOmegaExplicit_m (w R f g i a p) in M :=
  ⟪∃ t ∈ R, ∃ k ∈ R,
    GhCodePair(w,f,g,t,g,a) ∧ GhCodePair(w,f,g,k,p,t) ∧ GhOmegaConstant(w,i,k)⟫
set_predicate GhOmegaRoute / ghOmegaRoute_m (w R f g e i a p) in M :=
  ⟪GhOmegaExplicit(w,R,f,g,i,a,p) ∨
    (GhEqual(i,e) ∧ GhEqual(a,p) ∧ ¬ ∃ j ∈ w, ∃ q ∈ R, GhOmegaExplicit(w,R,f,g,j,a,q))⟫

end UltimateL.Intro.RankMarker
