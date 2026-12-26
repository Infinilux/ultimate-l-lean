import UltimateL_WoodinGHSlidingSharpDef
import UltimateL_WoodinGHOneSidedBoundary
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {θ : M.Domain}
include Z in
/-- At a sharp cut, one omitted projection suffices for the original
graph, not just a cofinal approximation or a changed test. -/
theorem gh_sliding_single_tree
    (real : Baire_d J w R) (th : Theta J R θ)
    (er : M.MemberSubset E R) (out : ¬ M.mem E U) (sharp : GhSlideSharp (M:=M) w R U E) :
    GhTwoSuslin Z w R E ↔
      ∃ B κ, M.MemberSubset B R ∧ ¬ M.mem B U ∧ M.IsOrdinal κ ∧ GhOrdinaryProjection Z w κ B := by
  constructor
  · rintro ⟨_,_,κ,_,_,ok,p,_⟩
    exact ⟨E,κ,er,out,ok,p⟩
  · rintro ⟨B,κ,br,miss,ok,tree⟩
    obtain ⟨pos,h,m,neg⟩ := sharp B br miss
    obtain ⟨C,cm⟩ := cm_exists_l K R E
    have cr : M.MemberSubset C R := fun c h => ((cm c).mp h).1
    have red : Reduces (M:=M) w R C B := by
      refine ⟨h,m,?_⟩
      intro x xr y yr xy
      exact ((cm x).trans (and_iff_right xr)).trans
        ((not_congr (neg x xr y yr xy)).trans Classical.not_not)
    obtain ⟨i,it,p⟩ := gh_suslin_of_reduces Z real th er pos ok tree
    obtain ⟨j,jt,r⟩ := gh_suslin_of_reduces Z real th cr red ok tree
    exact ⟨er,C,i,j,cm,th.1.mem it,p,th.1.mem jt,r⟩

#print axioms gh_sliding_single_tree
end UltimateL.Intro.RankMarker
