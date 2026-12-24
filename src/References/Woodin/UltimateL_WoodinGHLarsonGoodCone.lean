import UltimateL_WoodinGHSConstructibleMeasure

/-! Passing from cofinally attainable fibre arithmetic to a genuine
measure-one family. The degrees are represented by their actual
downward real sets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

include Z in
theorem gh_larson_cofinal_fibres_large {R D U A : M.Domain}
    (mu : GhSCone (M:=M) R D U) (ultra : Maximal_d (ℳ:=M) D U)
    (asub : M.MemberSubset A D)
    (cofinal : ∀ c, M.mem c R → ∃ d, M.mem d A ∧ M.mem c d) :
    M.mem A U := by
  obtainₛ P,pp := ⟪𝒫(D)⟫
  obtainₛ B,bb := ⟪d ∈ D | d ∉ A⟫
  rcases maximal_decides_d K pp ultra asub bb with au|bu
  · exact au
  · obtain ⟨_,c,cr,hit⟩ := (mu B).mp bu
    obtain ⟨d,da,cd⟩ := cofinal c cr
    exact (((bb d).mp (hit d (asub d da) cd)).2 da).elim

include Z in
theorem gh_larson_positive_fibres_large {R D U E : M.Domain}
    (mu : GhSCone (M:=M) R D U) (sub : M.MemberSubset E R)
    (nonempty : ∃ x, M.mem x E) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B ↔ M.mem d D ∧ ∃ x, M.mem x E ∧ M.mem x d := by
  obtain ⟨c,ce⟩ := nonempty
  obtainₛ B,bb := ⟪d ∈ D | ∃ x ∈ E, x ∈ d⟫
  exact ⟨B,(mu B).mpr ⟨fun d db => ((bb d).mp db).1,c,sub c ce,
    fun d dd cd => (bb d).mpr ⟨dd,c,ce,cd⟩⟩,bb⟩

#print axioms gh_larson_cofinal_fibres_large
#print axioms gh_larson_positive_fibres_large
end UltimateL.Intro.RankMarker
