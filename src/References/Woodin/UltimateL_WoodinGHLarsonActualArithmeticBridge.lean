import UltimateL_WoodinGHLarsonNativeDirectSource
import UltimateL_WoodinGHLarsonArithmeticActual

/-! The arithmetic input is proved on the original cone, not passed
as an additional assumption to the original low-code projection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_projection_of_low_product
    {w S R D U E θ A₀ ξ ν Words T H L F r κ z W V Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (base : Seed (M:=M) S S A₀)
    (source : GhLarsonBooleanSource Z w R E ν Words T H L F r)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r)
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    (det : GhOrdinalDeterminacy Z w R θ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) : GhOrdinaryProjection Z w θ E :=
  gh_larson_projection_of_actual_low_product Z real dc degrees mu ultra cc oξ sξ base source fields
    (gh_larson_actual_arithmetic_cone Z real ad dc oξ sξ degrees mu ultra) product inf low det ne

theorem gh_larson_direct_row_projection_of_low_product
    {w R D U E θ S A₀ ξ δ Words T H L F q κ z W V Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (ord : M.IsOrdinal δ) (wd : M.mem w δ) (words : Fseq_space_d J w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words T H L F q)
    (fields : La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ q)
    (read : ∀ x, M.mem x R → (M.mem x E ↔ GhBooleanRowHit Z T H L F q x w))
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    (det : GhOrdinalDeterminacy Z w R θ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) : GhOrdinaryProjection Z w θ E :=
  gh_larson_direct_row_projection_of_actual_low_product Z real dc degrees mu ultra cc base oξ sξ
    ord wd words row fields read
    (gh_larson_actual_arithmetic_cone Z real ad dc oξ sξ degrees mu ultra) product inf low det ne

theorem gh_larson_actual_positive_arithmetic_cone
    {w S R D U E ξ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) :
    ∃ G, M.mem G U ∧ ∀ d, M.mem d G →
      M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d ∧
      ∃ x, M.mem x d ∧ M.mem x E := by
  obtain ⟨G,gu,good⟩ := gh_larson_actual_arithmetic_cone Z real ad dc oξ sξ degrees mu ultra
  obtainₛ A,ar := ⟪x ∈ R | x ∈ E⟫
  obtain ⟨x,xf,xe⟩ := ne
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  obtain ⟨B,bu,bread⟩ := gh_larson_positive_fibres_large Z mu
    (fun a aa => ((ar a).mp aa).1) ⟨x,(ar x).mpr ⟨xr,xe⟩⟩
  obtain ⟨I,iu,ig,ib⟩ := ultra.1.base_l.meet G B gu bu
  refine ⟨I,iu,fun d di => ?_⟩
  obtain ⟨dd,gd⟩ := good d (ig d di)
  obtain ⟨_,a,aa,ad⟩ := (bread d).mp (ib d di)
  exact ⟨dd,gd,a,ad,((ar a).mp aa).2⟩

#print axioms gh_larson_projection_of_low_product
#print axioms gh_larson_direct_row_projection_of_low_product
#print axioms gh_larson_actual_positive_arithmetic_cone
end UltimateL.Intro.RankMarker
