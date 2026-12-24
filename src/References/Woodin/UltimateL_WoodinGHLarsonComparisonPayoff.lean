import UltimateL_WoodinGHLarsonNativeComparisonSource
import UltimateL_WoodinGHLarsonNativeLowExact

/-! The original comparison input feeds the literal §9.3 payoff and then the original projection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_comparison_row_exact_of_low_product
    {w R D U E θ S A₀ ξ δ Words T H L F q C₀ D₀ κ z W V Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (ord : M.IsOrdinal δ) (wd : M.mem w δ) (words : Fseq_space_d J w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words T H L F q)
    (fields : La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ q ∧ La_d A₀ C₀ ∧ La_d A₀ D₀)
    (read : ∀ x, M.mem x R → (M.mem x E ↔ GhPrefixLess Z w δ Words T H L F q C₀ D₀ x))
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) :
    ∃ X Hs O Runs Pay Exact P Q B τ,
      GhLarsonStrongCodeOutput Z w X Hs O Runs Pay P Q B τ E ∧
      M.mem X θ ∧ GhLarsonGenericStructure Z w X P Q B τ ∧
      GhLarsonDigitSeparation w P Q τ ∧
      (∀ y, M.mem y Exact ↔ M.mem y Runs ∧ GhLarsonExactRun w P Q B τ E y) ∧
      ¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs Exact σ := by
  obtain ⟨ν,U₀,C,A,B,r,src,available⟩ :=
    gh_larson_native_source_of_comparison_row Z real base ord wd words row fields read
  exact gh_larson_exact_of_actual_low_product Z real dc degrees mu ultra cc oξ sξ base
    src available ad product inf low ne

theorem gh_larson_original_payoff_comparison_projection
    {w R D U E θ S A₀ ξ δ Words T H L F q C₀ D₀ κ z W V Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (ord : M.IsOrdinal δ) (wd : M.mem w δ) (words : Fseq_space_d J w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words T H L F q)
    (fields : La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ q ∧ La_d A₀ C₀ ∧ La_d A₀ D₀)
    (read : ∀ x, M.mem x R → (M.mem x E ↔ GhPrefixLess Z w δ Words T H L F q C₀ D₀ x))
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    (det : GhOrdinalDeterminacy Z w R θ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) : GhOrdinaryProjection Z w θ E := by
  obtain ⟨X,Hs,O,Runs,Pay,Exact,P,Q,B,τ,code,xt,_,_,spec,noII⟩ :=
    gh_larson_comparison_row_exact_of_low_product Z real ad dc degrees mu ultra cc base oξ sξ
      ord wd words row fields read product inf low ne
  exact gh_larson_exact_output_projection Z code real inf det xt
    (inf.1.1.transitive.memberSubset xt) ne spec noII

#print axioms gh_larson_comparison_row_exact_of_low_product
#print axioms gh_larson_original_payoff_comparison_projection
end UltimateL.Intro.RankMarker
