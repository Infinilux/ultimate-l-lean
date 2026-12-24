import UltimateL_WoodinGHLarsonNativeLowExact

/-! The exact original game, rather than a soundness substitute, feeds the original projection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_original_payoff_direct_projection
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
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) : GhOrdinaryProjection Z w θ E := by
  obtain ⟨X,Hs,O,Runs,Pay,Exact,P,Q,B,τ,code,xt,_,_,spec,noII⟩ :=
    gh_larson_direct_row_exact_of_low_product Z real ad dc degrees mu ultra cc base oξ sξ
      ord wd words row fields read product inf low ne
  exact gh_larson_exact_output_projection Z code real inf det xt
    (inf.1.1.transitive.memberSubset xt) ne spec noII

#print axioms gh_larson_original_payoff_direct_projection
end UltimateL.Intro.RankMarker
