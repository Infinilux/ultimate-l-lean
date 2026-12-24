import UltimateL_WoodinGHLarsonCofinalCH
import UltimateL_WoodinGHLarsonArithmeticCone

/-! Bridges the actual CH sentence to the fixed Baire arithmetic
predicate used by the S-degree measure. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_fibre_ch_of_ch {w A : M.Domain} (ow : M.IsOmega w)
    (tr : M.TransitiveSet A)
    (ch : CH_d (kp_pair_l (ZF.modelsKP (la_model_zf_l A Z tr)))) :
    GhLarsonFibreCH Z w A tr := by
  let N := relativeModel Z A
  let W := la_model_zf_l A Z tr
  let K₀ := ZF.modelsKP W
  let I := kp_pair_l K₀
  let w₀ : N.Domain := ⟨w,la_ordinal_l A (ZF.models_kpi_l Z) tr (ow.isOrdinal K)⟩
  have hw₀ : N.IsOmega w₀ := la_omega_l A Z tr ow
  obtain ⟨R,r⟩ := baire_exists_l I W hw₀
  obtain ⟨κ,cs,_⟩ := ZF.cardinalSuccessor_existsUnique W I (hw₀.isOrdinal K₀)
  have hk : N.IsHartogsNumber I κ w₀ :=
    ⟨cs.1.1,fun _ o => ⟨ZF.cardinal_succ_bound_l I W cs,ZF.cardinal_succ_mem_l I W cs o⟩⟩
  exact ⟨w₀.property,κ,R,r,cs,gh_larson_ch_baire_bound W r hk ch⟩

theorem gh_larson_actual_ch_route {w S R ξ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : M.IsOrdinal ξ) (sub : M.MemberSubset S ξ) :
    ∀ c, M.mem c R → ∃ x A, M.mem x R ∧ GhSIn S x c ∧
      ∃ seed : Seed (M:=M) S x A, GhLarsonFibreCH Z w A seed.transitive := by
  intro c cr
  obtain ⟨B,b⟩ := seed_exists Z S c
  obtain ⟨x,A,xr,xc,q,ch⟩ := gh_larson_cofinal_actual_ch Z real ad dc ord sub cr b
  exact ⟨x,A,xr,xc,q,gh_larson_fibre_ch_of_ch Z real.1 q.transitive ch⟩

#print axioms gh_larson_fibre_ch_of_ch
#print axioms gh_larson_actual_ch_route
end UltimateL.Intro.RankMarker
