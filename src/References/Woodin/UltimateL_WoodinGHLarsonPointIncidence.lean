import UltimateL_WoodinGHLarsonPointFilter

/-! Form the point-incidence table uniformly from the actual inverse
address charts, without choosing a representative for a quotient. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonNativePointIncidence / ghLarsonNativePointIncidence_m (Codes x d p) in M :=
  ⟪∃ F c, rd_entry0_sat_l(d,F,Codes) ∧ rd_entry0_sat_l(p,c,F) ∧ x ∈ c⟫

include Z in
theorem gh_larson_native_point_incidence_graph {D κ : M.Domain} (Codes x : M.Domain) :
    ∃ T, M.IsSetRelation J T ∧ ∀ d p, (Rd_entry_d d p T ↔
      M.mem d D ∧ M.mem p κ ∧ GhLarsonNativePointIncidence (M:=M) Codes x d p) := by
  obtainₛ C,cc := ⟪D ∪ κ⟫
  obtainₛ T,t,read := ⟪d,p ∈ C | d ∈ D ∧ p ∈ κ ∧ GhLarsonNativePointIncidence(Codes,x,d,p)⟫ using J
  exact ⟨T,t.1,fun d p => (read d p).trans ⟨fun h => h.2.2,fun h =>
    ⟨(cc d).mpr (.inl h.1),(cc p).mpr (.inr h.2.1),h⟩⟩⟩

#print axioms gh_larson_native_point_incidence_graph
end UltimateL.Intro.RankMarker
