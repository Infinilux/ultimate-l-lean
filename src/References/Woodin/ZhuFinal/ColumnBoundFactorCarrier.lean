import ColumnBoundFactorOD
import UBRelativeQuotient
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate BoundFactorMember / boundFactorMember_m (S x V y) in M using Z.1,K :=
  ⟪y ∈ V ∧ ∃ p T,pair0_sat_l(p,S,x) ∧ tc_sat_l(p,T) ∧ la_sat_l(T,y)⟫
set_predicate BoundFactorCarrier / boundFactorCarrier_m (S x V Y) in M using Z.1,K :=
  ⟪∀ y,y ∈ Y ↔ BoundFactorMember(S,x,V,y)⟫

include Z in
theorem bound_factor_carriers {R S V : M.Domain}
    (tr : M.TransitiveSet V) :
    ∃ B F X,M.IsPowerSetOf B V ∧ M.IsSetFunctionFromTo J F R B ∧ RelSectionSet R F V X ∧
      (∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y) ∧
      (∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y) := by
  obtain ⟨B,pw⟩ := ZF.exists_powerSet Z V
  obtainₛ (point) F,ff,fr := ⟪x ∈ R ↦ Y ∈ B | BoundFactorCarrier(S,x,V,Y)⟫ using J
  case value =>
    intro x xr
    obtainₛ Y,yr := ⟪y ∈ V | ∃ p T,pair0_sat_l(p,S,x) ∧ tc_sat_l(p,T) ∧ la_sat_l(T,y)⟫
    exact ⟨Y,(pw Y).mpr (fun y yY=>((yr y).mp yY).1),yr,
      fun Q qr=>Z.1.eq_of_same_members Y Q (fun y=>(yr y).trans (qr y).symm)⟩
  obtain ⟨X,xr⟩ := relative_sections_exist Z R F V
  refine ⟨B,F,X,pw,ff,xr,fun x Y xy=>((fr x Y).mp xy).2,?_⟩
  intro x Y xy a aY b ba
  have read := ((fr x Y).mp xy).2
  obtain ⟨av,p,T,pp,tc,la⟩ := (read a).mp aY
  exact (read b).mpr ⟨tr a av b ba,p,T,pp,tc,la_transitive_l T (ZF.models_kpi_l Z) tc.1 la ba⟩


#print axioms bound_factor_carriers
end UltimateL.RouteCol
