import ColumnFactorConstSection
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem factor_const_read {R a f : M.Domain} (c : FactorConst (M:=M) R a f) :
    ∀ x y,Rd_entry_d x y f ↔ M.mem x R ∧ y=a :=
  fun x y=>(c x y).trans (and_congr_right fun _=>⟨Z.1.eq_of_same_members y a,fun eq=>eq ▸ fun _=>Iff.rfl⟩)

include Z in
theorem factor_const_table {R V S F X D : M.Domain}
    (dv : M.MemberSubset D V) (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (localA : ∀ a,M.mem a D → ∀ x,M.mem x R → ∀ U,Seed (M:=M) S x U → La_d U a) :
    ∃ L,M.IsSetFunctionFromTo J L D X ∧ ∀ a f,Rd_entry_d a f L → FactorConst (M:=M) R a f := by
  obtainₛ (point) L,lf,lr := ⟪a ∈ D ↦ f ∈ X | f ∈ X ∧ FactorConst(R,a,f)⟫ using J
  case total =>
    intro a ad
    obtain ⟨f,fx,c⟩ := factor_constant_section Z (dv a ad) secs car (localA a ad)
    exact ⟨f,fx,c⟩
  case unique =>
    rintro a ad f g ⟨fx,c⟩ ⟨gx,gc⟩
    apply (fn0_function_l K ((secs f).mp fx).1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K ((secs g).mp gx).1).1.1
    intro x y
    exact (factor_const_read Z c x y).trans (factor_const_read Z gc x y).symm
  exact ⟨L,lf,fun a f af=>((lr a f).mp af).2.2⟩
#print axioms factor_const_table
end UltimateL.RouteCol
