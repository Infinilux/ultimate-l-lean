import ColumnFixedConstCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_const_section {R V X a : M.Domain}
    (av : M.mem a V) (space : M.IsFunctionSpace J X R V) :
    ∃ f,M.mem f X ∧ FactorConst (M:=M) R a f := by
  obtain ⟨f,ff,fr⟩ := fn0_constant_l K (A:=R) av
  exact ⟨f,(space f).mpr (fn0_function_l K ff),fun x y=>(fr x y).trans
    (and_congr_right fun _=>⟨fun eq=>eq ▸ fun _=>Iff.rfl,Z.1.eq_of_same_members y a⟩)⟩

theorem fixed_const_table {R V X D : M.Domain}
    (dv : M.MemberSubset D V) (space : M.IsFunctionSpace J X R V) :
    ∃ L,M.IsSetFunctionFromTo J L D X ∧ ∀ a f,Rd_entry_d a f L → FactorConst (M:=M) R a f := by
  obtainₛ (point) L,lf,lr := ⟪a∈D ↦ f∈X | f∈X ∧ FactorConst(R,a,f)⟫ using J
  case total =>
    intro a ad
    exact fixed_const_section Z (dv a ad) space
  case unique =>
    rintro a ad f g ⟨fx,c⟩ ⟨gx,gc⟩
    apply ((space f).mp fx).1.1.eq_of_pairMember_iff Z.1 ((space g).mp gx).1.1
    intro x y
    exact (factor_const_read Z c x y).trans (factor_const_read Z gc x y).symm
  exact ⟨L,lf,fun a f af=>((lr a f).mp af).2.2⟩

#print axioms fixed_const_table
end UltimateL.RouteCol
