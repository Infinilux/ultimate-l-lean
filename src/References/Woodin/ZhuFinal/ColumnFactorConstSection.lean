import ColumnFactorTraceSource
import UBPositiveGenericReal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate FactorConst / factorConst_m (R a f) in M :=
  ⟪∀ x y,rd_entry0_sat_l(x,y,f) ↔ x ∈ R ∧ y=a⟫

include Z in
theorem factor_constant_section {R V S F X a : M.Domain}
    (av : M.mem a V) (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (localA : ∀ x,M.mem x R → ∀ U,Seed (M:=M) S x U → La_d U a) :
    ∃ f,M.mem f X ∧ FactorConst (M:=M) R a f := by
  obtain ⟨f,ff,fr⟩ := fn0_constant_l K (A:=R) av
  refine ⟨f,(secs f).mpr ⟨ff,?_⟩,?_⟩
  · intro x Y y xY xy
    obtain ⟨xr,eq⟩ := (fr x y).mp xy
    subst y
    obtain ⟨U,u,pair,tc⟩ := seed_exists Z S x
    exact (car x Y xY a).mpr ⟨av,u,U,pair,tc,localA x xr U ⟨u,pair,tc⟩⟩
  · intro x y
    exact (fr x y).trans (and_congr_right fun _=>⟨fun eq=>fun _=>eq ▸ Iff.rfl,fun h=>Z.1.eq_of_same_members y a h⟩)

include Z in
theorem factor_identity_section {R V S F X : M.Domain}
    (rV : M.MemberSubset R V) (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y) :
    ∃ f,M.mem f X ∧ ∀ x y,Rd_entry_d x y f ↔ M.mem x R ∧ y=x := by
  obtainₛ (point) f,ff,fr := ⟪x ∈ R ↦ y ∈ V | y=x⟫ using J
  case bound =>
    intro x y xr eq
    exact eq.symm ▸ rV x xr
  refine ⟨f,(secs f).mpr ⟨fn0_of_function_l K ff,?_⟩,?_⟩
  · intro x Y y xY xy
    obtain ⟨xr,eq⟩ := (fr x y).mp xy
    obtain ⟨U,u⟩ := seed_exists Z S x
    subst y
    obtain ⟨p,pair,tc⟩ := u
    exact (car x Y xY x).mpr ⟨rV x xr,p,U,pair,tc,(show Seed (M:=M) S x U from ⟨p,pair,tc⟩).contains_right Z⟩
  · intro x y
    exact fr x y


#print axioms factor_constant_section
#print axioms factor_identity_section
end UltimateL.RouteCol
