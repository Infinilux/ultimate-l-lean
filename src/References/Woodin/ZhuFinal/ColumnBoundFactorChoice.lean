import ColumnBoundFactorCarrier
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Ground section uniformization by least ordinal code from (S,x).
All witnesses are inside the actual factor, with no degree selector. -/
theorem bound_factor_choice {w R S V F X P : M.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (total : ∀ x,M.mem x R → ∃ Y y,Rd_entry_d x Y F ∧ M.mem y Y ∧ Rd_entry_d x y P) :
    ∃ g,M.mem g X ∧ ∀ x y,Rd_entry_d x y g → Rd_entry_d x y P := by
  obtainₛ C,cr := ⟪R ∪ V⟫
  obtainₛ Q,_qr,read := ⟪x,y ∈ C | x ∈ R ∧ BoundFactorMember(S,x,V,y) ∧ rd_entry0_sat_l(x,y,P)⟫ using J
  obtain ⟨g,gf,hit⟩ := degree_od_uniformize Z (S:=S) (P:=Q) (D:=R) (Y:=V) (by
    intro x xr
    obtain ⟨Y,y,xy,yY,yp⟩ := total x xr
    have m := (car x Y xy y).mp yY
    obtain ⟨v,p,T,pp,tc,alive⟩ := m
    obtain ⟨q,qp⟩ := J.total S x
    have ox := relative_factor_all_ob Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) ⟨p,pp,tc⟩ qp y alive
    exact ⟨y,v,(read x y).mpr ⟨(cr x).mpr (.inl xr),(cr y).mpr (.inr v),xr,⟨v,p,T,pp,tc,alive⟩,yp⟩,q,qp,ox⟩)
  refine ⟨(g), (secs g).mpr ⟨fn0_of_function_l K gf,?_⟩,?_⟩
  · intro x a y xa xy
    have m := ((read x y).mp (hit x y xy)).2.2.2.1
    exact (car x a xa y).mpr m
  · intro x y xy
    exact ((read x y).mp (hit x y xy)).2.2.2.2

#print axioms bound_factor_choice
end UltimateL.RouteCol
