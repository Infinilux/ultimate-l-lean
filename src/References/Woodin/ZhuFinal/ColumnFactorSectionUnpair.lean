import ColumnFactorTraceData
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem section_unpair {w R S V F X g : M.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F)
    (gx : M.mem g X)
    (pair : ∀ x p,Rd_entry_d x p g → ∃ a b,KPair_d M p a b) :
    ∃ l r,M.mem l X ∧ M.mem r X ∧
      (∀ x a, Rd_entry_d x a l → ∃ p b,Rd_entry_d x p g ∧ KPair_d M p a b) ∧
      (∀ x b,Rd_entry_d x b r → ∃ p a,Rd_entry_d x p g ∧ KPair_d M p a b) := by
  have gf := fn0_function_l K ((secs g).mp gx).1
  obtainₛ C,cr := ⟪R ∪ V⟫
  obtainₛ P,_pr,pr := ⟪x,y ∈ C | ∃ p b,rd_entry0_sat_l(x,p,g) ∧ kpair0_sat_l(p,y,b)⟫ using J
  obtainₛ Q,_qr,qr := ⟪x,y ∈ C | ∃ p a,rd_entry0_sat_l(x,p,g) ∧ kpair0_sat_l(p,a,y)⟫ using J
  have pieces x (xr : M.mem x R) :
      ∃ Y p a b,Rd_entry_d x Y F ∧ M.mem a Y ∧ M.mem b Y ∧ Rd_entry_d x p g ∧ KPair_d M p a b := by
    obtain ⟨Y,xY⟩ := ffam x xr
    obtain ⟨p,pV,xp⟩ := gf.2.2 x xr
    obtain ⟨a,b,s,t,sa,tab,pm⟩ := pair x p xp
    have pY := ((secs g).mp gx).2 x Y p xY xp
    have sY := trans x Y xY p pY s ((pm s).mpr (.inl rfl))
    have tY := trans x Y xY p pY t ((pm t).mpr (.inr rfl))
    exact ⟨Y,p,a,b,xY,trans x Y xY s sY a ((sa a).mpr rfl),
      trans x Y xY t tY b ((tab b).mpr (.inr rfl)),xp,s,t,sa,tab,pm⟩
  obtain ⟨l,lX,lr⟩ := bound_factor_choice Z real ord secs car (P:=P) (by
    intro x xr
    obtain ⟨Y,p,a,b,xY,aY,bY,xp,pp⟩ := pieces x xr
    exact ⟨Y,a,xY,aY,(pr x a).mpr ⟨(cr x).mpr (.inl xr),(cr a).mpr (.inr ((car x Y xY a).mp aY).1),p,b,xp,pp⟩⟩)
  obtain ⟨r,rX,rr⟩ := bound_factor_choice Z real ord secs car (P:=Q) (by
    intro x xr
    obtain ⟨Y,p,a,b,xY,aY,bY,xp,pp⟩ := pieces x xr
    exact ⟨Y,b,xY,bY,(qr x b).mpr ⟨(cr x).mpr (.inl xr),(cr b).mpr (.inr ((car x Y xY b).mp bY).1),p,a,xp,pp⟩⟩)
  exact ⟨l,r,lX,rX,fun x a xa=>((pr x a).mp (lr x a xa)).2.2,fun x b xb=>((qr x b).mp (rr x b xb)).2.2⟩
#print axioms section_unpair
end UltimateL.RouteCol
