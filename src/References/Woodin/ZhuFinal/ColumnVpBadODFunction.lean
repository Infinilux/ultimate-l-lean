import ColumnFixedCodeDegreeEquivalence
import UBMaximalTraceCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpBadODReal / vpBadODReal_m (S x y) in M using Z.1,K,J :=
  ⟪¬ RelLe(S,y,x) ∧ ∃p,kpair0_sat_l(p,S,x) ∧ ob_sat_l(p,y)⟫

theorem vp_bad_od_function {w R S : M.Domain}
    (_real : Baire_d J w R) :
    ∃ F,M.IsSetFunctionFromTo J F R R ∧
      ∀x y,Rd_entry_d x y F → ((∃ z,M.mem z R∧VpBadODReal (M:=M) S x z)→VpBadODReal (M:=M) S x y) := by
  obtainₛ P,_pr,pr := ⟪x,y∈R | VpBadODReal(S,x,y) ∨
    (y=x ∧ ¬∃z∈R,VpBadODReal(S,x,z))⟫ using J
  obtain ⟨F,ff,fr⟩ := degree_od_uniformize Z (S:=S) (P:=P) (D:=R) (Y:=R) (by
    intro x xr
    by_cases yes : ∃ y,M.mem y R∧VpBadODReal (M:=M) S x y
    · obtain ⟨y,yr,no,p,pp,od⟩ := yes
      exact ⟨y,yr,(pr x y).mpr ⟨xr,yr,.inl ⟨no,p,pp,od⟩⟩,p,pp,od⟩
    · obtain ⟨p,pp⟩ := J.total S x
      exact ⟨x,xr,(pr x x).mpr ⟨xr,xr,.inr ⟨rfl,yes⟩⟩,p,pp,(ordered_pair_ob Z pp).2⟩)
  refine ⟨F,ff,?_⟩
  intro x y xy yes
  rcases ((pr x y).mp (fr x y xy)).2.2 with h|⟨_,no⟩
  · exact h
  · exact (no yes).elim

#print axioms vp_bad_od_function
end UltimateL.RouteCol
