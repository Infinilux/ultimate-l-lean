import ColumnCutoffCountableLarge
import OrdGameWinning
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpInducedFilter / vpInducedFilter_m (C L z P H) in M :=
  ⟪(∃ p ∈ H,p ∈ C) ∧
    (∀ p ∈ H,p ∈ C ∧ p ∈ P ∧ p ≠ z) ∧
    (∀ p ∈ H,∀ q ∈ P,q ∈ C ∧ q ≠ z ∧ rd_entry0_sat_l(p,q,L) → q ∈ H) ∧
    ∀ p ∈ H,∀ q ∈ H,∃ r ∈ H,rd_entry0_sat_l(r,p,L) ∧ rd_entry0_sat_l(r,q,L)⟫
set_predicate VpGameOutput / vpGameOutput_m (C B L z E T P y) in M :=
  ⟪∃ H,VpInducedFilter(C,L,z,P,H) ∧
      (∀ i ∈ B,i ∈ P → ∃ p ∈ H,rd_entry0_sat_l(i,p,E)) ∧
      ∀ k,k ∈ y ↔ ∃ p ∈ H,rd_entry0_sat_l(p,k,T)⟫
set_predicate VpGameGood / vpGameGood_m (R A C B L z E T P) in M :=
  ⟪∀ y ∈ R,VpGameOutput(C,B,L,z,E,T,P,y) → y ∈ A⟫
set_predicate VpPlayRange / vpPlayRange_m (w play P) in M :=
  ⟪∀ p,p ∈ P ↔ ∃ i ∈ w,rd_entry0_sat_l(i,p,play)⟫
set_predicate VpPlayGood / vpPlayGood_m (w R A C B L z E T play) in M :=
  ⟪∃ P,VpPlayRange(w,play,P) ∧ VpGameGood(R,A,C,B,L,z,E,T,P)⟫

include Z in
theorem vp_play_range_exists {w Q play : M.Domain}
    (pf : M.IsSetFunctionFromTo J play w Q) :
    ∃ P,VpPlayRange (M:=M) w play P := by
  obtain ⟨P,pr⟩ := ZF.exists_range_of_setFunction Z J pf.1 pf.2.1
  exact ⟨P,fun p=>(pr p).trans ⟨fun ⟨i,ip⟩=>⟨i,pf.input_mem_of_pairMember ip,ip⟩,
    fun ⟨i,iw,ip⟩=>⟨i,ip⟩⟩⟩

include Z in
theorem vp_play_good_range {w R A C B L z E T play P : M.Domain}
    (pr : VpPlayRange (M:=M) w play P) :
    VpPlayGood (M:=M) w R A C B L z E T play ↔ VpGameGood (M:=M) R A C B L z E T P := by
  exact ⟨fun ⟨D,dr,good⟩=> (Z.1.eq_of_same_members D P (fun p=>(dr p).trans (pr p).symm)) ▸ good,
    fun h=>⟨P,pr,h⟩⟩
#print axioms vp_play_good_range
end UltimateL.RouteCol
