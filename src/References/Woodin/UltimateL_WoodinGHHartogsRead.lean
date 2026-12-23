import UltimateL_WoodinGHHartogsCharts

/-! Compute the order type of the two rows named by one real; bad
or out-of-range codes have the fixed default ordinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhHartogsRead / ghHartogsRead_m (w R A B p i) in M using Z, Z.1, J :=
  ⟪∃ x ∈ R, ∃ y ∈ R, GhSplit(w,p,x,y) ∧ ∃ D E, rd_entry0_sat_l(x,D,A) ∧ rd_entry0_sat_l(y,E,B) ∧
    Formula.satisfies_isSetCodedWellOrder_iff(E,D) ∧ Formula.satisfies_isWellOrderType_iff(E,D,i)⟫

set_option maxHeartbeats 1200000 in
theorem gh_bounded_hartogs_reader {w R A B X Y κ z : M.Domain} (real : Baire_d J w R)
    (a : M.IsSetFunctionFromTo J A R X) (b : M.IsSetFunctionFromTo J B R Y) (zk : M.mem z κ) :
    ∃ F, M.IsSetFunctionFromTo J F R κ ∧
      ∀ p i, M.mem p R → M.mem i κ → GhHartogsRead Z w R A B p i → Rd_entry_d p i F := by
  obtainₛ (point) F,fn,read := ⟪p ∈ R ↦ i ∈ κ |
    (i ∈ κ ∧ GhHartogsRead(w,R,A,B,p,i)) ∨ (i = z ∧ ¬ ∃ j ∈ κ, GhHartogsRead(w,R,A,B,p,j))⟫ using J
  case value =>
    intro p _
    by_cases hit : ∃ j, M.mem j κ ∧ GhHartogsRead Z w R A B p j
    · obtain ⟨i,ik,h⟩ := hit
      refine ⟨i,ik,.inl ⟨ik,h⟩,?_⟩
      rintro u (⟨_,g⟩|⟨_,no⟩)
      · obtain ⟨x,_,y,_,sp,D,E,xd,ye,wo,ty⟩ := h
        obtain ⟨s,_,t,_,sp',D',E',sd,te,_,ty'⟩ := g
        obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
        obtain rfl := a.1.2 _ _ _ xd sd
        obtain rfl := b.1.2 _ _ _ ye te
        obtain ⟨_,_,same⟩ := ZF.wellOrderType_existsUnique Z J wo
        exact (same i ty).trans (same u ty').symm
      · exact (no ⟨i,ik,h⟩).elim
    · exact ⟨z,zk,.inr ⟨rfl,hit⟩,fun u h => h.elim (fun yes => (hit ⟨u,yes⟩).elim) (fun no => no.1.symm)⟩
  exact ⟨F,fn,fun p i pr ik h => (read p i).mpr ⟨pr,.inl ⟨ik,h⟩⟩⟩

#print axioms gh_bounded_hartogs_reader
end UltimateL.Intro.RankMarker
