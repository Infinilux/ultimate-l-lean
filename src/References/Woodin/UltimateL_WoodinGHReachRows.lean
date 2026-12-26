import UltimateL_WoodinGHCoverGame

/-! Least reachability rows in a graph of real programs.
Only closure under a single predecessor is needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhAccepts / ghAccepts_m (R D E p y) in M :=
  ⟪∀ X, (∀ r ∈ R, rd_entry0_sat_l(r,y,D) → r ∈ X) →
    (∀ r ∈ R, ∀ q ∈ R, rd_entry0_sat_l(r,q,E) → q ∈ X → r ∈ X) → p ∈ X⟫

def GhProgramRows (R D E U : M.Domain) : Prop :=
  ∀ p y, M.mem p R → M.mem y R → (Rd_entry_d p y U ↔
    Rd_entry_d p y D ∨ ∃ q, M.mem q R ∧ Rd_entry_d p q E ∧ Rd_entry_d q y U)

include Z in
theorem gh_program_rows (R D E : M.Domain) :
    ∃ U, GhProgramRows (M := M) R D E U := by
  obtainₛ U,_ur,read := ⟪p,y ∈ R | GhAccepts(R,D,E,p,y)⟫ using J
  have introRow p y (pr : M.mem p R) (yr : M.mem y R)
      (h : Rd_entry_d p y D ∨ ∃ q, M.mem q R ∧ Rd_entry_d p q E ∧ Rd_entry_d q y U) :
      Rd_entry_d p y U := by
    refine (read p y).mpr ⟨pr,yr,fun X base prev => ?_⟩
    rcases h with py|⟨q,qr,pq,qy⟩
    · exact base p pr py
    · exact prev p pr q qr pq (((read q y).mp qy).2.2 X base prev)
  refine ⟨U,fun p y pr yr => ⟨?_,introRow p y pr yr⟩⟩
  intro py
  obtainₛ X,x := ⟪r ∈ R | rd_entry0_sat_l(r,y,D) ∨
    ∃ q ∈ R, rd_entry0_sat_l(r,q,E) ∧ rd_entry0_sat_l(q,y,U)⟫
  refine ((x p).mp (((read p y).mp py).2.2 X
    (fun r rr h => (x r).mpr ⟨rr,.inl h⟩) ?_)).2
  intro r rr q qr rq qx
  exact (x r).mpr ⟨rr,.inr ⟨q,qr,rq,introRow q y qr yr ((x q).mp qx).2⟩⟩

#print axioms gh_program_rows
end UltimateL.Intro.RankMarker
