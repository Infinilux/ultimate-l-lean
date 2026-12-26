import UBOrdHighHom
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
/-- Actual pullback along the branch clock, intersected with the
genuine legal next section. This is the measure-one propagation
used by the projected open-player response. -/
theorem ordinal_coherent_clock_step {p N n m U V D X Y C E : M.Domain}
    (coherent : Td_coherent_tower_d p N)
    (nu : Rd_entry_d n U N) (mv : Rd_entry_d m V N)
    (nm : M.MemberSubset n m)
    (old : Rq_words_d n p X) (new : Rq_words_d m p Y)
    (ultraU : Maximal_d (ℳ:=M) X U) (ultraV : Maximal_d (ℳ:=M) Y V)
    (du : M.mem D U) (cv : M.mem C V)
    (eY : M.MemberSubset E Y)
    (law : ∀ y, M.mem y C → (∃ r, M.mem r D ∧ M.MemberSubset r y) → M.mem y E) :
    M.mem E V := by
  obtain ⟨X',Y',wordsX,wordsY,lift⟩ := coherent n m U V nu mv nm
  have rX : X'=X := Z.1.eq_of_same_members X' X fun x=>(wordsX x).trans (old x).symm
  have rY : Y'=Y := Z.1.eq_of_same_members Y' Y fun x=>(wordsY x).trans (new x).symm
  subst X'
  subst Y'
  obtain ⟨A,read,av⟩ := lift D (fun q qd=>ultraU.1.1 D du q qd)
  obtain ⟨B,bv,bc,ba⟩ := ultraV.1.2.2.2 C A cv (av.mp du)
  exact ultraV.1.2.2.1 B E bv (fun y yb=>law y (bc y yb) ((read y).mp (ba y yb)).2) eY

#print axioms ordinal_coherent_clock_step
end UltimateL.HODSeat.UBScaleSource
