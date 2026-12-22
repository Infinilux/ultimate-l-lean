import UltimateL_SteelBoth
import UltimateL_SteelFullForced

/-! Combine the two independent reverse-inclusion arguments.
The countable tower uses the remaining range-selection input; the full
tower is handled directly by the supercompact reflection proof. -/
namespace UltimateL.Sealing
universe u

theorem steel_of_selection (sel : CountableTowerTreeSelection.{u}) : WFSteel.{u} := by
  constructor
  · intro c wf s a R Γ real good
    exact countable_steel_of_selection sel c wf s a R Γ real good
  · exact full_reverse_wf

#print axioms steel_of_selection
end UltimateL.Sealing
