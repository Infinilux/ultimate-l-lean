import UltimateL_RelativeTrace

/-!
# Poveda §3.8: separating the remaining inputs

This is a conditional corollary. Neither the existence of a suitable
comparison diagram nor Woodin's separation consequence is postulated as
a global axiom. Both must be furnished for the specified model.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive LargeCardinal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM

/-- Named obligations for Section 3.8. The first clause is Definition 3.6(1);
the second requires Woodin's Remark 4.4 in the same real coding; the third
provides the countable tower and matching collapse of Section 3.7. -/
structure Inputs (CM : M.Models ZFC) (Ultimate : Prop)
    (Supercompact : M.Domain → Prop) : Prop where
  woodins : Ultimate → Wd_proper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM)))
  separation : Ultimate → ∀ w R Γ,
    Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R →
      Gamma (ZFC.models_zf_l CM) w R Γ → ¬ Trace R Γ
  comparison : ∀ δ, Supercompact δ →
    Wd_proper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) →
      ∀ w R Γ, Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R →
        Gamma (ZFC.models_zf_l CM) w R Γ → Nonempty (Comparison M w R Γ)

/-- Corollary 3.8 with all remaining obligations displayed in `Inputs`.
The real space and the collection of tree-UB sets are constructed in M. -/
theorem no_supercompact (Ultimate : Prop) (Supercompact : M.Domain → Prop)
    (h : Inputs CM Ultimate Supercompact) : Ultimate → ¬ ∃ δ, Supercompact δ := by
  rintro ult ⟨δ,sc⟩
  obtain ⟨w,R,Γ,real,good⟩ := ground_exists Z
  obtain ⟨c⟩ := h.comparison δ sc (h.woodins ult) w R Γ real good
  exact h.separation ult w R Γ real good (theorem37 Z real good c)

end UltimateL.Sealing

