import UltimateL_RelativeTrace
import YesMetaZFC.Model.SetTheory.ProjectBounded
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project UltimateL.Sealing
universe u v
variable {M:Structure.{u}} {N:Structure.{v}}

/-- Recovery of the exact used full-surjective truth interface. -/
theorem vp_surj_full_truth (e:FullMap M N) (onto:Function.Surjective e.map)
    {n} (φ:Formula 1 n) (ρ:Env M n):
    Formula.satisfies ρ φ↔Formula.satisfies (image_env_l e.map ρ) φ :=
  formula_image_l e.map onto (fun _ _=>e.mem.symm) φ ρ
#print axioms vp_surj_full_truth
end UltimateL.HODSeat.RelativeDegree.Vopenka
