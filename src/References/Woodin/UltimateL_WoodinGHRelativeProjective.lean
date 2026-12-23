import UltimateL_WoodinGHProjectiveBase
import UltimateL_WoodinGHAnchorPresentation
/-! Every fixed real-template definition relative to an arbitrary
homogeneously presented predicate is presented. No OD presentation or
uniform table for the predicate is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1450000 in
theorem gh_relative_projective_pointclass {w R θ A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (pres : GhPresented Z w R θ A)
    {n} (φ : Rt_form_m n) (v : M.Domain → Fin n → M.Domain)
    (names : GhVariables (M := M) w v) :
    GhPointclass Z w R θ (fun x => Rt_truth_d A R φ (v x)) := by
  obtain ⟨e,empty,_⟩ := real.1.1.1
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  induction φ with
  | falsum => exact gh_projective_pointclass Z real ad dc th empty .falsum v names
  | equal a b => exact gh_projective_pointclass Z real ad dc th empty (.equal a b) v names
  | member a b => exact gh_projective_pointclass Z real ad dc th empty (.member a b) v names
  | holds a => exact gh_pc_subst Z real ad dc th (names a) (h := fun x => M.mem x A) ⟨A,pres,fun _ _ => Iff.rfl⟩
  | @bounded n ψ cl d =>
    apply gh_pc_congr Z (gh_projective_pointclass Z real ad dc th empty (.bounded ψ cl d) v names)
    exact fun x _ => Formula.closed_env_l ψ cl (ρ := ⟨v x,fun _ => e⟩) (η := ⟨v x,fun _ => A⟩) rfl
  | neg _ ih => exact gh_pc_not Z real ad dc th (ih v names)
  | conj _ _ ih jh => exact gh_pc_and Z real ad dc th (ih v names) (jh v names)
  | existsR ψ ih =>
    exact gh_pc_ex Z real ad dc th co (body := fun x y => Rt_truth_d A R ψ (Fin.cases y (v x)))
      (ih _ (gh_variables_push Z real co names))
  | forallR ψ ih =>
    exact gh_pc_all Z real ad dc th co (body := fun x y => Rt_truth_d A R ψ (Fin.cases y (v x)))
      (ih _ (gh_variables_push Z real co names))

#print axioms gh_relative_projective_pointclass
end UltimateL.Intro.RankMarker
