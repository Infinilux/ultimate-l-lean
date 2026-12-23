import UltimateL_WoodinGHSignedExitUnion

/-! Fixing the native real formula makes the entire solution class
an internal set to which signed minimality actually applies. We do
not quantify over external Lean formulas inside the model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ I x f g X E : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)

include mn in
set_option maxHeartbeats 1200000 in
theorem gh_least_trace_degree (p : Rt_form_m 3) (er : M.MemberSubset E R)
    (pass : Rt_truth_d E R p (fun i => [x,f,g].get i)) :
    ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R p (fun i => [x,f,g].get i) ∧
      ∀ Y, M.MemberSubset Y R → Rt_truth_d Y R p (fun i => [x,f,g].get i) →
        GhSignedReducible Z R I D Y := by
  let q : Fin 3 → Term 5 := fun i => [.bound 2,.bound 3,.bound 4].get i
  have cl : (rt_lower_m p .newest (.bound 1) q).FreeClosed :=
    rt_lower_closed_l p .newest (.bound 1) q rfl rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  let φ : UnarySchema 4 := ⟨Definitional.ClosedFormula.of_open _ cl⟩
  let ρ : Env M 4 := ⟨fun i => [R,x,f,g].get i,fun _ => R⟩
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtain ⟨C,c⟩ := ZF.separation_exists_d Z φ ρ P
  have law Y : M.mem Y C ↔ M.MemberSubset Y R ∧ Rt_truth_d Y R p (fun i => [x,f,g].get i) := by
    have eq : (fun j => (q j).eval (ρ.push Y)) = fun j => [x,f,g].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    apply (c Y).trans
    apply and_congr (pow Y)
    simp only [φ,schema_eval,Definitional.ClosedFormula.erase_of_open]
    exact (rt_lower_sat_l Z.1 p (ρ.push Y) .newest (.bound 1) q).trans
      (Iff.of_eq (congrArg (Rt_truth_d Y R p) eq))
  obtain ⟨D,dd,least⟩ := mn C (fun Y h => ((law Y).mp h).1) ⟨E,(law E).mpr ⟨er,pass⟩⟩
  obtain ⟨dr,dy⟩ := (law D).mp dd
  exact ⟨D,dr,dy,fun Y yr yp => least Y ((law Y).mpr ⟨yr,yp⟩)⟩

include Z in
theorem gh_failed_union_witness (fail : ¬ GhUnionClosed Z w R θ κ) :
    ∃ U, M.MemberSubset U R ∧ GhExitUnion Z w R θ κ U ∧ ¬ GhPresented Z w R θ U := by
  apply Classical.byContradiction
  intro no
  apply fail
  intro W parts A un
  exact Classical.byContradiction fun miss =>
    no ⟨A,fun x h => ((un x).mp h).1,⟨W,parts,un⟩,miss⟩

include real ad dc th finite in
theorem gh_first_omission_signed_union (fail : ¬ GhUnionClosed Z w R θ κ)
    (xr : M.MemberSubset X R)
    (least : ∀ Y, M.MemberSubset Y R → ¬ GhPresented Z w R θ Y → GhSignedReducible Z R I X Y) :
    GhExitUnion Z w R θ κ X ∨
      ∃ D, (∀ x, M.mem x D ↔ M.mem x R ∧ ¬ M.mem x X) ∧ GhExitUnion Z w R θ κ D := by
  obtain ⟨U,ur,parts,miss⟩ := gh_failed_union_witness Z fail
  exact gh_exit_union_signed_pull Z real ad dc th finite parts xr (least U ur miss)

#print axioms gh_least_trace_degree
#print axioms gh_failed_union_witness
#print axioms gh_first_omission_signed_union
end UltimateL.Intro.RankMarker
