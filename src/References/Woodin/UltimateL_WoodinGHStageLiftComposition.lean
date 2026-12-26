import UltimateL_WoodinGHStarLifts
/-! Homogeneously presented name translations between any two stages in
the model's own ω, with no externally chosen sequence of translations. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g h C V S F G H L : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)


include real ad dc th idx in
theorem gh_stage_lift_comp (u : GhStageLift Z w R θ f g F G)
  (v : GhStageLift Z w R θ f g G H) : GhStageLift Z w R θ f g F H := by
  obtain ⟨B,bp,bt,br⟩ := u
  obtain ⟨C,cp,ct,cr⟩ := v
  let t p q := ∃ x, M.mem x R ∧ GhLiftCell (M:=M) w f g B p x ∧ GhLiftCell (M:=M) w f g C x q
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have bpc := @gh_presented_lift_cell_pc _ Z w R θ f g real ad dc th B bp
  have cpc := @gh_presented_lift_cell_pc _ Z w R θ f g real ad dc th C cp
  apply gh_stage_lift_from_test Z real ad dc th idx (test := t)
  · intro A Q na nq
    exact gh_pc_ex Z real ad dc th co (body := fun x k => GhLiftCell (M:=M) w f g B (A x) k ∧ GhLiftCell (M:=M) w f g C k (Q x))
      (gh_pc_and Z real ad dc th (bpc (gh_real_comp Z real na co.1) co.2.1)
        (cpc co.2.1 (gh_real_comp Z real nq co.1)))
  · intro a ar
    obtain ⟨x,xr,b⟩ := bt a ar
    obtain ⟨p,pr,c⟩ := ct x xr
    exact ⟨p,pr,x,xr,b,c⟩
  · rintro a q ar qr ⟨x,xr,b,c⟩ z
    exact (br a ar x xr b z).trans (cr x xr q qr c z)

include real ad dc th idx in
theorem gh_stage_lift_of_copy_tag {A B : M.Domain}
    (ff : M.IsSetFunctionFromTo J F R A) (hf : M.IsSetFunctionFromTo J H R B)
    (rt : ∃ h, M.mem h R ∧ ∀ p a z, M.mem p R → GhCodePair w f g p h a →
      Rd_entry_d p z F → Rd_entry_d a z H) : GhStageLift Z w R θ f g F H := by
  obtain ⟨h,hr,law⟩ := rt
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  apply gh_stage_lift_from_test Z real ad dc th idx (test := fun p a => GhCodePair w f g p h a)
  · intro A B na nb
    exact gh_pc_name_tag Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th) na nb f g h hr
  · intro p pr
    obtain ⟨a,cc⟩ := gh_codePair_exists Z real.1 idx (rf p pr) (rf h hr)
    exact ⟨a,(real.2 a).mpr (fn0_function_l K cc.1),cc⟩
  · intro p a pr _ cc z
    obtain ⟨y,_,py⟩ := ff.2.2 p pr
    exact ⟨law p a z pr cc,fun az => hf.1.2 a y z (law p a y pr cc py) az ▸ py⟩
#print axioms gh_stage_lift_comp
#print axioms gh_stage_lift_of_copy_tag
end UltimateL.Intro.RankMarker
