import UltimateL_WoodinGHPointBoolean

/-! Closure under real universal quantification and finite truth functions. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)

include real ad dc th in
theorem gh_pc_imp (a : GhPointclass Z w R θ h) (b : GhPointclass Z w R θ k) :
    GhPointclass Z w R θ (fun x => h x → k x) := by
  apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_and Z real ad dc th a
    (gh_pc_not Z real ad dc th b)))
  exact fun _ _ => ⟨fun no p => Classical.byContradiction fun q => no ⟨p,q⟩,
    fun m pair => pair.2 (m pair.1)⟩

include real ad dc th in
theorem gh_pc_iff (a : GhPointclass Z w R θ h) (b : GhPointclass Z w R θ k) :
    GhPointclass Z w R θ (fun x => h x ↔ k x) := by
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th (gh_pc_imp Z real ad dc th a b)
    (gh_pc_imp Z real ad dc th b a))
  exact fun _ _ => ⟨fun p => ⟨p.1,p.2⟩,fun p => ⟨p.mp,p.mpr⟩⟩

include real ad dc th in
theorem gh_pc_or (a : GhPointclass Z w R θ h) (b : GhPointclass Z w R θ k) :
    GhPointclass Z w R θ (fun x => h x ∨ k x) := by
  apply gh_pc_congr Z (gh_pc_imp Z real ad dc th (gh_pc_not Z real ad dc th a) b)
  intro x _
  exact ⟨fun p => (Classical.em (h x)).elim Or.inl (fun n => Or.inr (p n)),fun p q => p.resolve_left q⟩

include real ad dc th in
theorem gh_pc_true (a : GhPointclass Z w R θ h) : GhPointclass Z w R θ (fun _ => True) :=
  gh_pc_congr Z (gh_pc_imp Z real ad dc th a a) fun _ _ => ⟨fun _ => trivial,fun _ => id⟩

include real ad dc th in
theorem gh_pc_all {body : M.Domain → M.Domain → Prop}
    (coord : GhCoordinates (M := M) w l r)
    (yes : GhPointclass Z w R θ (fun x => body (l x) (r x))) :
    GhPointclass Z w R θ (fun x => ∀ y, M.mem y R → body x y) := by
  have no := gh_pc_ex Z real ad dc th coord (body := fun x y => ¬ body x y)
    (gh_pc_not Z real ad dc th yes)
  apply gh_pc_congr Z (gh_pc_not Z real ad dc th no)
  exact fun _ _ => ⟨fun m y yr => Classical.byContradiction fun n => m ⟨y,yr,n⟩,
    fun m ⟨y,yr,n⟩ => n (m y yr)⟩

#print axioms gh_pc_imp
#print axioms gh_pc_iff
#print axioms gh_pc_or
#print axioms gh_pc_true
#print axioms gh_pc_all
end UltimateL.Intro.RankMarker
