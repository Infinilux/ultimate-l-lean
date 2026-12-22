import UltimateL_WoodinGHSplitNames

/-! Quantifying over a set by a surjective family of names.
A real quantifier uses the identity family. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}

variable {C : M.Domain} {f g t : M.Domain → M.Domain}
    (bot : GhComputes Z w θ I X (fun _ _ => False))

variable {p' q' : M.Domain → M.Domain} (coords : GhCoordinates (M := M) w p' q')
    {body : M.Domain → M.Domain → M.Domain → Prop}

include real ad dc th index ox cover coords in
theorem gh_bind_exists (all : ∀ x, Fn0_d w w x → ∀ a, M.mem a (g x) →
      ∃ y, Fn0_d w w y ∧ t y = a)
    (op : GhComputes Z w θ I X (fun F z =>
      M.mem (t (q' z)) (g (p' z)) ∧ body F (p' z) (t (q' z)))) :
    GhComputes Z w θ I X (fun F x => ∃ a, M.mem a (g x) ∧ body F x a) := by
  obtain ⟨B,ob,rd⟩ := gh_inverse_guard Z real index coords.1
  apply gh_compute_congr Z (gh_existential Z real ad dc th index ox cover ob op)
  intro F _ x xf
  constructor
  · rintro ⟨z,zf,h,mem,k⟩
    have eq := (rd x z xf zf).mp h
    rw [eq]
    exact ⟨_,mem,k⟩
  · rintro ⟨a,mem,k⟩
    obtain ⟨y,yf,rfl⟩ := all x xf a mem
    obtain ⟨z,zf,pz,qz⟩ := coords.2.2 x y xf yf
    refine ⟨z,zf,(rd x z xf zf).mpr pz.symm,?_⟩
    rw [pz,qz]
    exact ⟨mem,k⟩

include real ad dc th index ox cover coords bot in
theorem gh_bounded_ex (labels : GhLabels (M := M) w C t)
    (b : GhName (M := M) w C g)
    (op : GhComputes Z w θ I X (fun F z => body F (p' z) (t (q' z)))) :
    GhComputes Z w θ I X (fun F x => ∃ a, M.mem a (g x) ∧ body F x a) := by
  have mem := gh_compute_member Z real ad dc th index ox cover bot labels
    (gh_name_comp Z real labels.1 coords.2.1) (gh_name_comp Z real b coords.1)
  exact gh_bind_exists Z real ad dc th index ox cover coords (t := t) (body := body)
    (fun x xf a h => labels.2.2 a (b.2.2 x xf a h))
    (gh_compute_and Z real ad dc th index ox cover mem op)

include real ad dc th index ox cover coords bot in
theorem gh_bounded_all (labels : GhLabels (M := M) w C t)
    (b : GhName (M := M) w C g)
    (op : GhComputes Z w θ I X (fun F z => body F (p' z) (t (q' z)))) :
    GhComputes Z w θ I X (fun F x => ∀ a, M.mem a (g x) → body F x a) := by
  have neg := gh_bounded_ex Z real ad dc th index ox cover bot coords
    (body := fun F x a => ¬ body F x a) labels b (gh_negate Z real ad dc th index ox cover op)
  apply gh_compute_congr Z (gh_negate Z real ad dc th index ox cover neg)
  intro F _ x _
  exact ⟨fun h a ha => Classical.byContradiction fun k => h ⟨a,ha,k⟩,
    fun h ⟨a,ha,k⟩ => k (h a ha)⟩

include real ad dc th index ox cover coords in
theorem gh_real_ex (op : GhComputes Z w θ I X (fun F z => body F (p' z) (q' z))) :
    GhComputes Z w θ I X (fun F x => ∃ a, M.mem a R ∧ body F x a) := by
  obtain ⟨B,ob,rd⟩ := gh_inverse_guard Z real index coords.1
  apply gh_compute_congr Z (gh_existential Z real ad dc th index ox cover ob op)
  intro F _ x xf
  constructor
  · rintro ⟨z,zf,h,k⟩
    rw [(rd x z xf zf).mp h]
    exact ⟨_,(real.2 _).mpr (fn0_function_l K (coords.2.1.2.2 z zf)),k⟩
  · rintro ⟨a,ar,k⟩
    obtain ⟨z,zf,pz,qz⟩ := coords.2.2 x a xf (fn0_of_function_l K ((real.2 a).mp ar))
    refine ⟨z,zf,(rd x z xf zf).mpr pz.symm,?_⟩
    rw [pz,qz]
    exact k

include real ad dc th index ox cover coords in
theorem gh_real_all (op : GhComputes Z w θ I X (fun F z => body F (p' z) (q' z))) :
    GhComputes Z w θ I X (fun F x => ∀ a, M.mem a R → body F x a) := by
  have neg := gh_real_ex Z real ad dc th index ox cover coords
    (body := fun F x a => ¬ body F x a) (gh_negate Z real ad dc th index ox cover op)
  apply gh_compute_congr Z (gh_negate Z real ad dc th index ox cover neg)
  intro F _ x _
  exact ⟨fun h a ha => Classical.byContradiction fun k => h ⟨a,ha,k⟩,
    fun h ⟨a,ha,k⟩ => k (h a ha)⟩

#print axioms gh_bind_exists
#print axioms gh_bounded_ex
#print axioms gh_bounded_all
#print axioms gh_real_ex
#print axioms gh_real_all
end UltimateL.Intro.RankMarker
