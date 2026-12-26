import UltimateL_WoodinGHBinding

/-! Remaining propositional operations. -/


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

variable {other : M.Domain → M.Domain → Prop}

include real ad dc th index ox cover in
theorem gh_compute_imp (a : GhComputes Z w θ I X test) (b : GhComputes Z w θ I X other) :
    GhComputes Z w θ I X (fun F x => test F x → other F x) := by
  have bad := gh_compute_and Z real ad dc th index ox cover a (gh_negate Z real ad dc th index ox cover b)
  apply gh_compute_congr Z (gh_negate Z real ad dc th index ox cover bad)
  exact fun _ _ _ _ => ⟨fun h k => Classical.byContradiction fun l => h ⟨k,l⟩,
    fun h ⟨k,l⟩ => l (h k)⟩

include real ad dc th index ox cover in
theorem gh_compute_or (a : GhComputes Z w θ I X test) (b : GhComputes Z w θ I X other) :
    GhComputes Z w θ I X (fun F x => test F x ∨ other F x) := by
  have imp := gh_compute_imp Z real ad dc th index ox cover (gh_negate Z real ad dc th index ox cover a) b
  apply gh_compute_congr Z imp
  intro F _ x _
  exact ⟨fun h => (Classical.em (test F x)).elim Or.inl (fun k => Or.inr (h k)),
    fun h k => h.elim (fun e => (k e).elim) id⟩

include real ad dc th index ox cover in
theorem gh_compute_iff (a : GhComputes Z w θ I X test) (b : GhComputes Z w θ I X other) :
    GhComputes Z w θ I X (fun F x => test F x ↔ other F x) := by
  apply gh_compute_congr Z (gh_compute_and Z real ad dc th index ox cover
    (gh_compute_imp Z real ad dc th index ox cover a b)
    (gh_compute_imp Z real ad dc th index ox cover b a))
  exact fun _ _ _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

#print axioms gh_compute_imp
#print axioms gh_compute_or
#print axioms gh_compute_iff
end UltimateL.Intro.RankMarker
