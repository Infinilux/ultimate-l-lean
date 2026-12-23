import UltimateL_WoodinGHPointDigits

/-! The edge and initial-vertex tests of the internal path remain in the homogeneous pointclass. -/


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
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {δ₀ : M.Domain → M.Domain} (out : ∀ x, Fn0_d w w x → Rd_entry_d z (δ₀ x) x)

variable (base : GhBinaryTest Z w R θ (fun u v => Rd_entry_d u v D))
    (edge : GhBinaryTest Z w R θ (fun u v => Rd_entry_d u v E))

include real ad dc th np zw coord top base in
theorem gh_pc_base (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    GhPointclass Z w R θ (fun x => GhRunBase Z w R N D z (α x) (β x)) := by
  refine gh_pc_ex Z real ad dc th coord (body := fun x v =>
    GhUnpack Z w N (α x) z v ∧ Rd_entry_d v (β x) D) ?_
  exact gh_pc_and Z real ad dc th
    (gh_pc_start Z real ad dc th np zw top (gh_real_comp Z real na coord.1) coord.2.1)
    (base coord.2.1 (gh_real_comp Z real nb coord.1))

include real ad dc th np zw coord top out edge in
set_option maxHeartbeats 1700000 in
theorem gh_pc_adjacent (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) :
    GhPointclass Z w R θ (fun x => ∃ u, M.mem u R ∧ ∃ v, M.mem v R ∧
      GhUnpack Z w N (α x) (δ₀ (β x)) u ∧ GhUnpack Z w N (α x) (δ₀ (γ x)) v ∧
      Rd_entry_d u v E) := by
  let step x u v := GhUnpack Z w N (α x) (δ₀ (β x)) u ∧ GhUnpack Z w N (α x) (δ₀ (γ x)) v ∧
    Rd_entry_d u v E
  refine gh_pc_ex Z real ad dc th coord (body := fun x u => ∃ v, M.mem v R ∧ step x u v) ?_
  refine gh_pc_ex Z real ad dc th coord (body := fun t v => step (l t) (r t) v) ?_
  have ll := gh_real_comp Z real coord.1 coord.1
  have rl := gh_real_comp Z real coord.2.1 coord.1
  have a := gh_real_comp Z real na ll
  exact gh_pc_and Z real ad dc th
    (gh_pc_lookup Z real ad dc th np zw top out a (gh_real_comp Z real nb ll) rl)
    (gh_pc_and Z real ad dc th
      (gh_pc_lookup Z real ad dc th np zw top out a (gh_real_comp Z real ng ll) coord.2.1)
      (edge rl coord.2.1))

include real ad dc th np zw coord top out edge in
theorem gh_pc_edge (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    GhPointclass Z w R θ (fun x => GhRunEdge Z w R N E (α x) (δ₀ (β x))) := by
  refine gh_pc_exists_nat Z real ad dc th zw coord out (body := fun x j =>
    M.SuccessorOf j (δ₀ (β x)) ∧ ∃ u, M.mem u R ∧ ∃ v, M.mem v R ∧
      GhUnpack Z w N (α x) j u ∧ GhUnpack Z w N (α x) (δ₀ (β x)) v ∧ Rd_entry_d u v E) ?_
  have b := gh_real_comp Z real nb coord.1
  exact gh_pc_and Z real ad dc th
    (gh_pc_successor Z real ad dc th zw top out coord.2.1 b)
    (gh_pc_adjacent Z real ad dc th np zw coord top out edge
      (gh_real_comp Z real na coord.1) coord.2.1 b)

#print axioms gh_pc_base
#print axioms gh_pc_adjacent
#print axioms gh_pc_edge
end UltimateL.Intro.RankMarker
