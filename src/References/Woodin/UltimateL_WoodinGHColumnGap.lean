import UltimateL_WoodinGHSliceGuard
import UltimateL_WoodinGHSliceBit

/-! A single homogeneous test for omission of a column of a real-coded incidence matrix. -/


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
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded Pmax
variable {N z : M.Domain} (np : Npair_d J w N) (onp : Od_d N) (zw : M.mem z w)
    {l r s a b u : M.Domain → M.Domain}
    (sn : GhRealName (M := M) w s) (an : GhRealName (M := M) w a)
    (bn : GhRealName (M := M) w b) (coord : GhCoordinates (M := M) w l r)

def GhColumnGap (w R N z : M.Domain) (l r : M.Domain → M.Domain)
    (test : M.Domain → M.Domain → Prop) (F x : M.Domain) : Prop :=
  ∀ a, M.mem a R → ¬ ∀ b, M.mem b R →
    (GhBitAt Z w N z (r x) b ↔ ∃ y, Fn0_d w w y ∧
      (GhRowAt Z w N z (l x) b (l y) ∧ a = r y) ∧ test F y)

include real ad dc th np zw coord in
set_option maxHeartbeats 2000000 in
theorem gh_column_gap (op : GhPointclass Z w R θ (test F)) :
    GhPointclass Z w R θ (GhColumnGap Z w R N z l r test F) := by
  have ll := gh_real_comp Z real coord.1 coord.1
  have ls := gh_real_comp Z real coord.1 ll
  have rs := gh_real_comp Z real coord.2.1 ll
  have aa := gh_real_comp Z real coord.2.1 coord.1
  have bit := gh_slice_bit Z real ad dc th np zw rs coord.2.1 op
  have hit := gh_slice_guard Z real ad dc th np zw ls aa coord.2.1 coord op
  have same := gh_pc_iff Z real ad dc th bit hit
  let query (F x a b : M.Domain) := GhBitAt Z w N z (r x) b ↔ ∃ y, Fn0_d w w y ∧
    (GhRowAt Z w N z (l x) b (l y) ∧ a = r y) ∧ test F y
  have each := gh_pc_all Z real ad dc th coord
    (body := fun u b => query F (l u) (r u) b) same
  exact gh_pc_all Z real ad dc th coord
    (body := fun x a => ¬ ∀ b, M.mem b R → query F x a b)
    (gh_pc_not Z real ad dc th each)

#print axioms gh_column_gap
end UltimateL.Intro.RankMarker
