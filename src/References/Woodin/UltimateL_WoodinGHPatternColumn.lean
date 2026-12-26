import UltimateL_WoodinGHVoteAttachSlices
import UltimateL_WoodinGHColumnGap
import UltimateL_WoodinGHPointHead
import UltimateL_WoodinGHSectionClosed

/-! A fixed word requires just one presented column, even when the sequence of columns has no presentation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable {α β : M.Domain → M.Domain} (coord : GhCoordinates (M := M) w α β)
    (np : Npair_d J w N) (zw : M.mem z w)
    (chart : GhPointwiseChart Z w R θ P D G)

include real ad dc th coord np zw chart in
set_option maxHeartbeats 2300000 in
theorem gh_pattern_column (dd : M.mem d D) :
    GhPointclass Z w R θ (fun x => GhRowPattern Z w R N G (α x) d (β x)) := by
  have top := gh_pc_universe Z real ad dc th
  have left := gh_real_comp Z real coord.1 coord.1
  have right := gh_real_comp Z real coord.2.1 coord.1
  have bit := gh_slice_bit Z real ad dc th np zw right coord.2.1 top
  have row := gh_pc_row Z real ad dc th np zw top
    (gh_real_comp Z real left coord.1) right coord.2.1
  have col := gh_pc_subst Z real ad dc th coord.2.1 (gh_word_column_pointclass Z real chart dd)
  have hit := gh_pc_ex Z real ad dc th coord (body := fun x v =>
    GhRowAt Z w N z (α (α x)) (β x) v ∧ GhContainsWord (M := M) G d v)
    (gh_pc_and Z real ad dc th row col)
  have all := gh_pc_all Z real ad dc th coord (body := fun x b =>
    GhBitAt Z w N z (β x) b ↔ ∃ v, M.mem v R ∧
      GhRowAt Z w N z (α x) b v ∧ GhContainsWord (M := M) G d v)
    (gh_pc_iff Z real ad dc th bit hit)
  apply gh_pc_congr Z all
  intro x _
  have eq b (bf : Fn0_d w w b) k (kw : M.mem k w) (bk : Rd_entry_d z k b) :
      (GhBitAt Z w N z (β x) b ↔ ∃ v, M.mem v R ∧
        GhRowAt Z w N z (α x) b v ∧ GhContainsWord (M := M) G d v) ↔
      (GhBit Z w N (β x) k ↔ GhRowHit Z w R N G (α x) k d) := by
    apply iff_congr
    · refine ⟨?_,fun h => ⟨k,kw,bk,h⟩⟩
      rintro ⟨i,_,bi,h⟩
      exact ((fn0_function_l K bf).1.2 z i k bi bk) ▸ h
    refine ⟨?_,fun ⟨v,vr,h,u⟩ => ⟨v,vr,⟨k,kw,bk,h⟩,u⟩⟩
    rintro ⟨v,vr,⟨i,_,bi,h⟩,u⟩
    obtain rfl := (fn0_function_l K bf).1.2 z k i bk bi
    exact ⟨v,vr,h,u⟩
  constructor
  · intro yes k kw
    obtain ⟨b,bf,atb⟩ := fn0_constant_l K (A := w) kw
    exact (eq b bf k kw ((atb z k).mpr ⟨zw,rfl⟩)).mp
      (yes b ((real.2 b).mpr (fn0_function_l K bf)))
  intro yes b br
  have bf := fn0_of_function_l K ((real.2 b).mp br)
  obtain ⟨k,kw,bk⟩ := bf.2.1 z zw
  exact (eq b bf k kw bk).mpr (yes k kw)

#print axioms gh_pattern_column
end UltimateL.Intro.RankMarker
