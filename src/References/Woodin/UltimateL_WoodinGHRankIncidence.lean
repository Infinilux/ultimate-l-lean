import UltimateL_WoodinGHRankRow
import UltimateL_WoodinGHIncidenceCover

/-! The marked rows give one homogeneous incidence set, simultaneously reading every column. -/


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

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable (bij : M.IsSetBijectionFromTo J H D η) (lifted : GhLiftedRank Z w R η F G)
    (binary : GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y U))
    (coverRows : ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i G) →
      GhCoverGoal (M := M) R η G U A)
    (ar : M.mem a R) (br : M.mem b R) (ne : a ≠ b)

variable (cmpG : GhBinaryTest Z w R θ (GhRankLt (M := M) η G))
    (chart : GhProgramChart Z w R D H G U a L)

include real ad dc th coord spl ord bij lifted binary cmpG chart in
set_option maxHeartbeats 1600000 in
theorem gh_rank_incidence :
    ∃ Y, GhIncidence Z w R D L Y ∧ GhPresented Z w R θ Y := by
  obtain ⟨Y,pres,test⟩ := gh_pc_marked_row Z real ad dc th coord spl ord lifted binary cmpG a
  have read x d i (xr : M.mem x R) (dd : M.mem d D) (xi : Rd_entry_d x i G)
      (di : Rd_entry_d d i H) : GhReadsColumn Z w R D L Y x d := by
    refine ⟨dd,?_⟩
    intro t tr p pr pair
    refine (test t tr p x xr pair i xi).trans ⟨?_,?_⟩
    · intro mark
      obtainₛ B,law := ⟪e ∈ D | ∃ j, rd_entry0_sat_l(e,j,H) ∧ GhMarkedRow(w,R,G,U,a,p,j)⟫
      exact ⟨B,(chart p B).mpr ⟨pr,law⟩,(law d).mpr ⟨dd,i,di,mark⟩⟩
    · rintro ⟨B,pb,db⟩
      obtain ⟨_,j,dj,mark⟩ := (((chart p B).mp pb).2 d).mp db
      obtain rfl := bij.1.1.1.2 _ _ _ di dj
      exact mark
  refine ⟨Y,⟨?_,?_⟩,pres⟩
  · intro x xr
    obtain ⟨i,it,xi⟩ := lifted.1.2.2 x xr
    obtain ⟨d,dd,di⟩ := bij.2 i it
    exact ⟨d,read x d i xr dd xi di⟩
  · intro d dd
    obtain ⟨i,it,di⟩ := bij.1.1.2.2 d dd
    obtain ⟨x,xr,xi⟩ := lifted.2.1 i it
    exact ⟨x,xr,read x d i xr dd xi di⟩

#print axioms gh_rank_incidence
end UltimateL.Intro.RankMarker
