import UltimateL_WoodinGHRankChart

/-! A rank is read using two negative strict comparisons, with no choice of representatives. -/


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

include Z ord rank in
theorem gh_test_equal_rank (xr : M.mem x R) (yr : M.mem y R) (xi : Rd_entry_d x i F) :
    (¬ GhRankLt (M := M) η F y x ∧ ¬ GhRankLt (M := M) η F x y) ↔ Rd_entry_d y i F := by
  obtain ⟨k,kt,xk⟩ := rank.2.2 x xr
  obtain rfl := rank.1.2 _ _ _ xi xk
  obtain ⟨j,jt,yj⟩ := rank.2.2 y yr
  constructor
  · rintro ⟨left,right⟩
    rcases KP.ordinal_trichotomy_l K (ord.mem kt) (ord.mem jt) with rfl|ij|ji
    · exact yj
    · exact (right ⟨_,kt,xi,_,jt,yj,ij⟩).elim
    exact (left ⟨_,jt,yj,_,kt,xi,ji⟩).elim
  · intro yi
    constructor
    · rintro ⟨u,_,yu,v,_,xv,uv⟩
      obtain rfl := rank.1.2 _ _ _ yi yu
      obtain rfl := rank.1.2 _ _ _ xi xv
      exact KP.mem_irrefl_d K _ uv
    · rintro ⟨u,_,xu,v,_,yv,uv⟩
      obtain rfl := rank.1.2 _ _ _ xi xu
      obtain rfl := rank.1.2 _ _ _ yi yv
      exact KP.mem_irrefl_d K _ uv

include real ad dc th coord spl ord lifted binary cmpG in
set_option maxHeartbeats 1600000 in
theorem gh_pc_marked_row (a : M.Domain) :
    ∃ Y, GhPresented Z w R θ Y ∧
      ∀ t, M.mem t R → ∀ p x, M.mem x R → GhSplit Z w t p x →
        ∀ i, Rd_entry_d x i G → (M.mem t Y ↔ GhMarkedRow Z w R G U a p i) := by
  let ok t y := Rd_entry_d (l t) y U ∧
    (¬ GhRankLt (M := M) η G y (r t) ∧ ¬ GhRankLt (M := M) η G (r t) y) ∧ r y = a
  have pc : GhPointclass Z w R θ (fun t => ∃ y, M.mem y R ∧ ok t y) := by
    have rl := gh_real_comp Z real coord.2.1 coord.1
    have yes := gh_pc_true Z real ad dc th (binary coord.1 coord.2.1)
    refine gh_pc_ex Z real ad dc th coord (body := ok) ?_
    exact gh_pc_and Z real ad dc th (binary (gh_real_comp Z real coord.1 coord.1) coord.2.1)
      (gh_pc_and Z real ad dc th
        (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (cmpG coord.2.1 rl))
          (gh_pc_not Z real ad dc th (cmpG rl coord.2.1)))
        (gh_pc_const Z real ad dc th yes (gh_real_comp Z real coord.2.1 coord.2.1) a))
  obtain ⟨Y,pres,test⟩ := pc
  refine ⟨Y,pres,?_⟩
  intro t tr p x xr pair i xi
  have tf := fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl t tf) pair
  refine (test t tf).trans (exists_congr fun y => and_congr_right fun yr => ?_)
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  refine and_congr_right fun _ => and_congr (gh_test_equal_rank Z ord lifted.1 xr yr xi) ?_
  constructor
  · intro val
    exact ⟨_,(real.2 _).mpr (fn0_function_l K (coord.1.2.2 y yf)),val ▸ spl y yf⟩
  · rintro ⟨u,_,eq⟩
    exact (gh_split_eq Z real.1 (spl y yf) eq).2

#print axioms gh_test_equal_rank
#print axioms gh_pc_marked_row
end UltimateL.Intro.RankMarker
