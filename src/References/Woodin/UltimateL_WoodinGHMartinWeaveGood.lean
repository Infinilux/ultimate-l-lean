import UltimateL_WoodinGHMartinActualLanes
import UltimateL_WoodinGHMartinMergeGood

/-! The positive outcome of the actual two-lane Martin game:
the response code is a genuine amalgam, and both original norm
vectors are dominated on the stated finite ballot prefix. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1600000 in
theorem gh_ms_actual_weave_good
    {w R I e E X Y N A B δ K₀ FR V F o o' z f g L H D U σ n u v t x b y : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w)
    (data : GhMSActualRoutes Z w R I e n D U V F o o' z f g L H A B)
    (weave : GhMSWeave (M:=M) w A B u v t)
    (px : GhMSPlayAt Z w R n σ u x) (pb : GhMSPlayAt Z w R n σ v b)
    (py : GhMSPlayAt Z w R n σ t y)
    (good : ∀ c, M.mem c K₀ ↔ M.mem c R ∧ GhMSGood (M:=M) w R e E c)
    (ord : M.IsOrdinal δ) (fr : M.IsSetFunctionFromTo J FR X δ)
    (norms : ∀ d W, Rd_entry_d d W N → M.IsSetFunction J W)
    (unique : ∀ d W W', Rd_entry_d d W N → Rd_entry_d d W' N → W = W')
    (scores : ∀ c h i a, Rd_entry_d c h Y →
      (Rd_entry_d i a h ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X FR c i a))
    (rank : ∀ P Q a b, Rd_entry_d P a FR → Rd_entry_d Q b FR →
      (GhMSCompare Z w R P Q ↔ a = b ∨ M.mem a b)) :
    M.mem y K₀ → M.mem x K₀ ∧ M.mem b K₀ ∧
      ∀ p q r, Rd_entry_d x p Y → Rd_entry_d b q Y → Rd_entry_d y r Y →
        GhMSVectorLE (M:=M) n p r ∧ GhMSVectorLE (M:=M) n q r := by
  intro gy
  let hw := real.1
  have yf := fn0_of_function_l K ((real.2 y).mp py.1)
  obtain ⟨left,right⟩ := gh_ms_actual_weave_eval Z real nw idx enum data weave px pb py
  have good' := ((good y).mp gy).2
  refine ⟨(good x).mpr ⟨px.1,gh_ms_good_from_embedding Z real idx enum.1.1 data.left.1 yf left good'⟩,
    (good b).mpr ⟨pb.1,gh_ms_good_from_embedding Z real idx enum.1.1 data.right.1 yf right good'⟩,?_⟩
  have one {c j h r tag : M.Domain} (ff : M.IsSetFunctionFromTo J j R R)
      (route : ∀ p q, Rd_entry_d p q j → GhMartinTransport (M:=M) w D F tag p q)
      (embed : ∀ p q a a', Rd_entry_d p q j → M.mem a R → M.mem a' R →
        GhMSEval (M:=M) w e c p a → GhMSEval (M:=M) w e y q a' → a=a')
      (ch : Rd_entry_d c h Y) (yr : Rd_entry_d y r Y) : GhMSVectorLE (M:=M) n h r := by
    have realf {p} (pr : M.mem p R) := fn0_of_function_l K ((real.2 p).mp pr)
    apply gh_ms_common_scores_embed Z real enum ord fr norms unique scores rank ff ?_ ?_ embed ch yr
    · intro i iw p q p' q' pq pq' near
      exact gh_martin_route_lipschitz Z hw data.tab data.rows iw (realf (ff.input_mem_of_pairMember pq))
        (realf (ff.input_mem_of_pairMember pq')) near (route p q pq) (route p' q' pq')
    · intro i s in' si p q pq sp
      have sI := enum.1.1.input_mem_of_pairMember si
      obtain ⟨d,dw,sf⟩ := (idx s).mp sI
      have sD := (data.domain s).mpr ⟨sI,i,in',si⟩
      exact gh_martin_fixes_neighbourhood Z hw (realf (ff.input_mem_of_pairMember pq))
        (realf (ff.output_mem_of_pairMember pq)) data.closed dw (fn0_of_function_l K sf) sD sp (route p q pq)
  intro p q r xp bq yr
  exact ⟨one data.left.1 data.left_route left xp yr,one data.right.1 data.right_route right bq yr⟩

#print axioms gh_ms_actual_weave_good
end UltimateL.Intro.RankMarker
