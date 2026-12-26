import UltimateL_WoodinGHReadyMeetUnion
import UltimateL_WoodinGHFirstOmission

/-! At any unpresented parameter B, every component of the union
is a direct continuous preimage of B. If the ordinary tree route has
not yet succeeded, the table for B supports all κ ranks of the exit.
The two closure hypotheses refer only to individual sets of the
selected level, and are kept separate from the global AD assumptions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhLevelCover (R T : M.Domain) : Prop :=
  ∀ η F C, M.IsOrdinal η → M.IsSetFunctionFromTo J F R η → M.IsSetSurjectiveOnto J F R η →
    M.mem C T → (∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y)) →
    ∃ V, M.mem V T ∧ ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) →
      GhCoverGoal (M:=M) R η F V A

def GhLevelTableAndCover (w R : M.Domain) : Prop :=
  ∀ B S T, M.MemberSubset B R → Seed (M:=M) B R S → M.TransitiveSet T →
    ∀ st : M.mem S T, GhReadyAt (M:=M) S T st →
    (∃ U C, M.mem U T ∧ M.mem C T ∧ GhReadyRealTable (M:=M) w R B U C) ∧ GhLevelCover Z R T

set_option maxHeartbeats 2200000 in
theorem gh_ready_union_of_missed_parameter {w R θ κ B S T W E I : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ) (no : ¬ GhAllTreeOriginalRoots Z w R θ κ)
    (br : M.MemberSubset B R) (seed : Seed (M:=M) B R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (miss : ¬ GhPresented Z w R θ B)
    (tables : ∃ U C, M.mem U T ∧ M.mem C T ∧ GhReadyRealTable (M:=M) w R B U C)
    (programs : GhLevelCover Z R T)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M:=M) R W κ E) :
    M.mem E T := by
  have semi := unary_wadge_semilinearity_of_ad Z real ad
  obtain ⟨inac,norm,above⟩ := (gh_exit_root_or_strict_cuts Z real ad dc th ko earlier fail).resolve_left no
  obtain ⟨A,ar,_,law⟩ := gh_first_omission Z real ad dc th finite mn br miss
  have cut X (xr : M.MemberSubset X R) : GhPresented Z w R θ X ↔ WadgeStrict (D:=M) w R X A :=
    (law X xr).trans ⟨gh_wadge_strict_of_not_reverse Z real finite semi xr ar,
      gh_not_reverse_of_wadge_strict Z real finite ar⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  obtain ⟨α,H,rw⟩ := ranked_wadge_of_internal_minima Z real semi pow
    (gh_wadge_minimal_of_degree_minimum Z real finite pow mn)
  obtain ⟨δ,da,ha⟩ := rw.2.2.1.2.1 A ((pow A).mpr ar)
  obtain ⟨χ,ca,hb⟩ := rw.2.2.1.2.1 B ((pow B).mpr br)
  have kd := gh_exit_degree_length Z inac.2.1 norm above cut rw ha
  have dχ : M.MemberSubset δ χ := by
    rcases rw.2.1.compare_eq_l Z.1 da ca with rfl|dc|cd
    · exact fun _ => id
    · exact (rw.2.1.mem ca).transitive.memberSubset dc
    · exact (miss ((cut B br).mpr ((rw.2.2.2.2 B ((pow B).mpr br) A ((pow A).mpr ar)
        χ ca δ da hb ha).mpr cd))).elim
  obtain ⟨U,C,ut,ct,tab⟩ := tables
  obtain ⟨η,F,ord,ce,ff,fo,cmp⟩ := gh_ready_real_rank Z rw hb tab
  have ke : M.MemberSubset κ η := fun i ik => ord.transitive _ ce i (dχ i (kd i ik))
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨G,gf,go,get⟩ := gh_ready_pair_norm Z real idx ff fo
  have rt : M.mem R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  obtain ⟨L,lt,cmp'⟩ := gh_ready_pair_comparison Z real idx lim seed.transitive lev rt ct cmp get
  obtain ⟨V,vt,cover⟩ := programs η G L ord gf go lt cmp'
  have codes j (jk : M.mem j κ) : ∃ b, M.mem b R ∧
      ∀ x, M.mem x R → (Rd_entry_d b x U ↔ Rd_entry_d j x W) := by
    obtainₛ D,d := ⟪x ∈ R | rd_entry0_sat_l(j,x,W)⟫
    have dr : M.MemberSubset D R := fun x h => ((d x).mp h).1
    have pre := parts j jk D d
    have less := gh_wadge_strict_of_not_reverse Z real finite semi dr br
      (fun red => miss (gh_presented_down Z real ad dc th finite pre red))
    obtain ⟨b,brr,h⟩ := tab.1 D dr (.inl less)
    exact ⟨b,brr,fun x xr => (h x xr).trans ((d x).trans (and_iff_right xr))⟩
  obtain ⟨s,sr,read⟩ := gh_ready_union_program Z real idx ke ⟨w,inac.1.2⟩ ff fo get cover codes union
  exact gh_ready_union_separation Z real idx lim seed.transitive lev rt ut vt sr read

#print axioms gh_ready_union_of_missed_parameter
end UltimateL.Intro.RankMarker
