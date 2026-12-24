import UltimateL_WoodinGHFixedHfRegular
import UltimateL_WoodinGHVoteRootCoherence

/-!
At the first possible height for a real, use the empty generator and
an internally countable ready Jensen level, preserving the original
ordinal program and all three real parameters. No first failure of a
well-ordered union or inclusion of Jensen hierarchies is used.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}

variable {θ f g : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g) (xr : M.mem x R)

include real ad dc th idx xr in
set_option maxHeartbeats 2500000 in
theorem gh_hf_fixed_empty_generator (orig : Seed (M:=M) A R S)
    (ty : M.TransitiveSet Y) (sy : M.mem S Y) (ready : GhReadyAt (M:=M) S Y sy)
    (hit : GhFixedHit (M:=M) Y q x) (height : GhHfHeight Z w q) :
    ∃ G P V F B T b, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G ∧
      Wc_map_d R P V F ∧
      (∀ a d, Rd_entry_d a d P ↔ M.mem a R ∧ M.mem d R ∧
        ∃ c, GhCodePair w f g a d c ∧ M.mem c G) ∧
      (∀ a, ¬ M.mem a B) ∧ Seed (M:=M) B R T ∧ M.CardinalLessOrEqual J b w ∧
      Ja_d (M:=M) T b V ∧ (∃ st : M.mem T V, GhReadyAt (M:=M) T V st) ∧
      GhFixedHit (M:=M) V q x := by
  obtain ⟨a,la,src,_,_⟩ := gh_ready_limit Z ty sy ready
  have wa := gh_native_ready_above_omega Z real orig src ty sy ready
  have wy := ja_ordinal_subset_l P₀ orig.transitive src.1 src.2 w wa
  obtain ⟨α,X,E,frame⟩ :=
    (gh_cut_frames Z ty (plain_jensen_limit_rud Z la src) real.1 wy).mp hit
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  have wk : M.mem w κ := by
    obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z J w
    exact (hart.2 w (real.1.isOrdinal K)).mpr ⟨id,inj⟩
  have reg := gh_hf_omega_one_regular Z real.1 dc hart
  obtain ⟨B,empty⟩ := KP.exists_empty K
  have br : M.MemberSubset B R := fun i ib => (empty i ib).elim
  have pB := gh_presented_empty Z real ad dc th empty
  obtain ⟨T,seed⟩ := seed_exists Z B R
  obtain ⟨U,ju'⟩ := ja_value_exists_l T P₀ κ
  have ju : Ja_d (M:=M) T κ U := ⟨hart.1,ju'⟩
  obtain ⟨_,_,fixed⟩ := gh_hf_frame_any_cut Z real orig ty sy ready frame
    ((gh_hf_height Z frame).mp height) wk reg br seed ju
  obtain ⟨H,club,read⟩ := gh_club_fixed_hit Z real wk reg br seed ju fixed
  obtain ⟨b,bh,_⟩ := club.2 w wk
  have bk := club.1.1 b bh
  obtain ⟨V,jv⟩ := ja_value_exists_l T P₀ b
  have jt : Ja_d (M:=M) T b V := ⟨hart.1.mem bk,jv⟩
  obtain ⟨_,newReady,_,_,same,root⟩ := read b bh V jt
  have cnt := (hart.2 b jt.1).mp bk
  obtain ⟨G,P,F,pres,wf,rd,edge,lit⟩ :=
    gh_presented_all_countable_jensen_levels Z real ad dc th idx br seed pB jt cnt
  have scs := gh_two_suslin_of_presented Z real ad dc th pres
  exact ⟨G,P,V,F,B,T,b,
    gh_trace_of_native_decoder_data Z real dc idx xr scs.1 decode decode_closed
      ⟨P,V,F,B,T,wf,rd,edge,lit,br,seed,newReady,root⟩,
    scs,wf,rd,empty,seed,cnt,jt,newReady,same⟩

#print axioms gh_hf_fixed_empty_generator
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
