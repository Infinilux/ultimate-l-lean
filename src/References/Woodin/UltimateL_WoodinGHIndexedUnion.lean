import UltimateL_WoodinGHIndexedGap
import UltimateL_WoodinGHJensenBelowExit
import UltimateL_WoodinGHJumpRoot

/-! In a genuine indexed counterexample, any first-exit union
passing the fixed test collapses to a level *at or above* the exit.
All its real sets have presentations. The same seed's relative model,
in contrast, has an omitted solution and a real surjection onto κ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.Wadge

variable {w R θ I x f g κ W E : M.Domain}

set_option maxHeartbeats 2000000 in
theorem gh_indexed_union_gap (h : GhIndexedGap Z w R θ I x f g)
    (ko : M.IsOrdinal κ) (early : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M:=M) R W κ E)
    (yes : GhFixedGoal (M:=M) x f g E R) :
    ∃ B S β T, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
      M.MemberSubset κ β ∧ M.mem β θ ∧ Ja_d (M:=M) S β T ∧
      M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      GhNativeRootDecoder (M:=M) T x decode ∧
      (∀ D, M.MemberSubset D R → M.mem D T → GhPresented Z w R θ D) ∧
      GhSeedNormAt Z R S κ ∧
      ∃ Y, M.MemberSubset Y R ∧ La_d S Y ∧ ¬ M.mem Y T ∧ ¬ GhPresented Z w R θ Y ∧
        GhFixedGoal (M:=M) x f g Y R := by
  have er : M.MemberSubset E R := fun p hp => ((union p).mp hp).1
  obtain ⟨P,T,F,B,S,wf,rd,edge,anchors,br,seed,⟨st,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z h.real h.dc h.idx h.xr er decode decode_closed).mp yes
  have small D (dr : M.MemberSubset D R) (dt : M.mem D T) : GhPresented Z w R θ D := by
    apply Classical.byContradiction
    intro miss
    exact gh_ready_literal_diagonal Z h.real h.idx wf rd edge anchors seed st ready
      (gh_jump_union_inside Z h.real h.ad h.dc h.theta h.finite h.minimum ko early fail
        dr seed wf.transitive st ready miss dt parts union)
  have bt : M.mem B T := by
    obtain ⟨p,hp,tc⟩ := seed
    exact wf.transitive S st B (tc.1 p tc.2.1 B ((hp B).mpr (.inl rfl)))
  have bp := small B br bt
  obtain ⟨β,_,level,_,_⟩ := gh_ready_limit Z wf.transitive st ready
  have below := partial_level_below_theta Z h.theta seed.transitive level
    (partialRealCode_of_surjection Z (fun _ => id) (fn0_function_l K wf.function) wf.onto)
  have high : M.MemberSubset κ β := by
    rcases KP.ordinal_trichotomy_l K ko level.1 with rfl|lt|gt
    · exact fun _ => id
    · exact level.1.transitive.memberSubset lt
    exact (h.miss (gh_original_decoder_below_first_exit Z h.real h.ad h.dc h.theta h.idx
      ko early fail br seed bp h.xr gt level st ready root)).elim
  have named := (gh_named_root_iff_named_generator Z h.real h.theta seed h.xr decode decode_closed).mpr
    ⟨B,S,T,seed.contains_left Z,br,seed,wf.transitive,⟨st,ready⟩,root⟩
  obtain ⟨Y,yr,ys,y⟩ := (gh_named_original_root_iff_alternative_graph Z h.real h.dc
    h.theta br seed h.xr h.idx decode decode_closed).mp named
  have yp : ¬ GhPresented Z w R θ Y := fun p => h.miss ⟨decode,decode_closed,Y,y,p⟩
  obtain ⟨V,v⟩ := seed_exists Z Y R
  obtain ⟨G,gN,gf,go⟩ := gh_unpresented_seed_captures_exit Z h.real h.ad h.dc h.theta
    ko early fail yr v yp
  exact ⟨B,S,β,T,br,bp,seed,high,below,level,wf.transitive,⟨st,ready⟩,root,small,
    ⟨G,gh_real_seed_monotone_param Z seed ys v gN,gf,go⟩,
    Y,yr,ys,fun yt => yp (small Y yr yt),yp,y⟩

#print axioms gh_indexed_union_gap
end UltimateL.Intro.RankMarker
