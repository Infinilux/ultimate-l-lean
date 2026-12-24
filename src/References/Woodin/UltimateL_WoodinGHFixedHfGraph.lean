import UltimateL_WoodinGHFixedHfBasis
import UltimateL_WoodinGHDecoderTask

/-!
The low-height case of the fixed test is read directly from a successful
graph and a decoded ordinal program on its collapse. No independent seed,
readiness, choice of Jensen level, or descriptive bound on the old graph
is an input. The final alternative identifies exactly what this argument
does not decide, without assuming that every real has a low code.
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

variable {θ f g P : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g) (xr : M.mem x R)

include real ad dc th idx xr in
theorem gh_hf_unmarked_scs (test : GhGraphTest Z w R f g x E P decode)
    (collapse : Wc_map_d R P Y F) (hit : GhFixedHit (M:=M) Y q x)
    (height : GhHfHeight Z w q) :
    ∃ G, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G := by
  obtain ⟨_,_,L,H,A,S,wf,_,_,seed,_,sy,ready⟩ :=
    gh_code_of_graph_test_dc Z real dc idx decode_closed test
  obtain rfl : L = Y := Wc_map_d.unique_l Z wf collapse
  obtain ⟨G,_,_,_,_,_,_,goal,scs,_⟩ :=
    gh_hf_fixed_empty_generator Z real ad dc th idx xr seed wf.transitive sy ready hit height
  exact ⟨G,goal,scs⟩

include real ad dc th idx xr in
theorem gh_hf_fixed_graph_scs (er : M.MemberSubset E R)
    (yes : GhFixedGoal (M:=M) x f g E R)
    (collapse : Wc_map_d R P Y F)
    (read : ∀ a d, Rd_entry_d a d P ↔ M.mem a R ∧ M.mem d R ∧
      ∃ c, GhCodePair w f g a d c ∧ M.mem c E)
    (hit : GhFixedHit (M:=M) Y q x) (height : GhHfHeight Z w q) :
    ∃ G, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G := by
  obtain ⟨Q,test,_⟩ := (gh_trace_real_truth_dc Z real dc idx er xr decode decode_closed).mp yes
  have other : Wc_map_d R Q Y F := by
    refine ⟨collapse.transitive,collapse.function,collapse.onto,?_⟩
    intro a ar v vy av u uy
    apply (collapse.equation a ar v vy av u uy).trans
    exact exists_congr fun d => and_congr_right fun _ =>
      and_congr ((read d a).trans (test.2.1 d a).symm) Iff.rfl
  exact gh_hf_unmarked_scs Z real ad dc th idx xr test other hit height

include real ad dc th idx xr in
set_option maxHeartbeats 2200000 in
theorem gh_fixed_graph_scs_or_high (er : M.MemberSubset E R)
    (yes : GhFixedGoal (M:=M) x f g E R) :
    (∃ G, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G) ∨
    ∃ P Y F, Wc_map_d R P Y F ∧
      (∀ a d, Rd_entry_d a d P ↔ M.mem a R ∧ M.mem d R ∧
        ∃ c, GhCodePair w f g a d c ∧ M.mem c E) ∧
      (∃ q, GhFixedHit (M:=M) Y q x) ∧
      ∀ q, GhFixedHit (M:=M) Y q x →
        ¬ GhHfHeight Z w q ∧
        (∃ α X D, GhCutFrame Z Y w q x α X D) ∧
        ∀ α X D, GhCutFrame Z Y w q x α X D →
          M.mem w α ∧ (∃ β, M.mem w β ∧ M.mem β α) ∧
            ∀ H, M.MemberSubset H R → M.mem H Y → M.mem H X := by
  obtain ⟨P,Y,F,A,S,wf,read,_,_,_,seed,⟨sy,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed).mp yes
  have ty := wf.transitive
  obtain ⟨b,lim,lev,_,_⟩ := gh_ready_limit Z ty sy ready
  have wb := gh_native_ready_above_omega Z real seed lev ty sy ready
  have wy := ja_ordinal_subset_l P₀ seed.transitive lev.1 lev.2 w wb
  have ry := plain_jensen_limit_rud Z lim lev
  by_cases low : ∃ q, GhFixedHit (M:=M) Y q x ∧ GhHfHeight Z w q
  · obtain ⟨q,hit,height⟩ := low
    exact .inl (gh_hf_fixed_graph_scs Z real ad dc th idx xr er yes wf read hit height)
  refine .inr ⟨P,Y,F,wf,read,(gh_fixed_hit_exists Z ty ry real.1 wy).mp root,?_⟩
  intro q hit
  have notLow : ¬ GhHfHeight Z w q := fun h => low ⟨q,hit,h⟩
  refine ⟨notLow,(gh_cut_frames Z ty ry real.1 wy).mp hit,?_⟩
  intro α X D frame
  have ns : ¬ M.SuccessorOf α w := fun suc => notLow ((gh_hf_height Z frame).mpr suc)
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_,_,_,_,_,loc,_⟩ := frame
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xx,_⟩ := loc
  have wa := gh_real_rank_above_omega Z real ty ry xy rank xr xx
  have oa := rank.ordinal_l xy
  have above : ∃ β, M.mem w β ∧ M.mem β α := by
    apply Classical.byContradiction
    intro no
    apply ns
    intro i
    constructor
    · intro ia
      rcases KP.ordinal_trichotomy_l K (oa.mem ia) (real.1.isOrdinal K) with eq|iw|wi
      · exact .inr (eq ▸ fun _ => Iff.rfl)
      · exact .inl iw
      exact (no ⟨i,wi,ia⟩).elim
    rintro (iw|eq)
    · exact oa.transitive w wa i iw
    exact (Z.1.eq_of_same_members i w eq) ▸ wa
  refine ⟨wa,above,?_⟩
  obtain ⟨β,wb,ba⟩ := above
  exact fun H hr hy => gh_real_sets_above_omega_successor Z real ty ry xy rank hr hy wb ba

#print axioms gh_hf_unmarked_scs
#print axioms gh_hf_fixed_graph_scs
#print axioms gh_fixed_graph_scs_or_high
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
