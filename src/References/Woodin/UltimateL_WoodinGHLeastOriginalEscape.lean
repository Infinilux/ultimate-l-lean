import UltimateL_WoodinGHLeastOriginalModel
import UltimateL_WoodinGHOriginalExitMinimum
import UltimateL_WoodinGHIndexedTheta

/-! A least graph is detected by one escape from its own decoded layer.
In particular the escaping real set need not pass any decoder test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable (er : M.MemberSubset E R) (yes : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ H, M.MemberSubset H R → GhFixedGoal (M:=M) x f g H R →
      EitherReduces (M:=M) w R E H)
    (orig : GhOriginalSeed (M:=M) R x A S Y) (ey : ¬ M.mem E Y)

include real ad dc th finite idx xr er least orig ey in
theorem gh_least_graph_iff_escape {T : M.Domain} (t : Seed (M:=M) B R T) :
    La_d T E ↔ ∃ H, M.MemberSubset H R ∧ La_d T H ∧ ¬ M.mem H Y := by
  refine ⟨fun h => ⟨E,er,h,ey⟩,?_⟩
  rintro ⟨H,hr,ht,out⟩
  exact gh_least_graph_of_outside Z real ad dc th finite idx xr er least orig t hr ht out

include real ad dc th finite mn idx xr er yes least orig ey in
theorem gh_seed_od_iff_escape {T : M.Domain} (br : M.MemberSubset B R) (t : Seed (M:=M) B R T) :
    (∃ y : (relativeModel Z T).Domain, y.val=x ∧ Od_d (M:=relativeModel Z T) y) ↔
      ∃ H, M.MemberSubset H R ∧ La_d T H ∧ ¬ M.mem H Y :=
  (gh_least_graph_iff_seed_od Z real dc th finite mn idx xr er yes least br t).symm.trans
    (gh_least_graph_iff_escape Z real ad dc th finite idx xr er least orig ey t)

include real ad dc th finite idx xr er yes least orig in
theorem gh_decoder_of_closed_escape {T : M.Domain} (t : Seed (M:=M) B R T)
    (closed : ∀ C, M.MemberSubset C R → La_d T C → GhPresented Z w R θ C)
    (hr : M.MemberSubset H R) (ht : La_d T H) (out : ¬ M.mem H Y) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) :=
  ⟨decode,decode_closed,E,yes,closed E er
    (gh_least_graph_of_outside Z real ad dc th finite idx xr er least orig t hr ht out)⟩

include ok small bad in
set_option maxHeartbeats 1700000 in
theorem gh_small_seed_reals_captured (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ E A S Y, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      GhOriginalSeed (M:=M) R x A S Y ∧ La_d S E ∧ ¬ M.mem E Y ∧
      ∀ B T, M.MemberSubset B R → ∀ t : Seed (M:=M) B R T,
        ∀ δ : (relativeModel Z T).Domain,
        Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z t.transitive))) (t.real Z) δ →
        ¬ M.mem κ δ.val → ∀ H, M.MemberSubset H R → La_d T H → M.mem H Y := by
  obtain ⟨E,A,S,Y,_,er,yes,orig,_,_,_,_,_,min⟩ :=
    gh_least_original Z gap.real gap.ad gap.dc gap.idx gap.xr gap.finite gap.minimum gap.start
  have least := fun H hr h => (min H hr h).1
  have ey := (min E er yes).2
  have es := gh_least_graph_in_original_seed Z gap.real gap.dc gap.theta gap.finite
    gap.idx gap.xr er least orig
  refine ⟨E,A,S,Y,er,yes,orig,es,ey,?_⟩
  intro B T br t δ it bound H hr ht
  apply Classical.byContradiction
  intro out
  have od := (gh_seed_od_iff_escape Z gap.real gap.ad gap.dc gap.theta gap.finite
    gap.minimum gap.idx gap.xr er yes least orig ey br t).mpr ⟨H,hr,ht,out⟩
  exact bound (gh_indexed_seed_theta_above Z gap ok small bad br t od it)

#print axioms gh_least_graph_iff_escape
#print axioms gh_seed_od_iff_escape
#print axioms gh_decoder_of_closed_escape
#print axioms gh_small_seed_reals_captured
end UltimateL.Intro.RankMarker
