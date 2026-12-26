import UltimateL_WoodinGHVaryingHits

/-! Apply the varying-parameter result directly on lower Ready
levels. This path needs no assignment support at the cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable {P L a t H r : M.Domain} (ultra : Maximal_d (ℳ:=M) D V)
    (cc : FilterZF.Cc_d w D V) (xr : M.mem x R)

variable {θ f g I : M.Domain}
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (early : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ) (pres : GhPresented Z w R θ A)

def GhReadyTrials (w S κ D P : M.Domain) : Prop :=
  ∀ a T q, M.mem a D → GhAllowedHit (M:=M) P a T q →
    ∃ b, M.mem b κ ∧ Ja_d (M:=M) S b T ∧ M.TransitiveSet T ∧ Rd_closed_d T ∧
      M.mem w T ∧ ∃ st : M.mem S T, GhReadyAt (M:=M) S T st

include real ar seed ultra cc xr ad dc th idx ok early bad pres in
theorem gh_varying_hits_at_exit (trials : GhReadyTrials (M:=M) w S κ D P)
    (tests : GhHitTests (M:=M) R V P x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨H,hv,read⟩ := gh_varying_hits Z real ultra cc xr
    (fun a T q ad h => (trials a T q ad h).choose_spec.2.2.1) tests
  obtain ⟨a,ah⟩ := ultra.2.1 H hv
  obtain ⟨T,q,cand,hit⟩ := (read a ah).1
  obtain ⟨b,bk,jt,tr,rd,wt,st,ready⟩ := trials a T q (ultra.1.1 H hv a ah) cand
  exact gh_original_decoder_below_first_exit Z real ad dc th idx ok early bad ar seed pres xr
    bk jt st ready ((gh_fixed_hit_exists Z tr rd real.1 wt).mpr ⟨q,hit⟩)

include ar seed ok early bad pres in
theorem gh_gap_fixed_disagreement (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ V, Maximal_d (ℳ:=M) κ V ∧ FilterZF.Cc_d w κ V ∧ Od_d V ∧
      GhFinalSegments (M:=M) κ V ∧
      ∀ P, GhReadyTrials (M:=M) w S κ κ P →
        ∃ p B, (∃ r, M.mem r R ∧ M.mem p r) ∧ M.mem B V ∧
          ∀ a, M.mem a B → (∃ y, GhRealAnswer (M:=M) R P a y) →
            ∃ y, GhRealAnswer (M:=M) R P a y ∧ ¬ (M.mem p y ↔ M.mem p x) := by
  have wk := gh_exit_uncountable Z gap.real gap.ad gap.dc gap.theta ok bad
  obtain ⟨V,uv,cv,od,tail⟩ := gh_martin_at_exit Z gap.real gap.ad gap.dc gap.theta ok early bad wk
  refine ⟨V,uv,cv,od,tail,fun P trials => ?_⟩
  apply Classical.byContradiction
  intro no
  apply gap.miss
  apply gh_varying_hits_at_exit Z gap.real ar seed uv cv gap.xr gap.ad gap.dc gap.theta
    gap.idx ok early bad pres trials
  intro p hp B bv
  apply Classical.byContradiction
  intro miss
  refine no ⟨p,B,hp,bv,fun a ab someY => ?_⟩
  apply Classical.byContradiction
  intro only
  exact miss ⟨a,ab,someY,fun y h => Classical.byContradiction fun wrong => only ⟨y,h,wrong⟩⟩

#print axioms gh_varying_hits_at_exit
#print axioms gh_gap_fixed_disagreement
end UltimateL.Intro.RankMarker
