import UltimateL_WoodinGHSteelLimitAbsolutePair
import UltimateL_WoodinGHSteelCofinalProjection
import YesMetaZFC.SetTheory.Stationary.CountableStageCollapse

/-! The simultaneous signed pair has literal reads at every bounded
countable-tower stage. Exact stage-union identification uses the
actual bounded names and the genuine raw limit—not an assumed
projected real set or an arbitrary family of charts. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w m W P U b V K η L α : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C w m W P U b V K η L α G)
local_alias "N" => cr_structure_l C h
local_alias "j" => ghSteelCofinalImage C h
local_alias "Stage" => Cr_stage_m Z w η

include C h in
/-- Actual all-stage coverage from the universal small probes at cutoff
L. The tower stage's height is an actual injection bound for its own
conditions, so no new absorption/existence premise is needed. -/
theorem steel_uniform_pair_cofinal_raw_union {R A : M.Domain}
    (oL : M.IsOrdinal L) (wL : M.mem w L)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (probe : SteelSmallOrdinalProbes C w R L A) :
    ∃ H Y F T S, M.IsOrdinal H ∧ GroundPair Z w R A H Y F T S ∧
      (∀ P U, M.CardinalLess I P L → Cond_order_d M P U P → QComplements (M:=M) P U w Y F T S) ∧
      ∀ x, N.mem x (j R) →
        (N.mem x (j A) ↔ ∃ s : Stage, ghSteelCofinalStageHit C h s Y F T x) ∧
        (¬ N.mem x (j A) ↔ ∃ s : Stage, ghSteelCofinalStageHit C h s Y F S x) := by
  obtain ⟨H,Y,F,T,S,ord,old,all⟩ := steel_one_pair_for_all_small_probes C h.omega oL wL count probe
  refine ⟨H,Y,F,T,S,ord,old,?_,?_⟩
  · intro Q qR small O
    obtain ⟨ν,νL,inj⟩ := ZF.ordinal_small_bound_l I Z oL small
    exact (qComplements_iff Q qR w Y F T S).mpr (force_complement C O old (all νL inj O))
  · intro x xr
    have cover (s : Stage) : Cr_force_cover_d (M:=M) s.conditions s.relation w Y F T S :=
      all (h.heights.output_mem_of_pairMember s.edge) (ct_low_size_l C h s) (ct_order_l Z s.carrier s.order)
    exact gh_steel_cofinal_signed_union C h (fun s : Stage => s) (fun s => ⟨s,fun _ g => g⟩) old cover xr

#print axioms steel_uniform_pair_cofinal_raw_union
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
