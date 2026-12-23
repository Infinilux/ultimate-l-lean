import UltimateL_WoodinHODMeasureCoherence
import UltimateL_WoodinGHThinMap
import UltimateL_WoodinGHConeParameters
import UltimateL_WoodinGHClosedTest

/-! A finite segment over an alphabet in HOD is OD, even in a
nonstandard structure. A segment with a non-OD output has at least
two possible non-OD outputs if the relation is OD. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {w A F n p f x y : M.Domain} (hw : M.IsOmega w)

include Z hw in
theorem gh_path_word (ha : Hod_d A) (nw : M.mem n w) (pf : Fn0_d n A p) : Hod_d p := by
  let i := ghHodIncl Z
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  have eq : w = v.val := hw.eq_l Z.1 (image_omega_kp_l i.map i.inj i.full W K hv)
  subst w
  let m : H.Domain := ⟨n,hod_ordinal_l Z ((hw.isOrdinal K).mem nw)⟩
  obtain ⟨B,_,all⟩ := hod_paired_finite_words Z (p:=⟨A,ha⟩) hv (show H.mem m v from nw)
  exact hod_transitive_l B.property ((all p).mpr pf)

set_predicate GhPathThrough / ghPathThrough_m (F p x) in M :=
  ⟪∃ f, p ⊆ f ∧ rd_entry0_sat_l(f,x,F)⟫

set_predicate GhLiveOutput / ghLiveOutput_m (F p x) in M :=
  ⟪¬ Od_d(x) ∧ GhPathThrough(F,p,x)⟫

set_predicate GhLivePath / ghLivePath_m (F p) in M :=
  ⟪∃ x, GhLiveOutput(F,p,x)⟫

include Z hw in
set_option maxHeartbeats 850000 in
theorem gh_path_split (od : Od_d F) (op : Od_d p) (live : GhLivePath (M:=M) F p) (y) :
    ∃ x, GhLiveOutput (M:=M) F p x ∧ x ≠ y := by
  obtain ⟨x,hx⟩ := live
  by_cases xy : x = y
  · subst y
    apply Classical.byContradiction
    intro no
    let φ : UnarySchema 2 := ⟨closedₛ ghLiveOutput_m (.bound 2) (.bound 1) .newest⟩
    let ρ : Env M 2 := ⟨fun i => [p,F].get i,fun _ => w⟩
    apply hx.1
    apply gh_od_from_parameters Z hw φ ρ (Fin.cases op (Fin.cases od (fun i => i.elim0)))
    intro z
    have read : φ.denote ρ z ↔ GhLiveOutput (M:=M) F p z := by
      simp only [φ,schema_eval,ghLiveOutput_sat_l Z.1]
      rfl
    exact read.trans ⟨fun h => Classical.byContradiction fun bad => no ⟨z,h,bad⟩,
      fun e => e.symm ▸ hx⟩
  exact ⟨x,hx,xy⟩

#print axioms gh_path_word
#print axioms gh_path_split
end UltimateL.Intro.RankMarker
