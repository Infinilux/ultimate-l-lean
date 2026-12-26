import YesMetaZFC.SetTheory.CumulativeOmega
import UltimateL_WoodinGHHfEncode

/-! Each hereditarily finite element of the ambient model, including
externally nonstandard ones, has a bounded label in this single carrier. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}

theorem gh_hf_inside (hw : M.IsOmega w) (rank : V_d J w V)
    (rb : Rd_closed_d B) (b0 : M.mem o B) : M.MemberSubset V B := by
  obtainₛ Q,outside := ⟪x ∈ V | x ∉ B⟫
  intro x xv
  apply Classical.byContradiction
  intro no
  obtain ⟨y,yq,mn⟩ := KP.mem_minimal_exists_d K ⟨x,(outside x).mpr ⟨xv,no⟩⟩
  obtain ⟨yv,miss⟩ := (outside y).mp yq
  apply miss
  refine rd_finite_mem_l Z hw rb b0 (ZF.v_omega_member_finite_l Z hw rank yv) ?_
  intro z zy
  exact Classical.byContradiction fun e =>
    mn z ((outside z).mpr ⟨v_transitive_l J rank y yv z zy,e⟩) zy

set_option maxHeartbeats 1600000 in
theorem gh_hf_cover (hw : M.IsOmega w) (space : Fseq_space_d J w w T)
    (num : Gs_index_d w T E) (ow : M.mem o w) (dw : M.mem d w) (ne : o ≠ d)
    (rank : V_d J w V) (rb : Rd_closed_d B) (b0 : M.mem o B) (xv : M.mem x V) :
    ∃ k, M.mem k w ∧ GhHfLabel w T E B o x k := by
  obtain ⟨n,W,nw,rw,xw⟩ := (ZF.v_unfold_l J Z rank x).mp xv
  obtain ⟨m,mw,nm⟩ := (hw.isLimitOrdinal K).2.2 n nw
  obtain ⟨A,ra⟩ := ZF.v_exists_l J Z ((hw.isOrdinal K).mem mw)
  have xa := (ZF.v_unfold_l J Z ra x).mpr ⟨n,W,nm,rw,xw⟩
  have ab : M.MemberSubset A B := fun y ya => gh_hf_inside Z hw rank rb b0 y
    (ZF.v_mono_l J Z ra rank ((hw.isOrdinal K).transitive m mw) y ya)
  obtain ⟨l,h,lw,fn,onto,last⟩ := gh_hf_last Z hw (ZF.v_finite_stage_l Z hw mw ra) xa
  have low := fn.mono_target_l ab
  have hb := rd_finite_seq_mem_l Z hw rb b0 lw (fn0_function_l K low)
  obtain ⟨s,st,run⟩ := gh_hf_make_run Z hw space num ow dw ne lw low
    (fun _ y iy z zy => onto z (v_transitive_l J ra y (fn.bound_l iy).2 z zy))
  obtain ⟨k,kw,sk⟩ := num.1.2.1 s st
  exact ⟨k,kw,s,st,sk,l,lw,h,hb,run,last⟩

#print axioms gh_hf_inside
#print axioms gh_hf_cover
end UltimateL.Intro.RankMarker
