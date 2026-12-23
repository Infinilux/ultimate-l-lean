import UltimateL_WoodinGHMoveFork

/-! Two relative rank hierarchies agree on every common element
of their transitive carriers. A discrepancy at the top would already
occur earlier, contrary to the least ordinal of disagreement. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {B C U V α t : M.Domain}

include Z in
set_option maxHeartbeats 3300000 in
theorem gh_rich_rank_up (tb : M.TransitiveSet B) (tc : M.TransitiveSet C)
    (ub : M.mem U B) (vc : M.mem V C) (left : Vr_d B α U) (right : Vr_d C α V)
    (tu : M.mem t U) (inC : M.mem t C) : M.mem t V := by
  obtain ⟨D,F,db,_,h⟩ := left
  obtain ⟨E,G,ec,_,k⟩ := right
  have ord := (h U ub).1
  have fn := (h U ub).2.1
  have gn := (k V vc).2.1
  obtainₛ L,bad := ⟪δ ∈ α | ∃ P Q, rd_entry0_sat_l(δ,P,F) ∧ rd_entry0_sat_l(δ,Q,G) ∧
    ∃ z ∈ P, z ∈ C ∧ ¬ z ∈ Q⟫
  have down {A X β z} (low : M.MemberSubset β α) (zc : M.mem z C)
      (step : Vc_step_d β D F A z) (other : Vc_step_d β E G X z)
      (za : M.mem z A) (nz : ¬ M.mem z X) : ∃ γ, M.mem γ L ∧ M.mem γ β := by
    obtain ⟨γ,gb,P,_,fp,sub⟩ := step.mp za
    obtain ⟨Q,qe,gq⟩ := gn.2.1 γ (low γ gb)
    apply Classical.byContradiction
    intro none
    apply nz
    refine other.mpr ⟨γ,gb,Q,qe,gq,?_⟩
    intro u uz
    exact Classical.byContradiction fun nu =>
      none ⟨γ,(bad γ).mpr ⟨low γ gb,P,Q,fp,gq,u,sub u uz,tc z zc u uz,nu⟩,gb⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨γ,gl,_⟩ := down (fun _ => id) inC (h t (tb U ub t tu)).2.2.2 (k t inC).2.2.2 tu no
  obtain ⟨δ,dl,first⟩ := KP.mem_minimal_exists_d K ⟨γ,gl⟩
  obtain ⟨da,P,Q,fp,gq,z,zp,zc,nz⟩ := (bad δ).mp dl
  have pd := (fn.bound_l fp).2
  have qe := (gn.bound_l gq).2
  have zb := tb P (tb D db P pd) z zp
  obtain ⟨i,il,id'⟩ := down (ord.transitive δ da) zc
    ((h z zb).2.2.1 δ da P pd fp) ((k z zc).2.2.1 δ da Q qe gq) zp nz
  exact first i il id'

include Z in
theorem gh_rich_rank (tb : M.TransitiveSet B) (tc : M.TransitiveSet C)
    (ub : M.mem U B) (vc : M.mem V C) (left : Vr_d B α U) (right : Vr_d C α V)
    (inB : M.mem t B) (inC : M.mem t C) : M.mem t U ↔ M.mem t V :=
  ⟨fun a => gh_rich_rank_up Z tb tc ub vc left right a inC,
    fun a => gh_rich_rank_up Z tc tb vc ub right left a inB⟩

#print axioms gh_rich_rank_up
#print axioms gh_rich_rank
end UltimateL.Intro.RankMarker
