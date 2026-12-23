import UltimateL_WoodinGHConeParameters

/-! A canonical description from ordinal-definable inputs,
independent of any real chart later used to push a measure. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)

def GhFineCountable (ω R D U : M.Domain) : Prop :=
  M.IsPowerSetOf D R ∧ Maximal_d (ℳ := M) D U ∧ FilterZF.Cc_d ω D U ∧
  (∀ c, M.mem c R → ∃ A, M.mem A U ∧ ∀ S, M.mem S A → M.mem c S) ∧
  ∃ A, M.mem A U ∧ ∀ S, M.mem S A → M.MemberSubset S R ∧
    ∃ f, Fn0_d ω S f ∧ M.IsSetSurjectiveOnto J f ω S

set_predicate GhPower / ghPower_m (R D) in M :=
  ⟪∀ S, S ∈ D ↔ S ⊆ R⟫

include Z in
theorem gh_power_od {D} (ro : Od_d R) (pow : M.IsPowerSetOf D R) :
    Od_d D := by
  let φ : UnarySchema 1 := ⟨closedₛ ghPower_m (.bound 1) .newest⟩
  apply od_unique_parameter_l Z ro φ
  intro Y
  simp only [φ,schema_eval,ghPower_sat_l]
  exact ⟨fun h => Z.1.eq_of_same_members Y D fun x => (h x).trans (pow x).symm,fun e => e.symm ▸ pow⟩

theorem gh_cone_od {D U} (hw : M.IsOmega ω) (ro : Od_d R) (no : Od_d N) (po : Od_d P)
    (eo : Od_d o) (do' : Od_d D) (law : GhMartin Z ω R N P o D U) : Od_d U := by
  let φ : UnarySchema 6 := ⟨closedₛ ghMartin_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ : Env M 6 := ⟨fun i => [ω,R,N,P,o,D].get i,fun _ => R⟩
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases (hod_od_l (hod_ordinal_l Z (hw.isOrdinal K)))
    (Fin.cases ro (Fin.cases no (Fin.cases po (Fin.cases eo (Fin.cases do' (fun i => i.elim0)))))))
  intro V
  have read : φ.denote ρ V ↔ GhMartin Z ω R N P o D V := by
    simp only [φ,schema_eval,ghMartin_sat_l Z]
    rfl
  exact read.trans ⟨fun r => Z.1.eq_of_same_members V U fun p => (r p).trans (law p).symm,
    fun eq => eq.symm ▸ law⟩

include real in
theorem gh_martin_od (ad : AD_d J) (dc : Dc_d J ω) :
    ∃ D U, Od_d D ∧ Od_d U ∧ GhFineCountable Z ω R D U := by
  obtain ⟨n,digits,no⟩ := gh_pairing_od Z real
  obtain ⟨p,run,po⟩ := gh_od_responses Z real
  obtain ⟨e,empty,ew⟩ := real.1.1.1
  have eo := hod_od_l (hod_ordinal_l Z ((real.1.isOrdinal K).mem ew))
  obtainₛ D,pow := ⟪𝒫(R)⟫
  have ro := gh_baire_od Z real
  have do' := gh_power_od Z ro pow
  obtain ⟨U,law⟩ := gh_martin_exists Z ω R n p e D
  exact ⟨D,U,do',gh_cone_od Z real.1 ro no po eo do' law,pow,
    gh_martin_maximal Z real digits empty ew run pow law ad,
    gh_martin_complete Z real digits pow law dc,fun _ c => gh_martin_fine Z pow law c,
    gh_martin_countable Z real digits empty ew pow law⟩

#print axioms gh_power_od
#print axioms gh_cone_od
#print axioms gh_martin_od
end UltimateL.Intro.RankMarker
