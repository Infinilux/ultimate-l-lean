import UltimateL_WoodinSteelNamedSharpStretches
/-! One real code reads the same arbitrary-length marked blueprint and
bounds all sets of reals of the actual L(C,R) in the comparison ground. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem measured_named_stretches {w R C S κ : M.Domain} (real : Baire_d I w R)
    (std : Omega_std_d (M:=M) w) (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S)
    (meas : Measurable_d I κ) :
    ∃ (ch : MeasuredNamedChart CM w R C S κ) (V F o l t D' Y : M.Domain),
      Cr_long_d CM w ch.B (fun j => M.mem j ch.D) ∧ V_d I w V ∧
      M.IsSetInjectionFromTo I F V w ∧ Num_d 0 o ∧ Num_d 1 l ∧ Num_d 2 t ∧
      (∀ row, M.mem row D' ↔ NamedTableRow (M:=M) w V o l t C R ch.D row) ∧
      (∀ {n q hdr mask key row raw j}, M.mem n w → M.IsSetFunctionFromTo I q n R →
        M.mem key V → KPair_d M key hdr mask → KPair_d M row key q →
        NamedPatch (M:=M) o l t C R mask q raw → KPair_d M j hdr raw →
        (M.mem row D' ↔ M.mem j ch.D)) ∧
      (∀ y, M.mem y Y ↔ M.mem y R ∧ SharpRow Z w R o l F D' y) ∧
      ∀ {A}, M.MemberSubset A R → La_d S A → Reduces (M:=M) w R A Y := by
  obtain ⟨μ,inf,small,μκ⟩ := measurable_bounds_baire CM real meas
  obtain ⟨ch,V,F,o,l,t,D',Y,rank,inj,no,nl,nt,exactD,tab,read,dominates⟩ :=
    measured_named_sharp_real_code CM real std cr s meas inf small μκ
  exact ⟨ch,V,F,o,l,t,D',Y,marked_blueprint_long CM real.1 meas ch,
    rank,inj,no,nl,nt,exactD,tab,read,dominates⟩

#print axioms measured_named_stretches
end UltimateL.Intro.RankMarker.SteelCaseTwo
