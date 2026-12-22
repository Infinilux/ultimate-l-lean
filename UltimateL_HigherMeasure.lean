import UltimateL_MeasureCopy
import UltimateL_CaptureFixed
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! # Unbounded measurables below a supercompact cardinal. -/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Ideal
open UltimateL.Prelim
universe u
variable {M : Structure.{u}} {θ A μ U : M.Domain} (C : M.Models ZFC)
local notation "z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))



open UltimateL.CaptureModel
variable {δ V d : M.Domain}

/-- A supercompact δ is a limit of measurable cardinals, as witnessed by
actual measure sets. We only use a single higher limit rank. -/
theorem higher (sc : Intro.SupercompactAt I δ) (ht : M.mem δ θ)
    (lim : M.IsLimitOrdinal θ) (hd : M.mem d δ) :
    ∃ μ U, M.mem μ δ ∧ M.mem d μ ∧ Measure M μ U := by
  obtain ⟨card,_,U,_,_,fil,pr,comp⟩ := measurable C sc
  have h : Measure M δ U := ⟨card.1,fil,pr,comp⟩
  obtain ⟨V,vr⟩ := ZF.v_exists_l I z card.1
  obtain ⟨T,rank⟩ := ZF.v_exists_l I z lim.1
  have dt := ZF.v_ordinal_mem_l I z rank ht
  have vt := ZF.v_mem_l I z vr rank ht
  obtain ⟨N,CN,j,s,seed⟩ := supercompact_seed C sc T
  have n := ZFC.models_zf_l CN
  obtain ⟨W,π,σ,c,cut⟩ := seed.cut (v_transitive_l I rank)
  have copy := copy_measure z n (rank_window z rank lim) cut.collapse.transitive
    (cut.closed z n rank) cut.image cut.mem dt h
  refine reflect_measure z n seed.el copy (cut.moved seed sc vr vt dt) ?_
  rw [← cut.fixed seed sc vr vt (ZF.v_ordinal_mem_l I z vr hd)]
  exact (cut.mem (cut.source _ dt _ hd) dt).mpr hd

end UltimateL.MeasureStep
