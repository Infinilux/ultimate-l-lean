import YesMetaZFC.SetTheory.Filter.Source
import UltimateL_WoodinGHCutAssignments

/-! The full assignment space determines its value set in any rudimentary
closed carrier, independently of the cofinality of the rank. -/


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

variable {E : M.Domain}

theorem gh_cut_source (hw : M.IsOmega w) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (wy : M.mem w Y) (xy : M.mem X Y) (ey : M.mem E Y)
    (space : ∀ f, M.mem f Y → (M.mem f E ↔ M.IsSetFunctionFromTo J f w X))
    (rc : Rd_closed_d C) (ec : M.mem E C) : M.mem X C := by
  obtain ⟨F,fc,un⟩ := rc.exists_l K .union ec ec ec
  apply rc .range F F F fc fc fc X
  intro x
  constructor
  · intro xx
    obtain ⟨e,_,ew⟩ := hw.1.1
    obtain ⟨f,fy,fn,entry⟩ := source_constant_l K ry wy (ty X xy x xx)
    have fx : Fn0_d w X f := fn.retarget_l (fun i y iy => ((entry i y).mp iy).2.symm ▸ xx)
    have fe := (space f fy).mpr (fn0_function_l K fx)
    obtain ⟨p,pair,pf⟩ := (entry e x).mpr ⟨ew,rfl⟩
    exact ⟨e,p,pair,(un p).mpr ⟨f,fe,pf⟩⟩
  rintro ⟨i,p,pair,pF⟩
  obtain ⟨f,fe,pf⟩ := (un p).mp pF
  exact ((space f (ty E ey f fe)).mp fe).output_mem_of_pairMember (show Rd_entry_d i x f from ⟨p,pair,pf⟩)

#print axioms gh_cut_source
end UltimateL.Intro.RankMarker
