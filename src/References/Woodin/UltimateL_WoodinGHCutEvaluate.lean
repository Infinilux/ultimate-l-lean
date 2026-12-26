import UltimateL_WoodinGHCutInstruction

/-! Reconstruct the complete internal finite truth table, including
nonstandard program lengths, without an external recursion on rows. -/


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

variable {R E H D n l m r i j o f g s x e c k : M.Domain}

variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wc : M.mem w C) (xc : M.mem X C) (rc : M.mem R C) (ec : M.mem E C)
    (space : ∀ f, M.mem f E → M.IsSetFunctionFromTo J f w X)

include hw lim tr lev wc xc rc ec space in
set_option maxHeartbeats 1800000 in
theorem gh_cut_eval (prog : Sfm_d J w n F) (ev : Seval_d J X R E F n H) :
    M.mem H C := by
  have rd := plain_jensen_limit_rud Z lim lev
  obtainₛ Q,bad := ⟪r ∈ n | ∃ Y, rd_entry0_sat_l(r,Y,H) ∧ Y ∉ C⟫
  have row (r) (rn : M.mem r n) (Y) (ry : Rd_entry_d r Y H) : M.mem Y C := by
    apply Classical.byContradiction
    intro no
    obtain ⟨l,lq,min⟩ := KP.mem_minimal_exists_d K ⟨r,(bad r).mpr ⟨rn,Y,ry,no⟩⟩
    obtain ⟨ln,B,lb,miss⟩ := (bad l).mp lq
    apply miss
    obtain ⟨o,lo⟩ := (prog.2.1.2.2 l).mp ln
    obtain ⟨P,cut,dom,read⟩ := seval_unfold_l J Z.1 prog.2.1.2.1 ev lo lb
    have pf := cut.isSetFunction ev.1.2.1
    have into : M.IsSetFunctionFromTo J P l C := by
      refine ⟨pf,dom,fun i il => ?_⟩
      obtain ⟨V,iv⟩ := (dom i).mp il
      have it := (cut.2 i V).mp iv
      exact ⟨V,Classical.byContradiction (fun h => min i ((bad i).mpr
        ⟨prog.2.1.1.transitive _ ln _ il,V,it.2,h⟩) il),iv⟩
    have lw := (hw.isOrdinal K).transitive n prog.1 l ln
    have pc := rd_finite_seq_mem_l Z hw rd xc lw into
    obtain ⟨D,dc,ran⟩ := rd.exists_l K .range pc pc pc
    have fn := (fn0_of_function_l K into).retarget_l (C:=D) (fun i V iv => (ran V).mpr ⟨i,iv⟩)
    refine gh_cut_instruction Z hw lim tr lev wc xc rc ec space lw (prog.2.2 l o lo)
      pc dc fn ?_ read
    intro i V iv
    obtain ⟨j,ij⟩ := (prog.2.1.2.2 i).mp (prog.2.1.1.transitive _ ln i (fn.bound_l iv).1)
    exact fun f fv => ((seval_row_l J Z prog ev ij ((cut.2 i V).mp iv).2 f).mp fv).1
  refine rd_finite_seq_mem_l Z hw rd xc prog.1 ⟨ev.1.2.1,ev.1.2.2,fun r rn => ?_⟩
  obtain ⟨Y,ry⟩ := (ev.1.2.2 r).mp rn
  exact ⟨Y,row r rn Y ry,ry⟩

#print axioms gh_cut_eval
end UltimateL.Intro.RankMarker
