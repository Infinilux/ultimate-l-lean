import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.Model.SetTheory.Types.FlatSatisfaction
import UltimateL_WoodinGHCutHistory

/-! Bound the evaluation of one internal instruction. The assignment set
only has to consist of actual functions. We do not require an externally full
function space, and the variable bound may be the internal omega. -/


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

theorem gh_cut_argument (fn : M.IsSetFunctionFromTo J f w X) (iw : M.mem i w)
    (prefixFn : Fn0_d n D H) (rows : ∀ r V, Rd_entry_d r V H → M.MemberSubset V E) (q : Nat) :
    Fv_arg_d q w X R E D H f i j ↔ Sarg_d J q X R H f i j := by
  rcases q with _ | (_ | (_ | q))
  · exact ⟨fun ⟨u,_,v,_,a,b,h⟩ => ⟨u,v,a,b,h⟩,
      fun ⟨u,v,a,b,h⟩ => ⟨u,fn.output_mem_of_pairMember a,v,fn.output_mem_of_pairMember b,a,b,h⟩⟩
  · exact ⟨fun ⟨u,_,a,b⟩ => ⟨u,a,b⟩,fun ⟨u,a,b⟩ => ⟨u,fn.output_mem_of_pairMember a,a,b⟩⟩
  · exact ⟨fun ⟨U,_,V,_,a,b,h⟩ => ⟨U,V,a,b,h⟩,
      fun ⟨U,V,a,b,h⟩ => ⟨U,(prefixFn.bound_l a).2,V,(prefixFn.bound_l b).2,a,b,h⟩⟩
  · constructor
    · rintro ⟨V,_,jv,x,hx,g,_,up,gv⟩
      exact ⟨V,jv,x,g,hx,(se_update0_l K (fn0_of_function_l K fn) iw hx).mp up,gv⟩
    rintro ⟨V,jv,x,g,hx,up,gv⟩
    exact ⟨V,(prefixFn.bound_l jv).2,jv,x,hx,g,rows _ _ jv g gv,
      (se_update0_l K (fn0_of_function_l K fn) iw hx).mpr up,gv⟩

include Z in
theorem gh_cut_program (hw : M.IsOmega w) (cl : Rd_closed_d C) (tc : M.TransitiveSet C)
    (wc : M.mem w C) (program : Sformula_d J w a n F k) :
    M.mem a C ∧ M.mem n C ∧ M.mem F C ∧ M.mem k C := by
  have h := program.2.1
  have nc := tc w wc n h.1
  have kc := tc n nc k program.2.2
  obtain ⟨P,pc,p⟩ := gh_club_product Z cl wc wc
  obtain ⟨Q,qc,q⟩ := gh_club_product Z cl wc pc
  have fn : M.IsSetFunctionFromTo J F n C := by
    refine ⟨h.2.1.2.1,h.2.1.2.2,fun l ln => ?_⟩
    obtain ⟨d,ld⟩ := (h.2.1.2.2 l).mp ln
    have lw := (hw.isOrdinal K).transitive n h.1 l ln
    exact ⟨d,tc Q qc d (sfm_node_mem_l J Z hw p q lw (h.2.2 l d ld)),ld⟩
  have fc := rd_finite_seq_mem_l Z hw cl nc h.1 fn
  exact ⟨cl .opair F k F fc kc fc a (rd_opair_value_l Z.1 program.1),nc,fc,kc⟩

#print axioms gh_cut_argument
#print axioms gh_cut_program
end UltimateL.Intro.RankMarker
