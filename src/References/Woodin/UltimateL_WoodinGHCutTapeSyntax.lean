import UltimateL_WoodinGHCutTapeSequence
import UltimateL_WoodinGHCutTruth

/-! Keep the original internal formula, with the same ordinal number, at
the cut. All instruction and fold witnesses are constructed inside the cut. -/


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

variable {U : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (tr : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z : M.Domain}

include hw wk reg tr ju in
theorem gh_cut_syntax (h : GhSyntaxTape Z Y w a z) :
    M.mem z κ ∧ GhSyntaxTape Z U w a z := by
  obtain ⟨n,F,k,G,c,_,_,_,hf,hg,rows,hc,code⟩ := h
  have sub := ja_ordinal_subset_l P₀ tr reg.isCardinal.1 ju.2
  have tu := ja_transitive_l S P₀ tr ju.2
  have rd := plain_jensen_limit_rud Z reg.isLimitOrdinal ju
  obtain ⟨_,nu,fu,_⟩ := gh_cut_program Z hw rd tu (sub w wk) hf
  have nw := hf.2.1.1
  have nk := reg.isCardinal.1.transitive w wk n nw
  have kk := reg.isCardinal.1.transitive n nk k hf.2.2
  have gu := rd_finite_seq_mem_l Z hw rd nu nw
    (fn0_function_l K ((fn0_of_function_l K hg.1).mono_target_l (tu w (sub w wk))))
  have small (i y) (iy : Rd_entry_d i y G) :=
    reg.isCardinal.1.transitive w wk y (hg.1.output_mem_of_pairMember iy)
  obtain ⟨ck,seq⟩ := gh_cut_sequence Z hw wk reg tr ju small hc
  obtain ⟨zk,low⟩ := gh_cut_pair Z hw wk reg tr ju ck kk (gh_pair_cert_ambient Z code)
  refine ⟨zk,n,F,k,G,c,nu,fu,gu,hf,hg,?_,seq,low⟩
  intro i y iy
  obtain ⟨d,id',node⟩ := rows i y iy
  exact ⟨d,id',gh_node_tape_down Z node (gh_cut_keep_nested Z hw wk reg tr ju (small i y iy))⟩

#print axioms gh_cut_syntax
end UltimateL.Intro.RankMarker
