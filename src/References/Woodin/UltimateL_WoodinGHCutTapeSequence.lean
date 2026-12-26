import UltimateL_WoodinGHCutTapeStep

/-! The internal finite fold, its entire history and its final code are
bounded by the cut as soon as its inputs are. -/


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
set_option maxHeartbeats 1600000 in
theorem gh_cut_sequence (inputs : ∀ i v, Rd_entry_d i v F → M.mem v κ)
    (h : GhSeqTape Z Y w F p) : M.mem p κ ∧ GhSeqTape Z U w F p := by
  obtain ⟨n,b,H,_,nw,hf,hh,rows,last,code⟩ := h
  have sub := ja_ordinal_subset_l P₀ tr reg.isCardinal.1 ju.2
  have on' := (hw.isOrdinal K).mem nw
  have nk := reg.isCardinal.1.transitive w wk n nw
  obtainₛ Q,bad := ⟪i ∈ n | ∃ v, rd_entry0_sat_l(i,v,H) ∧ v ∉ κ⟫
  have small (i v) (iv : Rd_entry_d i v H) : M.mem v κ := by
    apply Classical.byContradiction
    intro no
    have hq := (bad i).mpr ⟨(hh.2.2 i).mpr ⟨v,iv⟩,v,iv,no⟩
    obtain ⟨j,jq,min⟩ := KP.mem_minimal_exists_d K ⟨i,hq⟩
    obtain ⟨jn,y,jy,miss⟩ := (bad j).mp jq
    obtain ⟨G,cut,step⟩ := rows j jn y jy
    apply miss
    refine (gh_cut_step Z hw wk reg tr ju inputs ?_ step).1
    intro l u lu
    obtain ⟨lj,edge⟩ := (cut.2 l u).mp lu
    exact Classical.byContradiction fun h =>
      min l ((bad l).mpr ⟨on'.transitive _ jn _ lj,u,edge,h⟩) lj
  have fn : M.IsSetFunctionFromTo J H n U := by
    refine ⟨hh.2.1,hh.2.2,fun i hin => ?_⟩
    obtain ⟨v,iv⟩ := (hh.2.2 i).mp hin
    exact ⟨v,sub v (small i v iv),iv⟩
  have hu := rd_finite_seq_mem_l Z hw (plain_jensen_limit_rud Z reg.isLimitOrdinal ju) (sub n nk) nw fn
  obtain ⟨bk,final⟩ := gh_cut_step Z hw wk reg tr ju inputs small last
  obtain ⟨pk,low⟩ := gh_cut_pair Z hw wk reg tr ju nk bk (gh_pair_cert_ambient Z code)
  refine ⟨pk,n,b,H,hu,nw,hf,hh,?_,final,low⟩
  intro i hin v iv
  obtain ⟨G,cut,step⟩ := rows i hin v iv
  exact ⟨G,cut,gh_step_tape_down Z step (gh_cut_keep_nested Z hw wk reg tr ju (small i v iv))⟩

#print axioms gh_cut_sequence
end UltimateL.Intro.RankMarker
