import UltimateL_WoodinGHCutRank

/-! Every sequence from omega into a relative rank of uncountable cofinality
is bounded in one actual earlier level of the given history. The calculation
uses ordinal minimization, with no appeal to choice. -/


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

variable {E α ν f : M.Domain}

theorem gh_cut_short (cf : M.IsCofinality J ν α) (wn : M.mem w ν)
    (lim : M.IsLimitOrdinal α)
    (total : ∀ i, M.mem i w → ∃ j, M.mem j α ∧ Rd_entry_d i j F) :
    ∃ z, M.mem z α ∧ ∀ i, M.mem i w → ∃ j, M.mem j z ∧ Rd_entry_d i j F := by
  obtain ⟨G,fg,pick⟩ := gh_play_choice Z lim.1 lim.2.1 w total
  have fn := fn0_function_l K fg
  obtainₛ V,ran := ⟪ranₛ(G)⟫ via fn
  obtain ⟨b,ba,upper⟩ := (cf.range_bounded_of_domain_mem Z J wn fn ran).exists_bound
  obtain ⟨z,za,bz⟩ := lim.2.2 b ba
  refine ⟨z,za,fun i iw => ?_⟩
  obtain ⟨j,_,ij⟩ := fg.2.1 i iw
  exact ⟨j,(upper j ((ran j).mpr ⟨i,ij⟩)).elim (fun e => e.symm ▸ bz)
    (fun jb => (lim.1.mem za).transitive b bz j jb),pick i iw j ij⟩

set_option maxHeartbeats 1600000 in
theorem gh_cut_sequence_bound (cf : M.IsCofinality J ν α) (wn : M.mem w ν)
    (wa : M.mem w α) (lim : M.IsLimitOrdinal α)
    (ty : M.TransitiveSet Y) (xy : M.mem X Y) (rank : Vr_d Y α X)
    (ff : M.IsSetFunctionFromTo J f w X) :
    ∃ V, M.mem V X ∧ ∀ i y, Rd_entry_d i y f → M.mem y V := by
  obtain ⟨D,F,dy,_,cert⟩ := rank
  have fn := (cert X xy).2.1
  obtainₛ G,_rel,graph := ⟪i,j ∈ α | ∃ t ∈ X, rd_entry0_sat_l(i,t,f) ∧
    ∃ W ∈ D, rd_entry0_sat_l(j,W,F) ∧ t ⊆ W⟫ using J
  have total i (iw : M.mem i w) : ∃ j, M.mem j α ∧ Rd_entry_d i j G := by
    obtain ⟨v,vx,iv⟩ := ff.2.2 i iw
    obtain ⟨j,ja,W,wd,jw,sub⟩ := ((cert v (ty X xy v vx)).2.2.2).mp vx
    exact ⟨j,ja,(graph i j).mpr ⟨lim.1.transitive w wa i iw,ja,v,vx,iv,W,wd,jw,sub⟩⟩
  obtain ⟨z,za,bound⟩ := gh_cut_short Z cf wn lim total
  obtain ⟨V,vd,zv⟩ := fn.2.1 z za
  have vx := ((cert V (ty D dy V vd)).2.2.2).mpr ⟨z,za,V,vd,zv,fun _ => id⟩
  refine ⟨V,vx,fun i y iy => ?_⟩
  obtain ⟨j,jz,ij⟩ := bound i (ff.input_mem_of_pairMember iy)
  obtain ⟨_,_,t,_,it,W,wd,jw,sub⟩ := (graph i j).mp ij
  rw [← ff.1.2 i t y it iy]
  exact ((cert t (ty X xy t (ff.output_mem_of_pairMember it))).2.2.1 z za V vd zv).mpr ⟨j,jz,W,wd,jw,sub⟩

#print axioms gh_cut_short
#print axioms gh_cut_sequence_bound
end UltimateL.Intro.RankMarker
