import UltimateL_WoodinGHCutEvaluate

/-! Recover the membership structure, program, ordinal parameters, input
assignment and truth witnesses from just the two sets X and E. -/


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

theorem gh_cut_smem (rd : Rd_closed_d C) (xc : M.mem X C) (m : Smem_d J c X R) :
    M.mem c C ∧ M.mem R C := by
  have rc : M.mem R C := by
    apply rd .mem X X X xc xc xc R
    intro p
    constructor
    · intro pr
      obtain ⟨u,v,pair⟩ := m.1.2.2.1 p pr
      obtain ⟨ux,vx,uv⟩ := (m.2 u v).mp ⟨p,pair,pr⟩
      exact ⟨u,v,ux,vx,uv,pair⟩
    rintro ⟨u,v,ux,vx,uv,pair⟩
    obtain ⟨q,hq,qr⟩ := (m.2 u v).mpr ⟨ux,vx,uv⟩
    exact kpair_unique_l M Z.1 hq pair ▸ qr
  exact ⟨rd .opair X R X xc rc xc c (rd_opair_value_l Z.1 m.1.1),rc⟩

set_option maxHeartbeats 1800000 in
theorem gh_cut_local (hw : M.IsOmega w) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wc : M.mem w C) (xc : M.mem X C) (ec : M.mem E C)
    (space : ∀ f, M.mem f E → M.IsSetFunctionFromTo J f w X)
    (ex : M.mem e X) (struc : Smem_d J c X R) (xx : M.mem x X)
    (nw : M.mem n w) (param : M.IsSetFunctionFromTo J s n X)
    (fe : M.mem f E)
    (prog : Sformula_d J w a m F k) (ev : Seval_d J X R E F m H)
    (ky : Rd_entry_d k Y H) (gy : M.mem g Y) :
    M.mem a C ∧ M.mem s C ∧ M.mem e C ∧ M.mem x C ∧ M.mem c C ∧ M.mem R C ∧
    M.mem n C ∧ M.mem f C ∧ M.mem g C ∧ M.mem m C ∧ M.mem F C ∧ M.mem k C ∧
    M.mem H C ∧ M.mem Y C := by
  have tc := ja_transitive_l S P₀ tr lev.2
  have rd := plain_jensen_limit_rud Z lim lev
  obtain ⟨cc,rc⟩ := gh_cut_smem Z rd xc struc
  obtain ⟨ac,mc,fc,kc⟩ := gh_cut_program Z hw rd tc wc prog
  have hc := gh_cut_eval Z hw lim tr lev wc xc rc ec space prog.2.1 ev
  obtain ⟨p,pair,ph⟩ := ky
  have yc := (KPair_d.mem_l M pair tc (tc H hc p ph)).2
  have sc := rd_finite_seq_mem_l Z hw rd xc nw
    (fn0_function_l K ((fn0_of_function_l K param).mono_target_l (tc X xc)))
  exact ⟨ac,sc,tc X xc e ex,tc X xc x xx,cc,rc,tc w wc n nw,tc E ec f fe,tc Y yc g gy,
    mc,fc,kc,hc,yc⟩

#print axioms gh_cut_smem
#print axioms gh_cut_local
end UltimateL.Intro.RankMarker
