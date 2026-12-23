import UltimateL_WoodinGHClubRud

/-! Pass the actual internal ω certificate through the closure and successor
formulas. The bound on witnesses is uniform in the input set. -/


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

include Z in
theorem gh_club_closure (hw : M.IsOmega w) (ρ : Env M 0)
    (h : Si_cert_d C (rc_value_s rd_iter_op_s) (ja_env_l X) w Y) :
    Si_cert_d C rd_closure_s ρ X Y := by
  obtain ⟨D,dc,td,yd,m⟩ := h
  obtain ⟨A,F,cert,wa,_⟩ := (rc_matrix_sat_l Z.1 rd_iter_op_s (ja_env_l X) w Y D).mp m
  refine ⟨D,dc,td,yd,?_⟩
  simp only [schema_read, rd_closure_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    omega0_sat_l Z.1, S1_binary.matrix_sat_l]
  exact ⟨w,td A cert.domain w wa,(omega0_iff_l P₀ hw).mpr rfl,m⟩

include Z in
theorem gh_club_adjoin (ρ : Env M 0) (bc : M.mem B C) (tb : M.TransitiveSet B)
    (rb : Rd_closed_d B) (xb : M.mem X B) :
    ∃ H, M.mem H B ∧ Si_cert_d C jh_adjoin_s ρ X H := by
  obtain ⟨H,hb,hs⟩ := rd_insert_closed_l K rb xb xb
  have s : M.SuccessorOf H X := fun t => (hs t).trans (or_congr_right
    ⟨fun e => e ▸ (fun _ => Iff.rfl),Z.1.eq_of_same_members _ _⟩)
  refine ⟨H,hb,si_delta_l _ ρ ⟨B,bc,tb,hb⟩ ?_⟩
  simp only [schema_eval, KP.succ0_sat_l Z.1]
  exact s

variable (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (tr : M.TransitiveSet S)

include hw wk reg tr in
theorem gh_club_step_spreads (bk : M.mem b κ) (jb : Relative.Ja_value_d S b B) :
    ∃ l, M.mem l κ ∧ ∃ L, Relative.Ja_value_d S l L ∧
      ∀ ρ : Env M 0, ∀ x, M.mem x B → ∃ y, Si_cert_d L jh_step_s ρ x y := by
  obtain ⟨d,dk,bd,_,D,jd,td,rd,_⟩ := gh_club_larger Z hw wk reg tr bk bk
  obtain ⟨e,ek,E,je,all⟩ := gh_club_recursion Z rd_iter_op_s (rd_iter_op_unique_l K)
    hw wk reg tr (gh_club_rd_spreads Z hw wk reg tr) wk dk jd
  obtain ⟨l,lk,dl,el,L,jl,_,rl,_⟩ := gh_club_larger Z hw wk reg tr dk ek
  have ok := reg.isCardinal.1
  have sub := ja_mono_l S P₀ ((ok.mem dk).transitive b bd) jb jd
  have lift := ja_mono_l S P₀ ((ok.mem lk).transitive e el) je jl
  refine ⟨l,lk,L,jl,fun ρ x xb => ?_⟩
  obtain ⟨H,hd,ins⟩ := gh_club_adjoin Z ρ (ja_mem_l S P₀ dl jd jl) td rd (sub x xb)
  obtain ⟨Y,cert⟩ := all H hd
  exact ⟨Y,si_comp_l K rl ins (gh_club_closure Z hw ρ (gh_club_cert_mono lift cert))⟩

#print axioms gh_club_closure
#print axioms gh_club_adjoin
#print axioms gh_club_step_spreads
end UltimateL.Intro.RankMarker
