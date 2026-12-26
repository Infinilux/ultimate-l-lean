import UltimateL_WoodinGHCofinalChartStages
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g S a δ Q : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx in
set_option maxHeartbeats 1500000 in
theorem gh_cofinal_jensen_reach
    (co : M.IsCofinalOrdinalSequence J Q w δ) (qf : M.IsSetFunctionFromTo J Q w δ)
    (zeroQ : ∀ e, (∀ x, ¬ M.mem x e) → Rd_entry_d e a Q)
    (reach : ∀ b, M.mem b δ → ∀ c, M.mem c b → GhJensenReach Z w R θ f g S c b) :
    GhJensenReach Z w R θ f g S a δ := by
  intro F start
  let zk := ZF.models_kpi_l Z
  obtain ⟨U,level⟩ := Relative.ja_value_exists_l S zk δ
  obtain ⟨V,L,lf,vr,zero,each,step⟩ := gh_choose_on_cofinal_schedule Z real dc level co qf zeroQ start reach
  have lifts := gh_immediate_stage_lifts Z real ad dc th idx lf step
  have stamps i (iw : M.mem i w) H (ih : Rd_entry_d i H L) : GhFixedStarStamp Z w R θ f g f H := by
    obtain ⟨_,_,D,_,E,P,pres,wc,rd,edge,marks⟩ := each i iw H ih
    have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
    obtain ⟨p,cc⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
    have fd := (wc.function.bound_l (marks f fr p cc)).2
    exact ⟨D,E,P,fd,pres,wc,rd,edge,marks⟩
  have full z : M.mem z U ↔ GhOmegaHit (M:=M) w R L z := by
    rw [Relative.ja_limit_l S zk co.1 level z]
    constructor
    · rintro ⟨b,bd,X,xi,zx⟩
      obtain ⟨D,ran,un⟩ := co.isLimit.2.2
      obtain ⟨c,cr,bc⟩ := (un b).mp bd
      obtain ⟨i,ic⟩ := (ran c).mp cr
      have iw := qf.input_mem_of_pairMember ic
      obtain ⟨H,_,ih⟩ := lf.2.2 i iw
      obtain ⟨c',ic',E,ei,_,_,_,wc,_⟩ := each i iw H ih
      obtain rfl := qf.1.2 i c c' ic ic'
      have xe := Relative.ja_mono_l S zk ((co.1.1.mem (co.value_mem iw ic)).transitive b bc) xi ei
      obtain ⟨p,pr,pz⟩ := wc.onto z (xe z zx)
      exact ⟨i,iw,H,ih,p,pr,pz⟩
    · rintro ⟨i,iw,H,ih,p,_,pz⟩
      obtain ⟨b,ib,E,ei,_,_,_,wc,_⟩ := each i iw H ih
      exact ⟨b,co.value_mem iw ib,E,ei,(wc.function.bound_l pz).2⟩
  have tr : M.TransitiveSet U := by
    intro z zu y yz
    obtain ⟨i,iw,H,ih,p,_,pz⟩ := (full z).mp zu
    obtain ⟨_,_,_,_,_,_,_,wc,_⟩ := each i iw H ih
    obtain ⟨q,qr,qy⟩ := wc.onto y (wc.transitive z (wc.function.bound_l pz).2 y yz)
    exact (full y).mpr ⟨i,iw,H,ih,q,qr,qy⟩
  obtain ⟨_,_,_,_,_,wc,_⟩ := start
  obtain ⟨N,chart,lift⟩ := gh_stamp_sequence_amalgamation Z real ad dc th idx (fn0_function_l K wc.function)
    lf vr zero stamps lifts tr full
  exact ⟨N,⟨U,level,chart⟩,lift⟩
#print axioms gh_cofinal_jensen_reach
end UltimateL.Intro.RankMarker
