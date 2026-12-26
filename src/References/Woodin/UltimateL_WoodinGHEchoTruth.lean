import UltimateL_WoodinGHEchoProbe

/-! Correctness of a row with respect to the original semantics.
No assumption on the standardness of the internal program is made. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

include Z in
theorem gh_echo_full (space : M.IsFunctionSpace J D w X) : GhStableSpace Z w X D := by
  intro f fd
  have ff := (space f).mp fd
  refine ⟨ff,?_⟩
  intro i iw x xx g up
  obtain ⟨h,upd,fh⟩ := senv_update_exists_l J Z ff iw xx
  have eq := senv_update_unique_l J Z.1 up upd
  exact (space g).mpr (eq.symm ▸ fh)

set_option maxHeartbeats 1700000 in
theorem gh_echo_truth (sm : Smem_d J c X R) (probe : GhEchoProbe Z T w X a f L) :
    (∃ n F k, Sformula_d J w a n F k) ∧ M.IsSetFunctionFromTo J f w X ∧
    (Satisfies_d J w c a f ↔ M.mem f L) := by
  obtain ⟨D,d,S,n,F,k,G,_,_,_,_,_,_,_,stable,fd,m,prog,tab,kl⟩ := probe
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 m sm
  obtain ⟨E,space⟩ := ZF.exists_functionSpace Z J w X
  obtain ⟨H,ev⟩ := seval_exists_l J Z X S E F prog.2.1.2.1.1
  have ff := (stable f fd).1
  have law := gh_move_common Z (gh_echo_full Z space) stable prog.2.1 ev tab prog.2.2
    ((space f).mpr ff) fd
  exact ⟨⟨n,F,k,prog⟩,ff,(satisfies_decode_l J Z.1 m.1 prog space).trans
    (law.trans (ssat_value_l J Z tab kl f))⟩

theorem gh_echo_no_fault (sm : Smem_d J c X R) (sn : Smem_d J d Y S)
    (emb : Smap_d J w c d X Y j) : ¬ GhEchoFault Z T w X Y j := by
  rintro ⟨a,f,g,L,P,_,_,_,_,_,left,right,link,no⟩
  obtain ⟨code,ff,one⟩ := gh_echo_truth Z sm left
  obtain ⟨_,gg,two⟩ := gh_echo_truth Z sn right
  obtain ⟨inj,C,all,el⟩ := emb
  apply no
  refine one.symm.trans ((el a f g ((all a).mpr code) ff gg ?_).trans two)
  exact fun i iw x y ix xy =>
    link i iw x (ff.output_mem_of_pairMember ix) y (inj.1.output_mem_of_pairMember xy) ix xy

#print axioms gh_echo_full
#print axioms gh_echo_truth
#print axioms gh_echo_no_fault
end UltimateL.Intro.RankMarker
