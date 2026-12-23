import UltimateL_WoodinGHEchoTruth
import UltimateL_WoodinGHEchoCover

/-! A genuine failure of elementarity always has a pair of rows
witnessing it. All their parameters fit in a single set. -/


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
theorem gh_echo_row (sm : Smem_d J c X R) (pr : Sformula_d J w a n F k)
    (ff : M.IsSetFunctionFromTo J f w X) :
    ∃ T L, GhEchoProbe Z T w X a f L := by
  obtain ⟨D,space⟩ := ZF.exists_functionSpace Z J w X
  obtain ⟨G,ev⟩ := seval_exists_l J Z X R D F pr.2.1.2.1.1
  obtain ⟨L,kl⟩ := (ev.1.2.2 k).mp pr.2.2
  obtain ⟨T,_,_,all⟩ := gh_echo_cover Z (fun i : Fin 7 => [D,c,R,n,F,k,G].get i)
  exact ⟨T,L,D,c,R,n,F,k,G,all 0,all 1,all 2,all 3,all 4,all 5,all 6,
    gh_echo_full Z space,(space f).mpr ff,sm,pr,ev,kl⟩

include hw in
set_option maxHeartbeats 1800000 in
theorem gh_echo_of_no_fault (sm : Smem_d J c X R) (sn : Smem_d J d Y S)
    (inj : M.IsSetInjectionFromTo J j X Y) (no : ∀ T, ¬ GhEchoFault Z T w X Y j) :
    Smap_d J w c d X Y j := by
  obtain ⟨C,code⟩ := scode_exists_l J Z hw
  refine ⟨inj,C,code,?_⟩
  intro a f g ac ff gg link
  obtain ⟨n,F,k,pr⟩ := (code a).mp ac
  obtain ⟨A,L,l⟩ := gh_echo_row Z sm pr ff
  obtain ⟨B,P,r⟩ := gh_echo_row Z sn pr gg
  obtain ⟨T,tt,_,pack⟩ := gh_echo_cover Z (fun i : Fin 7 => [A,B,a,f,g,L,P].get i)
  refine (gh_echo_truth Z sm l).2.2.trans (Iff.trans ?_ (gh_echo_truth Z sn r).2.2.symm)
  exact Classical.byContradiction fun bad => no T ⟨a,f,g,L,P,pack 2,pack 3,pack 4,pack 5,pack 6,
    gh_echo_probe_up Z (tt A (pack 0)) l,gh_echo_probe_up Z (tt B (pack 1)) r,
    fun i iw x _ y _ => link i iw x y,bad⟩

#print axioms gh_echo_row
#print axioms gh_echo_of_no_fault
end UltimateL.Intro.RankMarker
