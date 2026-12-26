import ColumnSolovayChooseReadback
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem all_reals_of_seed {S T A R : M.Domain} (tr : M.TransitiveSet T)
    (st : M.mem S T) (seed : Seed (M:=M) A R S) : M.MemberSubset R T := by
  obtain ⟨d,pair,tc⟩ := seed
  exact tr R (tr S st R (tc.1 d tc.2.1 R ((pair R).mpr (.inr rfl))))

set_option maxHeartbeats 800000 in
include Z in
theorem matrix_choice {w R e S D x f g p z : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (empty : ∀ a,¬M.mem a e) (seed : Seed (M:=M) e R S)
    (xr : M.mem x R) (pr : M.mem p R) (zr : M.mem z R)
    (ψ : Rt_form_m 3) (sign : Bool) (sub : M.MemberSubset D R)
    (test : Rt_truth_d D R (chartMatrix ψ sign) (fun i=>[z,x,f,g,p].get i)) :
    ∃ T, CarrierChoice ψ S T e R x f g p z sign := by
  obtain ⟨base,extra'⟩ := (chartMatrix_read ψ sign).mp test
  obtain ⟨P,T,F,A,U,wf,read,edge,_,_,baseSeed,⟨ut,_⟩,_⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr sub decode decode_closed).mp base
  have all := all_reals_of_seed wf.transitive ut baseSeed
  have yes := (actual_extra_read Z real dc idx sub read wf edge ⟨x,xr⟩ all ψ sign xr pr zr).mp extra'
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  exact ⟨T,actual_extra_choice Z real empty seed wf.transitive all xr fr gr pr ψ sign yes⟩

#print axioms matrix_choice
end EmptyBasis
end UltimateL.Intro.RankMarker
