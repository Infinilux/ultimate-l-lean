import UltimateL_WoodinGHNativeJensenReadyBound
import UltimateL_WoodinGHLimitRud

/-! The first internal omega-stage is a genuine presented layer,
but cannot be the ready layer for the original decoder. The reason
is specific: the internal ordinal omega itself is already a member. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_omega_mem_rud_of_all_reals {w R T : M.Domain}
    (real : Baire_d J w R) (all : M.MemberSubset R T) (rud : Rd_closed_d T) :
    M.mem w T := by
  obtain ⟨i,b⟩ := ZF.exists_identityBijection Z J w
  have f : M.IsSetFunctionFromTo J i w w := b.1.1
  have ir : M.mem i R := (real.2 i).mpr f
  have it := all i ir
  have r : Rd_fun_d .range i i i w := by
    intro x
    change M.mem x w ↔ ∃ n, Rd_entry_d n x i
    exact ⟨fun h => (b.2 x h).imp fun n v => v.2,
      fun ⟨_,e⟩ => f.output_mem_of_pairMember e⟩
  exact rud .range i i i it it it w r

theorem gh_native_ready_above_omega {w R A S β T : M.Domain}
    (real : Baire_d J w R) (seed : Seed (M := M) A R S)
    (lev : Ja_d S β T) (tr : M.TransitiveSet T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st) :
    M.mem w β := by
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tr st ready
  have all : M.MemberSubset R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr R (tr S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))))
  have rw : Rd_closed_d T := plain_jensen_limit_rud Z lim lev
  exact (ht w).mpr ⟨gh_omega_mem_rud_of_all_reals Z real all rw, real.1.isOrdinal K⟩

theorem gh_native_jensen_omega_not_ready {w R A S T : M.Domain}
    (real : Baire_d J w R) (seed : Seed (M := M) A R S)
    (lev : Ja_d S w T) (tr : M.TransitiveSet T)
    (st : M.mem S T) : ¬ GhReadyAt (M := M) S T st :=
  fun ready => KP.mem_irrefl_d K w (gh_native_ready_above_omega Z real seed lev tr st ready)

#print axioms gh_native_ready_above_omega
#print axioms gh_native_jensen_omega_not_ready
end UltimateL.Intro.RankMarker
