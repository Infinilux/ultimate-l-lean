import LowHCConstructibleProjective
import UltimateL_WoodinGHNameSupport

namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z
theorem hc_seed_of_hc {w a b S : M.Domain}
    (hw:M.IsOmega w) (ac:Kh_counted_d w a) (bc:Kh_counted_d w b) (seed:Seed (M:=M) a b S) :
    Kh_counted_d w S := by
  obtain ⟨X,h,xt,ax,hf,hi⟩ := ac
  obtain ⟨Y,k,yt,by',kf,ki⟩ := bc
  obtain ⟨C,cu⟩ := KP.exists_unionOfTwo K X Y
  have ct : M.TransitiveSet C := fun u uc v vu =>
    (cu v).mpr (((cu u).mp uc).imp (fun ux=>xt u ux v vu) (fun uy=>yt u uy v vu))
  have cc := ZF.countable_union_two_l J Z hw
    ⟨h,fn0_function_l K hf,fun x y i xi yi=>hi x (hf.bound_l xi).1 y (hf.bound_l yi).1 i (hf.bound_l xi).2 xi yi⟩
    ⟨k,fn0_function_l K kf,fun x y i xi yi=>ki x (kf.bound_l xi).1 y (kf.bound_l yi).1 i (kf.bound_l xi).2 xi yi⟩ cu
  obtain ⟨p,pair,tc⟩ := seed
  have sub : M.MemberSubset p C := by
    intro t tp
    rcases (pair t).mp tp with rfl|rfl
    · exact (cu _).mpr (.inl ax)
    · exact (cu _).mpr (.inr by')
  obtain ⟨T,tt,tcount,_,pt⟩ := countable_transitive_insert Z hw ct cc sub
  exact gh_counted_subset Z hw tt tcount (tc.2.2 T tt pt)

theorem hc_real_seed {w z y S : M.Domain}
    (hw:M.IsOmega w) (zw:M.mem z w) (yreal:Fn0_d w w y) (seed:Seed (M:=M) z y S) :
    Kh_counted_d w S := by
  obtain ⟨wc,real⟩ := gh_counted_omega_reals Z hw
  exact hc_seed_of_hc Z hw (gh_hc_trans w wc z zw) (real y yreal) seed

#print axioms hc_seed_of_hc
#print axioms hc_real_seed
end UltimateL.RouteUniform
