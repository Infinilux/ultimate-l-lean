import UltimateL_WoodinGHClubTargets

/-! At a closure point the height is exact, and the layer contains the recursion
certificates for all of its seeds and ordinals. -/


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

variable (lim : M.IsLimitOrdinal b) (lev : Ja_d (M:=M) S b C)
    (cl : ∀ i, M.mem i b → ∃ z, M.mem z b ∧ GhClubTarget Z S i z)

include lim lev cl in
theorem gh_club_ordinal_cut (ac : M.mem a C) (oa : M.IsOrdinal a) : M.mem a b := by
  obtain ⟨i,ib,X,jx,ax⟩ := (ja_limit_l S P₀ lim lev.2 a).mp ac
  obtain ⟨z,zb,⟨d,dz,Y,V,jy,rank,yv⟩,_⟩ := cl i ib
  obtain rfl := ja_value_unique_l S P₀ jy jx
  have av := v_transitive_l J rank _ yv a ax
  exact lim.1.transitive _ (lim.1.transitive z zb _ dz) a (ZF.v_ordinal_height_l Z rank oa av)

include lim lev cl in
theorem gh_club_level_cert (tc : M.mem T C) (ab : M.mem a b) :
    ∃ Y, Si_cert_d C (rc_value_s ja_op_s) (ja_env_l T) a Y := by
  obtain ⟨i,ib,X,jx,tx⟩ := (ja_limit_l S P₀ lim lev.2 T).mp tc
  obtain ⟨p,pb,ip,ap⟩ := gh_max_nat Z lim.1 ib ab
  obtain ⟨u,ub,pu⟩ := lim.2.2 p pb
  have ou := lim.1.mem ub
  have au : M.mem a u := by
    rcases lim.1.compare_eq_l Z.1 ab pb with e|h|h
    · exact e.symm ▸ pu
    · exact ou.transitive p pu _ h
    · exact (KP.mem_irrefl_d K p (ap p h)).elim
  obtain ⟨z,zb,_,e,ez,U,ju,all⟩ := cl u ub
  have iu : M.MemberSubset i u := fun t ti => ou.transitive p pu t (ip t ti)
  have tu := ja_mono_l S P₀ iu jx ju T tx
  obtain ⟨D,jd,hit⟩ := all a au
  obtain ⟨Y,cert⟩ := hit T tu
  have sub := ja_mono_l S P₀ (lim.1.transitive e (lim.1.transitive z zb e ez)) jd lev.2
  exact ⟨Y,gh_club_cert_mono sub cert⟩

#print axioms gh_club_ordinal_cut
#print axioms gh_club_level_cert
end UltimateL.Intro.RankMarker
