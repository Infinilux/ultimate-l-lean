import UltimateL_WoodinGHNestedChain
import UltimateL_WoodinGHClubBasis
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

/- At the countable-cofinality cut, the ordinal bound replaces the
V-rank bound in ClubPoint. We retain the complete native certificates
and successor witnesses as in ClubValues. -/
variable (lim : M.IsLimitOrdinal b) (lev : Ja_d (M:=M) S b C)
    (cl : ∀ i, M.mem i b → ∃ z, M.mem z b ∧ GhNestedTarget (M:=M) S i z)

include Z lim lev cl in
theorem gh_nested_ordinal_cut (ac : M.mem a C) (oa : M.IsOrdinal a) : M.mem a b := by
  obtain ⟨i,ib,X,jx,ax⟩ := (ja_limit_l S P₀ lim lev.2 a).mp ac
  obtain ⟨z,zb,_,Y,jy,bound,_⟩ := cl i ib
  obtain rfl := ja_value_unique_l S P₀ jy jx
  exact lim.1.transitive z zb a (bound a ax oa)

include Z lim lev cl in
theorem gh_nested_level_cert (tc : M.mem T C) (ab : M.mem a b) :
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
  obtain ⟨z,zb,_,U,ju,_,all⟩ := cl u ub
  have iu : M.MemberSubset i u := fun t ti => ou.transitive p pu t (ip t ti)
  have tu := ja_mono_l S P₀ iu jx ju T tx
  obtain ⟨D,jd,hit⟩ := all a au
  obtain ⟨Y,cert⟩ := hit T tu
  have sub := ja_mono_l S P₀ (lim.1.transitive z zb) jd lev.2
  exact ⟨Y,gh_club_cert_mono sub cert⟩


variable (tr : M.TransitiveSet S)
include Z lim lev cl tr in
theorem gh_nested_all_values (sc : M.mem S C) :
    AllJensenValues_d (M := rt_model_l C ⟨⟨S,sc⟩⟩) ⟨S,sc⟩ := by
  let ne : Nonempty {x : M.Domain // M.mem x C} := ⟨⟨S,sc⟩⟩
  have tc := ja_transitive_l S P₀ tr lev.2
  refine ⟨rfl,?_⟩
  intro T i oi
  have ib := gh_nested_ordinal_cut Z lim lev cl i.property ((gh_club_ord_abs Z tc ne i).mp oi)
  obtain ⟨Y,cert⟩ := gh_nested_level_cert Z lim lev cl T.property ib
  obtain ⟨y,_,h⟩ := gh_club_cert_native tc ne T i cert
  exact ⟨y,h⟩

include Z lim lev cl tr in
theorem gh_nested_jensen_ready (sc : M.mem S C) :
    JensenReady_d (M := rt_model_l C ⟨⟨S,sc⟩⟩) ⟨S,sc⟩ := by
  let ne : Nonempty {x : M.Domain // M.mem x C} := ⟨⟨S,sc⟩⟩
  let N := rt_model_l C ne
  let seed : N.Domain := ⟨S,sc⟩
  have tc := ja_transitive_l S P₀ tr lev.2
  have rc := plain_jensen_limit_rud Z lim lev
  have sub := ja_ordinal_subset_l P₀ tr lim.1 lev.2
  obtain ⟨e,eb,min⟩ := KP.mem_minimal_exists_d K lim.2.1
  refine ⟨⟨⟨e,sub e eb⟩,fun y ye => min y.val (lim.1.transitive e eb y.val ye) ye⟩,?_,?_⟩
  · intro i oi
    obtain ⟨H,hc,hs⟩ := rd_insert_closed_l K rc i.property i.property
    have suc : M.SuccessorOf H i.val := fun t => (hs t).trans (or_congr_right
      ⟨fun h => h ▸ (fun _ => Iff.rfl),Z.1.eq_of_same_members _ _⟩)
    exact ⟨⟨⟨H,hc⟩,(rt_successor_l tc ne Z.1 ⟨H,hc⟩ i).mpr suc⟩,
      (gh_nested_all_values Z lim lev cl tr sc).2 seed i oi⟩
  intro x
  obtain ⟨i,ib,X,jx,v⟩ := (ja_limit_l S P₀ lim lev.2 x.val).mp x.property
  let a : N.Domain := ⟨i,sub i ib⟩
  obtain ⟨Y,cert⟩ := gh_nested_level_cert Z lim lev cl sc ib
  have jy : Relative.Ja_value_d S i Y := cert.sound_l
  obtain rfl := ja_value_unique_l S P₀ jy jx
  obtain ⟨y,ey,h⟩ := gh_club_cert_native (φ := rc_value_s ja_op_s) tc ne seed a cert
  exact ⟨a,y,(gh_club_ord_abs Z tc ne a).mpr (lim.1.mem ib),h,
    show M.mem x.val y.val from ey.symm ▸ v⟩


variable {R : M.Domain}

include Z lim lev cl tr in
theorem gh_nested_values (real : Baire_d J w R) (wb : M.mem w b) (rs : M.mem R S) :
    ∃ sc : M.mem S C, GhReadyAt (M:=M) S C sc := by
  have sc := gh_club_seed_inside Z lim lev
  exact ⟨sc,gh_nested_jensen_ready Z lim lev cl tr sc,
    gh_nested_all_values Z lim lev cl tr sc,gh_club_basis_ready Z real lim tr lev wb rs sc⟩

#print axioms gh_nested_ordinal_cut
#print axioms gh_nested_level_cert
#print axioms gh_nested_all_values
#print axioms gh_nested_jensen_ready
#print axioms gh_nested_values
end UltimateL.Intro.RankMarker
