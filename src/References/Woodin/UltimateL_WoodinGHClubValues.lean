import UltimateL_WoodinGHClubNative

/-! The level computes all seed changes with its own witnesses, has successors,
and is the union of the stages for its distinguished seed. -/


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

variable (tr : M.TransitiveSet S)

include Z lim lev in
theorem gh_club_seed_inside : M.mem S C := by
  obtain ⟨e,eb,min⟩ := KP.mem_minimal_exists_d K lim.2.1
  obtain ⟨E,je⟩ := ja_value_exists_l S P₀ e
  have eq := ja_zero_l S P₀ (fun i ie => min i (lim.1.transitive e eb i ie) ie) je
  exact eq ▸ ja_mem_l S P₀ eb je lev.2

include lim lev cl tr in
theorem gh_club_all_values (sc : M.mem S C) :
    AllJensenValues_d (M := rt_model_l C ⟨⟨S,sc⟩⟩) ⟨S,sc⟩ := by
  let ne : Nonempty {x : M.Domain // M.mem x C} := ⟨⟨S,sc⟩⟩
  have tc := ja_transitive_l S P₀ tr lev.2
  refine ⟨rfl,?_⟩
  intro T i oi
  have ib := gh_club_ordinal_cut Z lim lev cl i.property ((gh_club_ord_abs Z tc ne i).mp oi)
  obtain ⟨Y,cert⟩ := gh_club_level_cert Z lim lev cl T.property ib
  obtain ⟨y,_,h⟩ := gh_club_cert_native tc ne T i cert
  exact ⟨y,h⟩

include lim lev cl tr in
theorem gh_club_jensen_ready (sc : M.mem S C) :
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
      (gh_club_all_values Z lim lev cl tr sc).2 seed i oi⟩
  intro x
  obtain ⟨i,ib,X,jx,v⟩ := (ja_limit_l S P₀ lim lev.2 x.val).mp x.property
  let a : N.Domain := ⟨i,sub i ib⟩
  obtain ⟨Y,cert⟩ := gh_club_level_cert Z lim lev cl sc ib
  have jy : Relative.Ja_value_d S i Y := cert.sound_l
  obtain rfl := ja_value_unique_l S P₀ jy jx
  obtain ⟨y,ey,h⟩ := gh_club_cert_native (φ := rc_value_s ja_op_s) tc ne seed a cert
  exact ⟨a,y,(gh_club_ord_abs Z tc ne a).mpr (lim.1.mem ib),h,
    show M.mem x.val y.val from ey.symm ▸ v⟩

#print axioms gh_club_seed_inside
#print axioms gh_club_all_values
#print axioms gh_club_jensen_ready
end UltimateL.Intro.RankMarker
