import UltimateL_WoodinGHCutMarking

/-! The collapse equation characterizes the first moment at which a point
can be marked. This calculation is valid with nonstandard ordinals. -/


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

variable {D R H i G p : M.Domain} (collapse : M.IsWellOrderCollapseFunction J H R X D)
    (range : M.IsRangeOf J a H) (oa : M.IsOrdinal a)

include Z collapse range oa in
theorem gh_cut_mark_iff (ia : M.mem i a) (pd : M.mem p D)
    (seen : ∀ x, M.mem x D → (GhCutSeen (M:=M) G x ↔ ∃ j, M.mem j i ∧ Rd_entry_d x j H)) :
    GhCutMark (M:=M) D R G p ↔ Rd_entry_d p i H := by
  obtain ⟨v,pv⟩ := (collapse.2.1 p).mp pd
  have va := (range v).mpr ⟨p,pv⟩
  have law := collapse.2.2.2 p pd v pv
  constructor
  · rintro ⟨new,prior⟩
    rcases oa.compare_eq_l Z.1 ia va with rfl|iv|vi
    · exact pv
    · obtain ⟨q,qd,qp,qi⟩ := (law i).mp iv
      obtain ⟨j,ji,qj⟩ := (seen q qd).mp (prior q qd qp)
      exact (KP.mem_irrefl_d K i (collapse.1.2 q j i qj qi ▸ ji)).elim
    exact (new ((seen p pd).mpr ⟨v,vi,pv⟩)).elim
  intro pi
  refine ⟨fun bad => ?_,fun q qd qp => ?_⟩
  · obtain ⟨j,ji,pj⟩ := (seen p pd).mp bad
    exact KP.mem_irrefl_d K i (collapse.1.2 p j i pj pi ▸ ji)
  obtain ⟨j,qj⟩ := (collapse.2.1 q).mp qd
  exact (seen q qd).mpr ⟨j,(collapse.2.2.2 p pd i pi j).mpr ⟨q,qd,qp,qj⟩,qj⟩

theorem gh_cut_scan_prior (oa : M.IsOrdinal a) (ia : M.mem i a)
    (fn : Fn0_d a B F) (cut : M.IsRestrictionOf J G F i)
    (old : ∀ j, M.mem j i → ∀ V, Rd_entry_d j V F → ∀ x, M.mem x D →
      (M.mem x V ↔ Rd_entry_d x j H)) (x : M.Domain) (xd : M.mem x D) :
    GhCutSeen (M:=M) G x ↔ ∃ j, M.mem j i ∧ Rd_entry_d x j H := by
  rw [gh_cut_seen]
  constructor
  · rintro ⟨j,V,jv,xv⟩
    obtain ⟨ji,h⟩ := (cut.2 j V).mp jv
    exact ⟨j,ji,(old j ji V h x xd).mp xv⟩
  rintro ⟨j,ji,xj⟩
  obtain ⟨V,_,jv⟩ := fn.2.1 j (oa.transitive i ia j ji)
  exact ⟨j,V,(cut.2 j V).mpr ⟨ji,jv⟩,(old j ji V jv x xd).mpr xj⟩

#print axioms gh_cut_mark_iff
#print axioms gh_cut_scan_prior
end UltimateL.Intro.RankMarker
