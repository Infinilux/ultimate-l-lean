import UltimateL_WoodinGHHoldAt

/-! A nested pair of frames shares the smaller assignment space.
No equality of the ambient rank calculations is used. -/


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

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

theorem gh_hold_domain (fr : GhCutFrame Z C w q y α V E) :
    M.mem w C ∧ M.mem α C ∧ M.mem V C ∧ Vr_d C α V ∧ GhRelativeAssignments Z C w V E := by
  obtain ⟨_,_,_,_,_,_,wc,_,vc,_,_,_,pair,_,rank,_,_,_,_,sp,_⟩ := fr
  exact ⟨wc,pair.1,vc,rank,sp⟩

theorem gh_hold_nested (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (tc : M.TransitiveSet C) (bc : M.MemberSubset B C)
    (first : GhCutFrame Z B w q x α U D) (second : GhCutFrame Z C w q y α V E) :
    M.MemberSubset U V ∧ M.MemberSubset D E ∧ GhStableSpace Z w U D ∧
      (∀ t, M.mem t V → ¬ M.mem t U → ¬ M.mem t B) := by
  obtain ⟨wb,_,ub,ru,ds⟩ := gh_hold_domain Z first
  obtain ⟨_,_,vc,rv,es⟩ := gh_hold_domain Z second
  have uv : M.MemberSubset U V :=
    fun t tu => gh_rich_rank_up Z tb tc ub vc ru rv tu (bc t (tb U ub t tu))
  have stable := gh_move_stable Z tb rb wb ub ds
  refine ⟨uv,fun a ad => (es.2 a (bc a (tb D ds.1 a ad))).mpr
    ((stable a ad).1.mono_target_l J uv),stable,?_⟩
  exact fun t tv tu mt => tu (gh_rich_rank_up Z tc tb vc ub rv ru tv mt)

include hw map rc tt rt in
theorem gh_hold_levels (first : GhCutFrame Z B w q x α U D)
    (second : GhCutFrame Z C w q y α V E) (third : GhCutFrame Z T w q z α W E') :
    Rd_entry_d V W f := by
  obtain ⟨_,ab,_⟩ := gh_hold_domain Z first
  obtain ⟨_,_,vc,rv,_⟩ := gh_hold_domain Z second
  obtain ⟨_,_,wt,rw,_⟩ := gh_hold_domain Z third
  exact gh_hold_rank Z hw map rc tt rt ab vc wt rv rw

#print axioms gh_hold_domain
#print axioms gh_hold_nested
#print axioms gh_hold_levels
end UltimateL.Intro.RankMarker
