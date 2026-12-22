import UltimateL_WoodinGHScottMap

/-! The image of the collapse contains every ordinal. A least
ordinal moved down would have a still smaller such image. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {κ U : M.Domain} (choice : GhAlmostChoice Z κ U)
    (ultra : Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l J (And.left ultra) Z

open UltimateL.Sealing
variable (e : FullMap (N) M) (val : ∀ s : Nu_rep_m J κ,
    GhNuValue (M := M) κ U s.graph (e.map (nu_class_l J ultra.1 s)))

set_predicate GhShift / ghShift_m (κ U x y) in M using Z.1 :=
  ⟪∃ f, (∀ i ∈ κ, rd_entry0_sat_l(i,x,f)) ∧ GhNuValue(κ,U,f,y)⟫

include choice val in
theorem gh_shift_iff {x y : M.Domain} :
    GhShift (M := M) κ U x y ↔ ∃ p, Nu_image_d J ultra.1 x p ∧ e.map p = y := by
  constructor
  · rintro ⟨f,c,v⟩
    obtain ⟨s,rfl⟩ := gh_nu_rep Z v
    exact ⟨_,⟨s,c,rfl⟩,(gh_nu_compare Z ultra (gh_nu_correct Z choice ultra _) (val s) v).mp rfl⟩
  · rintro ⟨_,⟨s,c,rfl⟩,rfl⟩
    exact ⟨s.graph,c,val s⟩

include choice e in
theorem gh_nu_ord {a : M.Domain} {p : (N).Domain}
    (o : M.IsOrdinal a) (im : Nu_image_d J ultra.1 a p) : M.IsOrdinal (e.map p) := by
  let L := ZF.modelsKP (gh_nu_zf Z choice ultra)
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  let η : Env (N) 1 := ⟨fun _ => p,fun _ => p⟩
  exact (KP.kp_ord_image_l L K e.map e.inj e.full).mp ((KP.ord0_sat_l L η .newest).mp
    ((gh_nu_project Z choice ultra (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) ρ η
      (fun _ => im)).mpr ((KP.ord0_sat_l K ρ .newest).mpr o)))

include choice val in
theorem gh_nu_covers_ord {a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ p, e.map p = a := by
  obtain ⟨p,im⟩ := nu_image_total_l J ultra.1 Z a
  rcases Structure.IsOrdinal.trichotomy Z.1 oa (gh_nu_ord Z choice ultra e oa im)
      (KP.difference_exists_d K) (KP.intersection_exists_d K a (e.map p)) with eq | lt | gt
  · exact ⟨p,(Z.1.eq_of_same_members _ _ eq).symm⟩
  · obtain ⟨r,_,h⟩ := (e.full p a).mp lt
    exact ⟨r,h⟩
  obtain ⟨V,tc⟩ := ZF.tc_exists_l J Z a
  obtainₛ B,read := ⟪x ∈ V | ∃ y ∈ x, GhShift(κ,U,x,y)⟫
  obtain ⟨x,xb,min⟩ := KP.mem_minimal_exists_d K
    ⟨a,(read a).mpr ⟨tc.2.1,_,gt,(gh_shift_iff Z choice ultra e val).mpr ⟨p,im,rfl⟩⟩⟩
  obtain ⟨xv,y,yx,h⟩ := (read x).mp xb
  obtain ⟨q,iq,rfl⟩ := (gh_shift_iff Z choice ultra e val).mp h
  obtain ⟨r,ir⟩ := nu_image_total_l J ultra.1 Z (e.map q)
  have ry := e.mem.mpr ((nu_image_member_l J ultra.1 ultra.2.1 ir iq).mpr yx)
  exact (min _ ((read _).mpr ⟨tc.1 x xv _ yx,_,ry,
    (gh_shift_iff Z choice ultra e val).mpr ⟨r,ir,rfl⟩⟩) yx).elim

#print axioms gh_shift_iff
#print axioms gh_nu_ord
#print axioms gh_nu_covers_ord
end UltimateL.Intro.RankMarker
