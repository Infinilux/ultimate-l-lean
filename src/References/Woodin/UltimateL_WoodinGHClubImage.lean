import UltimateL_WoodinGHClubStep

/-! Build the image of the whole range in one transitive layer by bounded
separation and certify the ordinary Jensen operator. -/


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

include Z in
theorem gh_club_image (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (xb : M.mem X B) (ρ : Env M 0)
    (all : ∀ x, M.mem x X → ∃ y, Si_cert_d B jh_step_s ρ x y) :
    ∃ Y, Si_cert_d C jh_step_s.image ρ X Y := by
  obtain ⟨Y,yc,read⟩ := si_bounded_image_l K rc tc bc tb (tc B bc X xb)
    (tb X xb) jh_step_s ρ
  obtain ⟨W,wc,tw,_,yw⟩ := rd_bounded_enclosed_l K rc bc tb yc (fun y h => ((read y).mp h).1)
  refine ⟨Y,si_image_l K rc bc tb ⟨W,wc,tw,yw⟩ jh_step_s ρ ?_ (fun y h => ((read y).mp h).2)⟩
  intro x hx
  obtain ⟨y,D,db,_,yd,m⟩ := all x hx
  exact ⟨y,(read y).mpr ⟨tb D db y yd,x,hx,D,db,m⟩,D,db,m⟩

include Z in
theorem gh_club_unary (rc : Rd_closed_d C) (ρ : Env M 0) (k : Rd_sym)
    (en : ∃ D, M.mem D C ∧ M.TransitiveSet D ∧ M.mem X D)
    (h : Rd_fun_d k X X X Y) :
    Si_cert_d C (rd_unary_s k) ρ X Y :=
  si_delta_l _ ρ (rd_fun_enclosed_l K rc en en en h)
    ((S1_binary.of_delta0_sat_l _ ρ X Y).mp ((rd_unary_sat_l K k ρ X Y).mpr h))

include Z in
theorem gh_club_jh_op {D : M.Domain} (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (db : M.MemberSubset D B)
    (td : M.TransitiveSet D) (rd : Rd_closed_d D) (fd : M.mem F D) (ρ : Env M 0)
    (all : ∀ x, M.mem x D → ∃ y, Si_cert_d B jh_step_s ρ x y) :
    ∃ Y, Si_cert_d C jh_op_s ρ F Y := by
  obtain ⟨R,rD,hr⟩ := rd.exists_l K .range fd fd fd
  have range := gh_club_unary Z rc ρ .range ⟨B,bc,tb,db F fd⟩ hr
  obtain ⟨A,img⟩ := gh_club_image Z tc rc bc tb (db R rD) ρ (fun x hx => all x (td R rD x hx))
  obtain ⟨Y,hY⟩ := rd_fun_exists_l K .union A A A
  have un := gh_club_unary Z rc ρ .union img.enclosed_l hY
  exact ⟨Y,si_comp_l K rc range (si_comp_l K rc img un)⟩

#print axioms gh_club_image
#print axioms gh_club_unary
#print axioms gh_club_jh_op
end UltimateL.Intro.RankMarker
