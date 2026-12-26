import UltimateL_WoodinGHStepAway

/-! The active child of the collaborator's comparison identifies
a genuinely different input with an internally large transitive closure. -/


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

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

set_option maxHeartbeats 4800000 in
set_predicate GhStepFocus / ghStepFocus_m (f B C T w V u v b i n p) in M using Z, Z.1, J :=
  ⟪i ∈ w ∧ n ∈ w ∧ ¬ (n = i) ∧ Senv_update_d(u,i,v,b) ∧
    ∃ z ∈ V, ∃ t p', rd_entry0_sat_l(n,z,u) ∧ rd_entry0_sat_l(n,z,b) ∧
      rd_entry0_sat_l(z,t,f) ∧ ¬ (z = t) ∧ p ∈ V ∧ GhStepCritical(C,T,f,z,p,p') ∧
      (∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,p,w)) ∧
      (∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,p,B))⟫

set_predicate GhStepActive / ghStepActive_m (f B C T w V u v b) in M using Z, Z.1, J :=
  ⟪∃ i n p, GhStepFocus(f,B,C,T,w,V,u,v,b,i,n,p)⟫

include hw map tt in
set_option maxHeartbeats 3800000 in
theorem gh_step_focus (tb : M.TransitiveSet B) (bb : Rd_entry_d B B f) (wb : M.mem w B)
    (first : GhCutFrame Z C w q x α V E) (third : GhCutFrame Z T w q x α W P)
    (ue : M.mem u E) (iw : M.mem i w) (uu : Rd_entry_d u u' f)
    (bp : M.mem b P) (bp' : M.mem b' P)
    (up : Senv_update_d J u i v b) (up' : Senv_update_d J u' i v b') (ne : b ≠ b') :
    ∃ n p, M.mem n w ∧ M.mem p V ∧ GhStepFocus Z f B C T w V u v b i n p := by
  obtain ⟨_,_,vc,rv,es⟩ := gh_hold_domain Z first
  obtain ⟨_,_,_,_,ps⟩ := gh_hold_domain Z third
  have fn b (h : M.mem b P) := (ps.2 b (tt P ps.1 b h)).mp h
  obtain ⟨n,z,t,nw,ni,zv,nz,zt,ne'⟩ :=
    gh_step_away Z hw map tt tb wb es ue uu (fn b bp) (fn b' bp') up up' ne
  obtain ⟨p,p',crit⟩ := gh_step_critical Z hw map tt zt ne'
  have h := crit
  obtain ⟨⟨K₀,tc,pk⟩,_,_,_,_,_,_,large⟩ := h
  have pv := tc.2.2 V (rv.transitive_l map.1 vc) zv p pk
  exact ⟨n,p,nw,pv,iw,nw,fun s => ni (Z.1.eq_of_same_members n i s),up,z,zv,t,p',nz,
    (up.2 n z).mpr (.inr ⟨ni,nz⟩),zt,fun s => ne' (Z.1.eq_of_same_members z t s),
    pv,crit,
    large w (map.2.2.2.1 w wb) (fun j jw => map.2.2.2.1 j (tb w wb j jw)),
    large B bb map.2.2.2.1⟩

include hw map tt in
set_option maxHeartbeats 3800000 in
theorem gh_step_live (tb : M.TransitiveSet B) (bb : Rd_entry_d B B f) (wb : M.mem w B)
    (first : GhCutFrame Z C w q x α V E) (third : GhCutFrame Z T w q x α W P)
    (live : GhHoldLive Z f w q x α V U W E D P r u v b) :
    GhStepActive Z f B C T w V u v b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ue,_,
    _,i,_,u',b',_,_,iw,_,uu,_,_,_,bp,bp',up,up',_,yes,no⟩ := live
  have ne : b ≠ b' := by
    rintro rfl
    exact no yes
  obtain ⟨n,p,_,_,focus⟩ :=
    gh_step_focus Z hw map tt tb bb wb first third ue iw uu bp bp' up up' ne
  exact ⟨i,n,p,focus⟩

#print axioms gh_step_live
#print axioms gh_step_focus
end UltimateL.Intro.RankMarker
