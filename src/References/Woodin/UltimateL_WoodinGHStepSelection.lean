import UltimateL_WoodinGHStepSeedFactor

/-! Fix a coordinate, its old value, a critical object and one trace before any fresh challenge. -/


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

set_option maxHeartbeats 5200000 in
set_predicate GhStepSelection / ghStepSelection_m (w C T f V u v b i n z p s H) in M using Z, Z.1, J :=
  ⟪i ∈ w ∧ n ∈ w ∧ ¬ (n = i) ∧ Senv_update_d(u,i,v,b) ∧ z ∈ V ∧
    rd_entry0_sat_l(n,z,u) ∧ rd_entry0_sat_l(n,z,b) ∧
    (∃ t, rd_entry0_sat_l(z,t,f) ∧ ¬ (z = t)) ∧ p ∈ V ∧
    (∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,p,w)) ∧
    GhStepSeed(C,T,f,z,p,s,H)⟫

include hw map tt in
set_option maxHeartbeats 4000000 in
theorem gh_step_selection (tb : M.TransitiveSet B) (wb : M.mem w B)
    (first : GhCutFrame Z C w q x α V E) (third : GhCutFrame Z T w q x α W P)
    (live : GhHoldLive Z f w q x α V U W E D P r u v b) :
    ∃ i n z p s H, M.mem s T ∧ GhStepSelection Z w C T f V u v b i n z p s H := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ue,_,
    _,i,_,u',b',_,_,iw,_,uu,_,_,_,bp,bp',up,up',_,yes,no⟩ := live
  have ne : b ≠ b' := by
    rintro rfl
    exact no yes
  obtain ⟨_,_,vc,rv,es⟩ := gh_hold_domain Z first
  obtain ⟨_,_,_,_,ps⟩ := gh_hold_domain Z third
  have fn b (h : M.mem b P) := (ps.2 b (tt P ps.1 b h)).mp h
  obtain ⟨n,z,t,nw,ni,zv,nz,zt,ne'⟩ :=
    gh_step_away Z hw map tt tb wb es ue uu (fn b bp) (fn b' bp') up up' ne
  obtain ⟨p,p',crit⟩ := gh_step_critical Z hw map tt zt ne'
  have h := crit
  obtain ⟨⟨K₀,tc,pk⟩,_,_,_,_,_,_,large⟩ := h
  have pv := tc.2.2 V (rv.transitive_l map.1 vc) zv p pk
  obtain ⟨s,H,st,seed⟩ := gh_step_seed Z tt crit
  exact ⟨i,n,z,p,s,H,st,iw,nw,fun e => ni (Z.1.eq_of_same_members n i e),up,zv,nz,
    (up.2 n z).mpr (.inr ⟨ni,nz⟩),⟨t,zt,fun e => ne' (Z.1.eq_of_same_members z t e)⟩,pv,
    large w (map.2.2.2.1 w wb) (fun j jw => map.2.2.2.1 j (tb w wb j jw)),seed⟩

include hw map in
set_option maxHeartbeats 3500000 in
theorem gh_step_selection_factor (src : GhHullMap Z w N B C k) (back : GhHullMap Z w T Y N h)
    (cy : M.MemberSubset C Y)
    (comm : ∀ a d z, Rd_entry_d a d k → Rd_entry_d d z h → Rd_entry_d a z f)
    (ts : Rd_entry_d t s h) (sel : GhStepSelection Z w C T f V u v b i n z p s H) :
    GhStepSelection Z w C N k V u v b i n z p t H := by
  obtain ⟨iw,nw,ni,up,zv,nz,nb,⟨z',zz,ne⟩,pv,big,seed⟩ := sel
  have ff := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have fk := (gh_echo_elem_inj Z (show GhEchoElem Z w C N k from src.2.2.2.2)).1
  have zc := ff.input_mem_of_pairMember zz
  obtain ⟨d,_,zd⟩ := fk.2.2 z zc
  refine ⟨iw,nw,ni,up,zv,nz,nb,⟨d,zd,?_⟩,pv,big,
    gh_step_seed_factor Z hw map src back cy comm ts seed⟩
  intro eq
  obtain rfl := Z.1.eq_of_same_members z d eq
  obtain rfl := ff.1.2 z z' z zz (comm z z z zd (back.2.2.2.1 z (cy z zc)))
  exact ne (fun _ => Iff.rfl)

#print axioms gh_step_selection
#print axioms gh_step_selection_factor
end UltimateL.Intro.RankMarker
