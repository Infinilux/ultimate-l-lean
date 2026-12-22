import UltimateL_WoodinGHSectionThread

/-! Concentration and coherence are closed tests on a real and a
second real reading a sequence of measures. Joint completeness is
deliberately kept out of the finite test. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R θ P Q H I T D L F N x y s t n m i U V X : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (idx : Fseq_space_d J w w I)

set_predicate GhExtendsPair / ghExtendsPair_m (w P Q T F s t) in M :=
  ⟪∃ x y N, Fn0_d(w,w,x) ∧ Fn0_d(w,w,y) ∧ s ⊆ x ∧ t ⊆ y ∧ GhAt(w,y,F,N) ∧
    GhCoherentLaw(P,N) ∧ GhSectionLaw(w,P,Q,T,x,N)⟫

include Z in
theorem gh_pool_guard (w P Q T F I : M.Domain) :
    ∃ B, ∀ s t, Rd_entry_d s t B ↔ M.mem s I ∧ M.mem t I ∧
      GhExtendsPair (M := M) w P Q T F s t := by
  obtainₛ B,_rel,h := ⟪s,t ∈ I | GhExtendsPair(w,P,Q,T,F,s,t)⟫ using J
  exact ⟨B,h⟩

variable {B : M.Domain}
    (guard : ∀ s t, Rd_entry_d s t B ↔ M.mem s I ∧ M.mem t I ∧
      GhExtendsPair (M := M) w P Q T F s t)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (hit : GhClosedPair (M := M) w B x y)
    (atY : GhAt (M := M) w y F N)

include idx guard xf yf atY in
theorem gh_guard_pair (coh : GhCoherentLaw (M := M) P N)
    (sec : GhSectionLaw (M := M) w P Q T x N) :
    GhClosedPair (M := M) w B x y := by
  intro n s t nw sf sx tf ty
  exact (guard s t).mpr ⟨(idx s).mpr ⟨n,nw,fn0_function_l K sf⟩,
    (idx t).mpr ⟨n,nw,fn0_function_l K tf⟩,x,y,N,xf,yf,sx,ty,atY,coh,sec⟩

include Z hw guard xf yf hit atY in
theorem gh_guard_coherent : GhCoherentLaw (M := M) P N := by
  intro n m U V nu mv sub
  obtain ⟨nw,a,af,ay,au⟩ := (atY n U).mp nu
  obtain ⟨mw,t,tf,ty,tv⟩ := (atY m V).mp mv
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) mw
  have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
  obtain ⟨_,v,H',_,_,_,vt,read,coh,_⟩ :=
    ((guard s t).mp (hit m s t mw (fn0_of_function_l K sf) sx tf ty)).2.2
  have cut := gh_word_cut Z af tf (fn0_function_l K yf).1 ay ty sub
  exact coh n m U V ((read n U).mpr ⟨nw,a,af,fun i ia => vt i (cut i ia),au⟩)
    ((read m V).mpr ⟨mw,t,tf,vt,tv⟩) sub

include Z hw guard xf yf hit atY in
theorem gh_guard_sections : GhSectionLaw (M := M) w P Q T x N := by
  intro n nw
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
  obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) nw
  have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
  have ty := (ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp tc
  obtain ⟨u,v,H',uf,vf,su,tv,read,_,sec⟩ :=
    ((guard s t).mp (hit n s t nw (fn0_of_function_l K sf) sx (fn0_of_function_l K tf) ty)).2.2
  obtain ⟨E,U,X,a,nu,eu,xs,af,au,law⟩ := sec n nw
  obtain ⟨_,b,bf,bv,bu⟩ := (read n U).mp nu
  have sa := gh_word_cut Z af (fn0_of_function_l K sf) (fn0_function_l K uf).1 au su (fun _ h => h)
  have tb := gh_word_cut Z bf (fn0_of_function_l K tf) (fn0_function_l K vf).1 bv tv (fun _ h => h)
  exact ⟨E,U,X,a,(atY n U).mpr ⟨nw,b,bf,fun i ib => ty i (tb i ib),bu⟩,
    eu,xs,af,fun i ia => sx i (sa i ia),law⟩

#print axioms gh_pool_guard
#print axioms gh_guard_pair
#print axioms gh_guard_coherent
#print axioms gh_guard_sections
end UltimateL.Intro.RankMarker
