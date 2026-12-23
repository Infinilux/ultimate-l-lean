import UltimateL_WoodinGHStepLarge

/-! Two successive strict decreases of the least disagreement, or
a concrete coordinate moved on one of the two returns. -/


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

set_option maxHeartbeats 8000000 in
set_predicate GhStepChain / ghStepChain_m
    (w B C Y T L f h q x α V E U D W P X Q) in M using Z, Z.1, K, J :=
  ⟪∃ m F k g c S H a R G d N A e M₀ A₁ r u,
    GhExitTape(w,q,x,α,V,m,F,k,g) ∧ GhHoldData(C,w,V,E,m,F,c,S,H) ∧
    GhHoldData(Y,w,U,D,m,F,a,R,G) ∧ GhHoldData(T,w,W,P,m,F,d,N,A) ∧
    GhHoldData(L,w,X,Q,m,F,e,M₀,A₁) ∧
    Ssat_d(V,S,E,F,m,k,g) ∧ ¬ Ssat_d(U,R,D,F,m,k,g) ∧
    GhStepAt(w,V,U,S,R,E,D,F,m,r,u) ∧
    (GhStepLarge(f,B,C,T,w,V,u) ∨ ∃ s ∈ r, ∃ t,
      GhStepAt(w,U,W,R,N,D,P,F,m,s,t) ∧ (¬ t ∈ C ∨ GhStepLarge(f,B,C,T,w,V,t)) ∧
      (GhStepLarge(h,C,Y,L,w,U,t) ∨ ∃ j ∈ s, ∃ v, GhStepAt(w,W,X,N,M₀,P,Q,F,m,j,v) ∧
        (¬ v ∈ Y ∨ GhStepLarge(h,C,Y,L,w,U,v))))⟫

include hw map rc tt rt in
set_option maxHeartbeats 6300000 in
theorem gh_step_chain (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (bb : Rd_entry_d B B f)
    (link : GhHullMap Z w L C Y h) (ry : Rd_closed_d Y) (cc : Rd_entry_d C C h)
    (tl : M.TransitiveSet L) (rl : Rd_closed_d L) (yt : M.MemberSubset Y T) (lt : M.MemberSubset T L)
    (base : GhCutFrame Z B w q x α X' E') (first : GhCutFrame Z C w q x α V E)
    (second : GhCutFrame Z Y w q y α U D) (third : GhCutFrame Z T w q x α W P)
    (fourth : GhCutFrame Z L w q y α X Q) (exit : GhExitAt Z w q x α V U E D i l) :
    GhStepChain Z w B C Y T L f h q x α V E U D W P X Q := by
  obtain ⟨m,F,k,g,c,S,H,a,R,G,r,u,tape,src,mid,yes,no,step⟩ :=
    gh_step_start Z hw rc map.1 link.1 ry link.2.2.1 first second exit
  obtain ⟨d,N,A,dst⟩ := gh_hold_table Z hw tt rt third tape
  obtain ⟨e,S',A₁,endTab⟩ := gh_hold_table Z hw tl rl fourth tape
  refine ⟨m,F,k,g,c,S,H,a,R,G,d,N,A,e,S',A₁,r,u,tape,src,mid,dst,endTab,yes,no,step,?_⟩
  obtain ⟨wb,_⟩ := gh_hold_domain Z base
  obtain ⟨wc,_,vc,rv,_⟩ := gh_hold_domain Z first
  obtain ⟨_,_,uy,ru,_⟩ := gh_hold_domain Z second
  have high {t} (m : GhHoldShift (M:=M) f B w V t) :=
    gh_step_large Z hw map tt tb wb bb (rv.transitive_l map.1 vc) m
  have later {t} (m : GhHoldShift (M:=M) h C w U t) :=
    gh_step_large Z hw link tl map.1 wc cc (ru.transitive_l link.1 uy) m
  rcases gh_step_leg Z hw map rc tt rt tb rb bb link.1 ry yt base first second third
      src mid dst step with moved|⟨s,t,sr,st,loc⟩
  · exact .inl (high moved)
  refine .inr ⟨s,sr,t,st,loc.imp_right high,?_⟩
  rcases gh_step_leg Z hw link ry tl rl map.1 rc cc tt rt lt first second third fourth
      mid dst endTab st with moved|⟨j,v,js,row,place⟩
  · exact .inl (later moved)
  exact .inr ⟨j,js,v,row,place.imp_right later⟩

#print axioms gh_step_chain
end UltimateL.Intro.RankMarker
