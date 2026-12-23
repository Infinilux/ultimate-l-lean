import UltimateL_WoodinGHStepDerivation

/-! The descending instructions for the same first competitor can be
exhibited above every given HC challenge. -/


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

variable (φ : Formula 1 2)

include hw rc in
set_option maxHeartbeats 5100000 in
theorem gh_step_actual (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (tc : M.TransitiveSet C)
    (base : GhCutFrame Z B w q x α X' E') (first : GhCutFrame Z C w q x α V E)
    (ch : Kh_counted_d w C) (bc : M.mem B C)
    (ret : GhHoldReturn Z φ B C w q x y α V E r u) :
    ∃ Y U D, Kh_counted_d w Y ∧ M.mem C Y ∧ GhCutFrame Z Y w q y α U D ∧
      ∀ a, Kh_counted_d w a → ∃ T W P L X Q f h, Kh_counted_d w T ∧
        Kh_counted_d w L ∧ M.mem a T ∧ M.mem Y T ∧ M.mem T L ∧
        GhHullMap Z w T B C f ∧ GhHullMap Z w L C Y h ∧
        GhCutFrame Z T w q x α W P ∧ GhCutFrame Z L w q y α X Q ∧
        GhStepChain Z w B C Y T L f h q x α V E U D W P X Q := by
  obtain ⟨Y,U,D,_,_,yh,ty,ry,cy,second,_,_,hit,more⟩ := ret
  refine ⟨Y,U,D,yh,cy,second,?_⟩
  intro a ah
  obtain ⟨T,W,P,f,th,_,at',yt,arr,rT,third,_,_,L,X,Q,h,_,_,lh,_,link,rL,fourth,_⟩ := more a ah
  obtain ⟨tt,_,_,_,_,emb,_,_,_,bb,keep⟩ := arr
  obtain ⟨tl,_,lt,_,_,emb',_,_,_,cc,keep'⟩ := link
  have lift : GhHullMap Z w T B C f := ⟨tc,gh_thin_small Z hw ch,tc B bc,keep,emb⟩
  have lift' : GhHullMap Z w L C Y h := ⟨ty,gh_thin_small Z hw yh,ty C cy,keep',emb'⟩
  exact ⟨T,W,P,L,X,Q,f,h,th,lh,at',yt,lt,lift,lift',third,fourth,
    gh_step_chain Z hw lift rc tt rT tb rb bb lift' ry cc tl rL (tt Y yt) (tl T lt)
      base first second third fourth (gh_hold_exit Z hit).1⟩

#print axioms gh_step_actual
end UltimateL.Intro.RankMarker
