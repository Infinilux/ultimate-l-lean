import UltimateL_WoodinGHSeedLower

/-! A witness that stays in the reply gives two measures and a smaller row with no local witness. -/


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

variable {cy Sy Hy cx Sx Hx : M.Domain}
variable (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a)
variable (inside : ∀ a, Kh_counted_d w a → M.mem a T)
variable (tc : M.TransitiveSet C) (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y)
variable (ry : Rd_closed_d Y) (cY : M.mem C Y)
variable (base : GhCutFrame Z C w q x α V E) (rival : GhCutFrame Z Y w q y α U D)
variable (global : GhCutFrame Z T w q x α W P) (tape : GhExitTape Z w q x α V m F k g)
variable (src : GhHoldTable Z Y w U D m F cy Sy Hy) (top : GhHoldTable Z T w W P m F cx Sx Hx)
variable (cut : GhHoldRivalUniform Z H w C Y q y U D Sy W P Sx m F r A)
variable (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
variable (step : GhEchoArrow Z true w y C Y q A N q h)

set_option maxHeartbeats 4500000 in
set_predicate GhSeedDescent / ghSeedDescent_m (w Y h U D v V' W S' Sx E' P F m r) in M
    using J, Z, Z.1 :=
  ⟪(∃ X, GhSeedCertified(w,Y,h,U,v,X)) ∧ ∃ l t Q,
    l ∈ r ∧ GhStepAt(w,V',W,S',Sx,E',P,F,m,l,t) ∧ GhSeedCertified(w,Y,h,D,t,Q)⟫

include hw rc tt hc inside tc yh ty ry cY base rival global tape src top cut nh hh step in
set_option maxHeartbeats 3600000 in
theorem gh_seed_descent
    (rm : M.mem r m) (bd : M.mem b D) (rd : Rd_entry_d r d F) (op : Sop_d J 3 d i j)
    (iw : M.mem i w) (jr : M.mem j r) (miss : ¬Ssat_d J U Sy D F m r b)
    (out : GhHoldRivalOutside Z w C Y q y U W P Sx m F b i j A)
    (bz : Rd_entry_d b z h) :
    ∃ V' E' c' S' H', GhHullMap Z w N C Y h ∧ Rd_closed_d N ∧ GhCutFrame Z N w q y α V' E' ∧
      Rd_entry_d U V' h ∧ Rd_entry_d D E' h ∧ GhHoldTable Z N w V' E' m F c' S' H' ∧
      (∀ t, M.mem t W → ¬M.mem t V' → ¬M.mem t N) ∧
      ∀ v z', M.mem v W → Senv_update_d J z i v z' → Ssat_d J W Sx P F m j z' →
        ¬M.mem v N ∨ GhSeedDescent Z w Y h U D v V' W S' Sx E' P F m r := by
  obtain ⟨V',E',c',S',H',lift,rn,nf,uv,de,tab,rows⟩ :=
    gh_seed_reply Z hw rc tc yh ty ry cY base rival tape src step
  have tn := step.1
  obtain ⟨vw,ep,stable,no⟩ := gh_hold_nested Z tn rn tt (tt N (inside N nh)) nf global
  refine ⟨V',E',c',S',H',lift,rn,nf,uv,de,tab,no,?_⟩
  intro v z' vw' up pos
  by_cases vn : M.mem v N
  · have vv : M.mem v V' := Classical.byContradiction fun bad => no v vw' bad vn
    have wc := (gh_hold_domain Z base).1
    obtain ⟨l,t,lr,diff⟩ :=
      gh_seed_lower Z src top tab rows vw ep stable rm bd rd op iw jr miss bz vv up pos
    obtain ⟨Q,qt⟩ := gh_seed_certified Z hw lift ry tn tc wc de diff.2.1
      (gh_seed_off_range Z hc cut nh hh step ep rows lr diff)
    exact .inr ⟨gh_seed_certified Z hw lift ry tn tc wc uv vv
      (out N h z nh hh step bz v z' up pos),l,t,Q,lr,diff,qt⟩
  exact .inl vn

#print axioms gh_seed_descent
end UltimateL.Intro.RankMarker
