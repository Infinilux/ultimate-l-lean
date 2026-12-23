import UltimateL_WoodinGHSeedReply

/-! A successful value inside the reply forces a strictly lower discrepancy. -/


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

include src top in
set_option maxHeartbeats 2300000 in
theorem gh_seed_lower (tab : GhHoldTable Z N w V' E' m F c' S' H')
    (rows : GhHoldTransfer Z h m F U Sy D V' S' E')
    (vw : M.MemberSubset V' W) (ep : M.MemberSubset E' P)
    (stable : GhStableSpace Z w V' E') (rm : M.mem r m) (bd : M.mem b D)
    (rd : Rd_entry_d r d F) (op : Sop_d J 3 d i j) (iw : M.mem i w) (jr : M.mem j r)
    (miss : ¬Ssat_d J U Sy D F m r b) (bz : Rd_entry_d b z h)
    (vn : M.mem v V') (up : Senv_update_d J z i v z') (pos : Ssat_d J W Sx P F m j z') :
    ∃ l t, M.mem l r ∧ GhStepAt Z w V' W S' Sx E' P F m l t := by
  obtain ⟨_,_,_,pr,_,_⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,sm,ev⟩ := gh_hold_contents Z tab
  obtain ⟨_,_,_,_,sx,ex⟩ := gh_hold_contents Z top
  obtain ⟨ze,iff⟩ := rows r rm b bd z bz
  have no : ¬Ssat_d J V' S' E' F m j z' :=
    fun hit => miss (iff.mpr ((ssat_exists_l J Z pr ev rd op ze).mpr ⟨v,z',vn,up,hit⟩))
  exact gh_step_minimum Z stable vw ep sm sx pr ev ex (pr.2.1.1.mem rm)
    (pr.2.1.1.transitive r rm) jr ((stable z ze).2 i iw v vn z' up) (fun eq => no (eq.mpr pos))

#print axioms gh_seed_lower
end UltimateL.Intro.RankMarker
