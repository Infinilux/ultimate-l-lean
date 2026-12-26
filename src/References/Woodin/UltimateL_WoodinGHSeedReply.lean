import UltimateL_WoodinGHSeedSpace
import UltimateL_WoodinGHHoldRivalUniform
import UltimateL_WoodinGHStepMinimum

/-! The very same reply transfers the rank domain and the entire assignment domain. -/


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

include hw rc tc yh ty ry cY base rival tape src step in
set_option maxHeartbeats 3000000 in
theorem gh_seed_reply :
    ∃ V' E' c' S' H', GhHullMap Z w N C Y h ∧ Rd_closed_d N ∧
      GhCutFrame Z N w q y α V' E' ∧ Rd_entry_d U V' h ∧ Rd_entry_d D E' h ∧
      GhHoldTable Z N w V' E' m F c' S' H' ∧ GhHoldTransfer Z h m F U Sy D V' S' E' := by
  have arrow := step
  obtain ⟨tn,_,_,_,_,el,_,_,fw,_,keep⟩ := arrow
  have lift : GhHullMap Z w N C Y h := ⟨ty,gh_thin_small Z hw yh,ty C cY,keep,el⟩
  have wy := (gh_hold_domain Z rival).1
  have source := (gh_cut_frames Z ty ry hw wy).mpr ⟨α,U,D,rival⟩
  let p : Formula 1 2 := .conj ghMoveRud decode
  have cl : p.FreeClosed := ⟨gh_move_rud_closed,decode_closed⟩
  have root : GhMovePoint (M:=M) p Y q y := (gh_move_with_rud Z decode ty).mpr ⟨ry,source⟩
  obtain ⟨rn,dec⟩ := (gh_move_with_rud Z decode tn).mp
    (gh_echo_image Z hw p cl true yh ty cY step root)
  have wn := (gh_echo_elem_inj Z el).1.output_mem_of_pairMember fw
  obtain ⟨β,V',E',nf⟩ := (gh_cut_frames Z tn rn hw wn).mp dec
  obtain rfl := gh_move_height Z base nf
  obtain ⟨c',S',H',tab⟩ := gh_hold_table Z hw tn rn nf tape
  have uv := gh_hold_levels Z hw lift ry tn rn base rival nf
  have de := gh_seed_space Z hw lift tn fw uv
    (gh_hold_domain Z rival).2.2.2.2 (gh_hold_domain Z nf).2.2.2.2
  exact ⟨V',E',c',S',H',lift,rn,nf,uv,de,tab,
    gh_hold_transfer Z hw lift ry tn rn tc rc (gh_hold_domain Z base).1 src tab uv⟩

include hc cut nh hh step in
theorem gh_seed_off_range (ep : M.MemberSubset E' P)
    (rows : GhHoldTransfer Z h m F U Sy D V' S' E')
    (lr : M.mem l r) (diff : GhStepAt Z w V' W S' Sx E' P F m l t) :
    ∀ a, M.mem a D → ¬Rd_entry_d a t h := by
  intro a ad at'
  obtain ⟨tn,yn,an,oq,_,el,hq,hy,fw,hC,fix⟩ := step
  have off : GhHoldRivalOffer Z H w C Y q y A a t :=
    ⟨N,(hc N).mpr nh,h,(hc h).mpr hh,tn,yn,an,oq,el,hq,hy,fw,hC,fix,at'⟩
  obtain ⟨lm,te,no,yes,_⟩ := diff
  exact no ((rows l lm a ad t at').2.mp ((cut l lr a ad t (ep t te) off).mpr yes))

#print axioms gh_seed_reply
#print axioms gh_seed_off_range
end UltimateL.Intro.RankMarker
