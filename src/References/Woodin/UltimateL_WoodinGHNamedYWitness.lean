import UltimateL_WoodinGHNamedOrigin

/-! In the matched cofinal alternative, one actual old y-parent and one
successful old y-witness work in every selected square. The y-image of
that single witness succeeds and is outside the x image for that square.
The witness is computed, not postulated as a preimage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T Y q x y α e V R E m F k g s a U S D A : M.Domain}
variable {N K₁ f back L W P U' D' YK cy G d i j b : M.Domain}
local_alias "Sq" => GhNamedSquare Z H w B C T Y q x y α e V E m F
local_alias "Bi" => GhBiImage Z H w B C T Y q x y α e V E m F A

private theorem y_table (hw : M.IsOmega w) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (cyY : M.mem C Y)
    (first : GhCutFrame Z C w q x α V E) (second : GhCutFrame Z Y w q y α U D)
    (src : GhHoldTable Z Y w U D m F cy S G) (tape : GhExitTape Z w q x α V m F k g)
    (sq : Sq N K₁ f back L W P U' D' YK) :
    GhHullMap Z w K₁ C Y L ∧ M.TransitiveSet K₁ ∧ Rd_closed_d K₁ ∧ M.mem U' K₁ ∧
      Rd_entry_d U U' L ∧ GhHoldTransfer Z L m F U S D U' YK D' := by
  obtain ⟨_,_,_,_,_,_,arrow,_,rk,_,frame,_,_,_,_,_,_,mk,_⟩ := sq
  obtain ⟨tk,_,_,_,el,_,_,_,_,fix⟩ := arrow
  have ym : GhHullMap Z w K₁ C Y L := ⟨ty,gh_thin_small Z hw yh,ty C cyY,fix,el⟩
  have next := (gh_hold_frame Z hw rk tk).mp frame
  have img := gh_hold_levels Z hw ym ry tk rk first second next
  obtain ⟨c',S',G',dst⟩ := gh_hold_table Z hw tk rk next tape
  obtain ⟨_,_,_,_,mk',_⟩ := gh_hold_contents Z dst
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 mk mk'
  exact ⟨ym,tk,rk,(gh_hold_domain Z next).2.2.1,img,
    gh_hold_transfer Z hw ym ry tk rk tc rc (gh_hold_domain Z first).1 src dst img⟩

set_option maxHeartbeats 6500000 in
theorem gh_named_y_witness (hw : M.IsOmega w) (hc : ∀ t, M.mem t H ↔ Kh_counted_d w t)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (tb : M.TransitiveSet B) (wb : M.mem w B)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (cyY : M.mem C Y)
    (first : GhCutFrame Z C w q x α V E) (second : GhCutFrame Z Y w q y α U D)
    {cx G₀ : M.Domain} (xTab : GhHoldTable Z C w V E m F cx R G₀)
    (src : GhHoldTable Z Y w U D m F cy S G) (tape : GhExitTape Z w q x α V m F k g)
    (sm : M.mem s m) (ae : M.mem a E) (bd : M.mem b D)
    (rd : Rd_entry_d s d F) (op : Sop_d J 3 d i j) (iw : M.mem i w) (js : M.mem j s)
    (no : ¬Ssat_d J V R E F m s a)
    (uniform : GhNamedUniform Z H w B C T Y q x y α e V R E m F s A)
    (origin : ∀ goal, M.mem goal H → Bi goal s a b) :
    ∃ z h, M.mem z U ∧ Senv_update_d J b i z h ∧ Ssat_d J U S D F m j h ∧
      ∀ goal, Kh_counted_d w goal → ∃ N K₁ f back L W P U' D' YK a' z' h',
        M.mem goal N ∧ M.mem A N ∧ Sq N K₁ f back L W P U' D' YK ∧
        Rd_entry_d a a' f ∧ Rd_entry_d b a' L ∧ Rd_entry_d z z' L ∧ Rd_entry_d h h' L ∧
        Senv_update_d J a' i z' h' ∧ Ssat_d J U' YK D' F m j h' ∧ M.mem z' U' ∧
        Kh_counted_d w z' ∧ ∀ t, M.mem t V → ¬Rd_entry_d t z' f := by
  obtain ⟨N,K₁,f,back,L,W,P,U',D',YK,a',_,_,sq,_,ba,yes⟩ := origin w ((hc w).mpr (gh_counted_omega_reals Z hw).1)
  obtain ⟨_,_,_,_,_,rows⟩ := y_table Z hw tc rc yh ty ry cyY first second src tape sq
  obtain ⟨_,_,_,pr,_,ev⟩ := gh_hold_contents Z src
  obtain ⟨z,h,zu,put,ok⟩ := (ssat_exists_l J Z pr ev rd op bd).mp ((rows s sm b bd a' ba).2.mpr yes)
  refine ⟨z,h,zu,put,ok,?_⟩
  intro goal gh
  obtain ⟨N,K₁,f,back,L,W,P,U',D',YK,a',gn,an,sq,fa,la,_⟩ := origin goal ((hc goal).mpr gh)
  obtain ⟨ym,tk,rk,uk,img,rows⟩ := y_table Z hw tc rc yh ty ry cyY first second src tape sq
  have ii := ym.2.2.2.1 i (tc w (gh_hold_domain Z first).1 i iw)
  obtain ⟨z',h',ez,eh,zu',write,acc⟩ := gh_hold_witness Z hw ym ry tk rk src rows img
    (pr.2.1.1.transitive s sm j js) ii la zu put ok
  exact ⟨N,K₁,f,back,L,W,P,U',D',YK,a',z',h',gn,an,sq,fa,la,ez,eh,write,acc,zu',
    gh_hc_trans K₁ ((hc K₁).mp sq.2.1) z' (tk U' uk z' zu'),
    gh_named_witness_outside Z hw rc tb wb xTab ae rd op iw js no uniform
      ⟨an,fa,back,L,sq⟩ write acc⟩

#print axioms gh_named_y_witness
end UltimateL.Intro.RankMarker
