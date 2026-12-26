import UltimateL_WoodinGHSeedDescent

/-! The recurring discrepancy gives measures whenever a global witness belongs to the reply. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w x T q C α E : M.Domain}
variable {R θ I f g₀ V L : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ I x f g₀) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 6000000 in
theorem gh_seed_competition
    (oq : M.IsOrdinal q) (qh : Kh_counted_d w q) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (base : GhCutFrame Z C w q x α V E) (small : M.CardinalLessOrEqual J L w) :
    ∃ H y Y U D W P m F k g cy Sy Hy cx Sx Hx r b d i j A,
      (∀ a, M.mem a H ↔ Kh_counted_d w a) ∧ M.mem y R ∧ ¬M.mem y L ∧ ¬Od_d y ∧
      Kh_counted_d w Y ∧ M.TransitiveSet Y ∧ Rd_closed_d Y ∧ M.mem C Y ∧
      GhCutFrame Z Y w q y α U D ∧ GhMovePoint (M:=M) φ Y q y ∧
      GhCutFrame Z T w q x α W P ∧ GhExitTape Z w q x α V m F k g ∧
      GhHoldTable Z Y w U D m F cy Sy Hy ∧ GhHoldTable Z T w W P m F cx Sx Hx ∧
      M.mem r m ∧ M.mem b D ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧
      M.mem i w ∧ M.mem j r ∧ ¬Ssat_d J U Sy D F m r b ∧ M.mem A H ∧
      GhHoldRivalUniform Z H w C Y q y U D Sy W P Sx m F r A ∧
      GhHoldRivalEscapes Z H w C Y q y W P Sx m F r b i j A ∧
      GhHoldRivalOutside Z w C Y q y U W P Sx m F b i j A ∧
      ∀ N h z, Kh_counted_d w N → Kh_counted_d w h → GhEchoArrow Z true w y C Y q A N q h →
        Rd_entry_d b z h →
        ∃ V' E' c' S' H', GhHullMap Z w N C Y h ∧ Rd_closed_d N ∧ GhCutFrame Z N w q y α V' E' ∧
          Rd_entry_d U V' h ∧ Rd_entry_d D E' h ∧ GhHoldTable Z N w V' E' m F c' S' H' ∧
          (∀ t, M.mem t W → ¬M.mem t V' → ¬M.mem t N) ∧
          ∀ v z', M.mem v W → Senv_update_d J z i v z' → Ssat_d J W Sx P F m j z' →
            ¬M.mem v N ∨ GhSeedDescent Z w Y h U D v V' W S' Sx E' P F m r := by
  obtain ⟨H,y,Y,U,D,W,P,m,F,k,g,cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,A,hc,yr,out,non,yh,
    ty,ry,cY,rival,pass,global,tape,tab,top,rm,bd,rd,op,iw,jr,miss,ah,cut,esc,avoid⟩ :=
    gh_hold_rival_uniform_competition Z φ cl gap wide oq qh tt rt inside root test ch tc rc base small
  refine ⟨H,y,Y,U,D,W,P,m,F,k,g,cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,A,hc,yr,out,non,yh,
    ty,ry,cY,rival,pass,global,tape,tab,top,rm,bd,rd,op,iw,jr,miss,ah,cut,esc,avoid,?_⟩
  intro N h z nh hh step bz
  exact gh_seed_descent Z gap.real.1 rc tt hc inside tc yh ty ry cY base rival global tape tab
    top cut nh hh step rm bd rd op iw jr miss avoid bz

#print axioms gh_seed_competition
end UltimateL.Intro.RankMarker
