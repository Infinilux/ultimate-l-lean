import UltimateL_WoodinGHStepCopies

/-! Use the actual rivals over the indexed gap. A live comparison has coherent
copies with one common old trace, selected before the next HC challenge. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R θ I x f g T B q α X A : M.Domain}
variable (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include cl gap wide in
set_option maxHeartbeats 5800000 in
theorem gh_step_competition (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A) :
    ∃ C e V E W₀ P₀, Kh_counted_d w C ∧ M.mem B C ∧ Rd_closed_d C ∧
      GhHullMap Z w T B C e ∧ GhCutFrame Z C w q x α V E ∧
      GhMovePoint (M:=M) φ C q x ∧ GhCutFrame Z T w q x α W₀ P₀ ∧
      ∀ L, M.CardinalLessOrEqual J L w →
        ∃ y r u Y U D v b, M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧
          M.mem r w ∧ M.mem u E ∧ Kh_counted_d w Y ∧ M.TransitiveSet Y ∧
          Rd_closed_d Y ∧ M.mem C Y ∧ GhCutFrame Z Y w q y α U D ∧
          GhMovePoint (M:=M) φ Y q y ∧ ¬ M.mem v C ∧ GhHoldAt Z w q x α V U E D r u v b ∧
          (GhHoldDrop Z w q x α V U W₀ E D P₀ r u ∨
            (GhHoldLive Z e w q x α V U W₀ E D P₀ r u v b ∧
             GhStepCopies Z φ w B C T Y q x α V E U D r u v b e)) ∧
          ∀ a, Kh_counted_d w a → ∃ N W P h v' b',
            Kh_counted_d w N ∧ Kh_counted_d w h ∧ GhEchoArrow Z true w y C Y q a N q h ∧
            Rd_closed_d N ∧ GhCutFrame Z N w q y α W P ∧ GhMovePoint (M:=M) φ N q y ∧
            Rd_entry_d U W h ∧ Rd_entry_d v v' h ∧ Rd_entry_d b b' h ∧ ¬ M.mem v' C ∧
            GhHoldAt Z w q x α V W E P r u v' b' := by
  obtain ⟨C,e,V,E,W₀,P₀,ch,bc,rc,orig,first,ct,pivot,rivals⟩ :=
    gh_hold_pivot_competition Z φ cl gap wide oq qh tt rt inside root test bh tb rb base
  refine ⟨C,e,V,E,W₀,P₀,ch,bc,rc,orig,first,ct,pivot,?_⟩
  intro L small
  obtain ⟨y,r,u,Y,U,D,v,b,yr,out,non,rw,ue,yh,ty,ry,cy,second,pass,vc,hit,alt,last⟩ :=
    rivals L small
  refine ⟨y,r,u,Y,U,D,v,b,yr,out,non,rw,ue,yh,ty,ry,cy,second,pass,vc,hit,?_,last⟩
  exact alt.imp_right fun ⟨live,_⟩ => ⟨live,gh_step_copies Z φ gap.real.1 gap.dc cl tt rt
    inside root test orig bc rc tb rb base first pivot yh ty ry cy second live⟩

#print axioms gh_step_competition
end UltimateL.Intro.RankMarker
