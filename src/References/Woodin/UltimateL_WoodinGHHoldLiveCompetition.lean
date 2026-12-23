import UltimateL_WoodinGHHoldLiveChild

/-! Specialize the unconditional strict-child alternative to an actual recurrent rival.
The initial signed state and witness are chosen before the later HC challenge. -/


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

variable (φ : Formula 1 2)

def GhHoldLiveReturn (B C w q x y α V E r u : M.Domain) : Prop :=
  ∃ Y U D v b, Kh_counted_d w Y ∧ M.TransitiveSet Y ∧ Rd_closed_d Y ∧ M.mem C Y ∧
    GhCutFrame Z Y w q y α U D ∧ GhMovePoint (M:=M) φ Y q y ∧
    ¬ M.mem v C ∧ GhHoldAt Z w q x α V U E D r u v b ∧
    ∀ a, Kh_counted_d w a → ∃ T W P f,
      Kh_counted_d w T ∧ Kh_counted_d w f ∧ M.mem a T ∧ M.mem Y T ∧
      GhEchoArrow Z true w x B C q Y T q f ∧ Rd_closed_d T ∧
      GhCutFrame Z T w q x α W P ∧ GhMovePoint (M:=M) φ T q x ∧
      (GhHoldDrop Z w q x α V U W E D P r u ∨ GhHoldLive Z f w q x α V U W E D P r u v b) ∧
      ∃ L X Q h v' b', Kh_counted_d w L ∧ Kh_counted_d w h ∧
        GhEchoArrow Z true w y C Y q T L q h ∧ Rd_closed_d L ∧
        GhCutFrame Z L w q y α X Q ∧ GhMovePoint (M:=M) φ L q y ∧
        Rd_entry_d U X h ∧ Rd_entry_d v v' h ∧ Rd_entry_d b b' h ∧ ¬ M.mem v' C ∧
        GhHoldAt Z w q x α V X E Q r u v' b'

include hw in
set_option maxHeartbeats 4500000 in
theorem gh_hold_live_return (bh : Kh_counted_d w C) (tc : M.TransitiveSet C)
    (bc : M.mem B C) (rc₀ : Rd_closed_d C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (ret : GhHoldReturn Z φ B C w q x y α V E r u) :
    GhHoldLiveReturn Z φ B C w q x y α V E r u := by
  obtain ⟨Y,U,D,v,b,yh,ty,ry,cy,second,vy,vc,hit,later⟩ := ret
  refine ⟨Y,U,D,v,b,yh,ty,ry,cy,second,vy,vc,hit,?_⟩
  intro a ah
  obtain ⟨T,W,P,f,th,fh,az,yt,arrow,rt₀,third,test,_,last⟩ := later a ah
  have lift : GhHullMap Z w T B C f :=
    ⟨tc,gh_thin_small Z hw bh,tc B bc,arrow.2.2.2.2.2.2.2.2.2.2,arrow.2.2.2.2.2.1⟩
  have uw := (gh_hold_nested Z ty ry arrow.1 (arrow.1 Y yt) second third).1
  exact ⟨T,W,P,f,th,fh,az,yt,arrow,rt₀,third,test,
    gh_hold_live_child Z hw lift rc₀ arrow.1 rt₀ tb rb base first third uw hit,last⟩

variable (cl : φ.FreeClosed)
variable {θ I : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include gap wide cl tt rt in
set_option maxHeartbeats 4300000 in
theorem gh_hold_live_competition (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A) :
    ∃ C V E, Kh_counted_d w C ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧ M.mem B C ∧
      GhCutFrame Z C w q x α V E ∧ GhMovePoint (M:=M) φ C q x ∧
      ∀ L, M.CardinalLessOrEqual J L w → ∃ y r u, M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧
        M.mem r w ∧ M.mem u E ∧ GhHoldLiveReturn Z φ B C w q x y α V E r u := by
  obtain ⟨C,V,E,ch,tc,rc₀,bc,first,yes,rivals⟩ :=
    gh_hold_competition Z tt rt φ cl gap wide oq qh inside root test bh tb rb base
  refine ⟨C,V,E,ch,tc,rc₀,bc,first,yes,?_⟩
  intro L small
  obtain ⟨y,r,u,yr,out,non,rw,ue,ret⟩ := rivals L small
  exact ⟨y,r,u,yr,out,non,rw,ue,gh_hold_live_return Z gap.real.1 φ ch tc bc rc₀ tb rb base first ret⟩

#print axioms gh_hold_live_return
#print axioms gh_hold_live_competition
end UltimateL.Intro.RankMarker
