import UltimateL_WoodinGHHoldDrop

/-! Two interleaved answers. The return with the original real can
incorporate any later challenge. The competing model then carries the initial
witness past that return, still at the original assignment and instruction. -/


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

def GhHoldReturn (B C w q x y α V E r u : M.Domain) : Prop :=
  ∃ Y U D v b, Kh_counted_d w Y ∧ M.TransitiveSet Y ∧ Rd_closed_d Y ∧ M.mem C Y ∧
    GhCutFrame Z Y w q y α U D ∧ GhMovePoint (M:=M) φ Y q y ∧
    ¬ M.mem v C ∧ GhHoldAt Z w q x α V U E D r u v b ∧
    ∀ a, Kh_counted_d w a → ∃ T W P f,
      Kh_counted_d w T ∧ Kh_counted_d w f ∧ M.mem a T ∧ M.mem Y T ∧
      GhEchoArrow Z true w x B C q Y T q f ∧ Rd_closed_d T ∧
      GhCutFrame Z T w q x α W P ∧ GhMovePoint (M:=M) φ T q x ∧
      (GhHoldShift (M:=M) f B w V u ∨ GhHoldDrop Z w q x α V U W E D P r u) ∧
      ∃ L X Q h v' b', Kh_counted_d w L ∧ Kh_counted_d w h ∧
        GhEchoArrow Z true w y C Y q T L q h ∧ Rd_closed_d L ∧
        GhCutFrame Z L w q y α X Q ∧ GhMovePoint (M:=M) φ L q y ∧
        Rd_entry_d U X h ∧ Rd_entry_d v v' h ∧ Rd_entry_d b b' h ∧ ¬ M.mem v' C ∧
        GhHoldAt Z w q x α V X E Q r u v' b'

include hw rc in
set_option maxHeartbeats 4900000 in
theorem gh_hold_return (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (bc : M.mem B C)
    (first : GhCutFrame Z C w q x α V E)
    (more : ∀ a, Kh_counted_d w a → ∃ T s f, Kh_counted_d w T ∧ Kh_counted_d w f ∧
      GhEchoArrow Z true w x B C q a T s f ∧ Rd_closed_d T ∧
      GhFixedHit (M:=M) T s x ∧ GhMovePoint (M:=M) φ T s x)
    (again : GhHoldRepeat Z φ C w q x y α V E r u) :
    GhHoldReturn Z φ B C w q x y α V E r u := by
  obtain ⟨Y,U,D,v,b,yh,ty,ry,cy,second,test,vc,hit,last⟩ := again
  refine ⟨Y,U,D,v,b,yh,ty,ry,cy,second,test,vc,hit,?_⟩
  intro a ah
  obtain ⟨O,to',so,yo,ao⟩ := gh_hull_support Z hw yh ah
  have oh := gh_counted_subset Z hw to' so (show M.MemberSubset O O from fun _ => id)
  obtain ⟨T,s,f,th,fh,arrow,tr,root,pass⟩ := more O oh
  have sq : s = q := arrow.2.2.2.2.1
  subst s
  obtain ⟨tt,ct,ot,oq,sh,el,fq,fx,fw,fb,fix⟩ := arrow
  have yt := tt O ot Y yo
  have lift : GhHullMap Z w T B C f := ⟨tc,gh_thin_small Z hw ch,tc B bc,fix,el⟩
  obtain ⟨δ,W,P,third⟩ := (gh_cut_frames Z tt tr hw (tt C ct w (gh_hold_domain Z first).1)).mp root
  have eq : α = δ := gh_move_height Z first third
  subst δ
  have uw := (gh_hold_nested Z ty ry tt (tt Y yt) second third).1
  have drop := gh_hold_drop Z hw lift rc tt tr tb rb fb base first third uw (gh_hold_exit Z hit).1
  exact ⟨T,W,P,f,th,fh,tt O ot a ao,yt,⟨tt,ct,yt,oq,sh,el,fq,fx,fw,fb,fix⟩,
    tr,third,pass,drop,last T th⟩

#print axioms gh_hold_return
end UltimateL.Intro.RankMarker
