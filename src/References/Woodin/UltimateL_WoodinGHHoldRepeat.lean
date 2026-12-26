import UltimateL_WoodinGHHoldPersistence
import UltimateL_WoodinGHRichCofinalState

/-! For a fixed wrong real choose the first model, the state, and the
actual witness before the next challenge is received. -/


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

variable (φ : Formula 1 2) (cl : φ.FreeClosed)

def GhHoldRepeat (B w q x y α U D r u : M.Domain) : Prop :=
  ∃ C V E v b, Kh_counted_d w C ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧ M.mem B C ∧
    GhCutFrame Z C w q y α V E ∧ GhMovePoint (M:=M) φ C q y ∧
    ¬ M.mem v B ∧ GhHoldAt Z w q x α U V D E r u v b ∧
    ∀ a, Kh_counted_d w a → ∃ T W E' f v' b',
      Kh_counted_d w T ∧ Kh_counted_d w f ∧ GhEchoArrow Z true w y B C q a T q f ∧
      Rd_closed_d T ∧ GhCutFrame Z T w q y α W E' ∧ GhMovePoint (M:=M) φ T q y ∧
      Rd_entry_d V W f ∧ Rd_entry_d v v' f ∧ Rd_entry_d b b' f ∧ ¬ M.mem v' B ∧
      GhHoldAt Z w q x α U W D E' r u v' b'

include hw in
set_option maxHeartbeats 4100000 in
theorem gh_hold_repeat (qh : Kh_counted_d w q)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (first : GhCutFrame Z B w q x α U D) (ne : y ≠ x) (answer : GhEchoAnswers Z φ true w q y) :
    ∃ r u, M.mem r w ∧ M.mem u D ∧ GhHoldRepeat Z φ B w q x y α U D r u := by
  obtain ⟨C,q',ch,tc,bc,wc,_,_,eq,_,rd,hit,test,more⟩ := answer B bh
  have same : q' = q := eq qh
  subst q'
  obtain ⟨β,V,E,second⟩ := (gh_cut_frames Z tc rd hw wc).mp hit
  have ht : α = β := gh_move_height Z first second
  subst β
  obtain ⟨exit,out⟩ := gh_rich_anchored_rank_exit Z hw tb rb tc rd (tc B bc) first second ne
  obtain ⟨r,u,rw,ud,atState⟩ := gh_exit_state_of_anchor Z hw exit
  obtain ⟨v,b,atV⟩ := gh_hold_pick Z atState
  obtain ⟨_,vv,vu⟩ := gh_hold_exit Z atV
  refine ⟨r,u,rw,ud,C,V,E,v,b,ch,tc,rd,bc,second,test,out v vv vu,atV,?_⟩
  intro a ah
  obtain ⟨T,s,f,th,fh,arr,rT,hit',test'⟩ := more a ah
  have sq : s = q := arr.2.2.2.2.1
  subst s
  have step := arr
  obtain ⟨tr,ct,_,_,_,elem,_,_,_,_,keep⟩ := arr
  have lift : GhHullMap Z w T B C f := ⟨tc,gh_thin_small Z hw ch,tc B bc,keep,elem⟩
  obtain ⟨δ,W,E',third⟩ := (gh_cut_frames Z tr rT hw (tr C ct w wc)).mp hit'
  have ht' : α = δ := gh_move_height Z first third
  subst δ
  obtain ⟨v',b',fv,fb,out',atW⟩ :=
    gh_hold_persistence Z hw lift rd tr rT tb rb first second third atV
  exact ⟨T,W,E',f,v',b',th,fh,step,rT,third,test',
    gh_hold_levels Z hw lift rd tr rT first second third,fv,fb,out',atW⟩

#print axioms gh_hold_repeat
end UltimateL.Intro.RankMarker
