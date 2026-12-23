import UltimateL_WoodinGHMovingRank

/-! Challenge the rival with the actual first x-carrier. Its reply has a
larger code. Read both decoders at x with their own parameter lists. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}

def GhMovingInput (C w q x α V E m F k g S : M.Domain) : Prop :=
  GhExitTape Z w q x α V m F k g ∧ M.mem k m ∧ M.mem g E ∧
    ∃ c H, GhHoldTable Z C w V E m F c S H

set_option maxHeartbeats 2200000 in
set_predicate GhMovingSplit / ghMovingSplit_m (U R D V S E F m k g h) in M using J :=
  ⟪Ssat_d(U,R,D,F,m,k,g) ∧ ¬ Ssat_d(V,S,E,F,m,k,h)⟫

include hw in
set_option maxHeartbeats 4000000 in
theorem gh_moving_compare (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.mem B C)
    (map : GhHullMap Z w C a A f) (ra : Rd_closed_d A) (ta : M.TransitiveSet a)
    (rud : Rd_closed_d a) (wa : M.mem w a) (rs : Rd_entry_d r s f)
    (one : GhCutFrame Z B w r x α U D) (two : GhCutFrame Z A w r y α V E)
    (three : GhCutFrame Z C w s y β W P) (ne : y ≠ x) :
    ∃ m F k g h R S, Rd_entry_d α β f ∧ Rd_entry_d V W f ∧ M.MemberSubset U W ∧
      GhMovingInput Z B w r x α U D m F k g R ∧ GhMovingInput Z C w s x β W P m F k h S ∧
      GhMovingSplit Z U R D W S P F m k g h := by
  obtain ⟨m,F,k,g,c,R,G,left,tab,km,gd,yes⟩ :=
    gh_moving_input Z hw tb rb one (gh_moving_member Z one)
  obtain ⟨h₀,_,_,_,_,_,_,dst,_,_,ab,vw,_⟩ :=
    gh_moving_rows Z hw map ra tc rc ta rud wa rs two three left
  obtain ⟨_,_,ub,ru,_⟩ := gh_hold_domain Z one
  obtain ⟨_,_,wc,rw,_⟩ := gh_hold_domain Z three
  have ord : M.IsOrdinal α := by
    obtain ⟨_,_,_,_,law⟩ := ru
    exact (law U ub).1
  have le := gh_moving_bound Z hw map tc ord ab
  have uw : M.MemberSubset U W := fun t tu =>
    gh_moving_rank_up Z tb tc ub wc ru rw le tu (tc B bc t (tb U ub t tu))
  obtain ⟨m',F',k',h,d,S,H,right,tab',_,hp,no⟩ :=
    gh_moving_input Z hw tc rc three (uw x (gh_moving_member Z one))
  obtain ⟨_,rfl,rfl,rfl⟩ := gh_moving_same_program Z hw dst right
  exact ⟨m,F,k,g,h,R,S,ab,vw,uw,⟨left,km,gd,c,G,tab⟩,⟨right,km,hp,d,H,tab'⟩,
    yes.mpr rfl,fun sat => ne (no.mp sat).symm⟩

include hw in
theorem gh_moving_frame (start : GhMovingAt Z (ghRichOriginal φ) w x r a B) :
    M.TransitiveSet a ∧ Rd_closed_d a ∧ M.mem w a ∧ M.TransitiveSet B ∧ Rd_closed_d B ∧
    M.mem a B ∧ ∃ α U D, GhCutFrame Z B w r x α U D := by
  obtain ⟨_,⟨ta,wa,_,_,_,_,_,rud⟩,⟨tb,ab,wb,_,_,hit⟩,_⟩ := start
  obtain ⟨rb,ok⟩ := (gh_move_with_rud Z (.conj decode φ) tb).mp hit
  exact ⟨ta,(gh_move_rud_read Z ta _ _).mp rud,wa,tb,rb,ab,
    (gh_cut_frames Z tb rb hw wb).mp ((gh_move_pair_read φ).mp ok).1⟩

include hw cl in
set_option maxHeartbeats 4300000 in
theorem gh_moving_root (one : GhMovingAt Z (ghRichOriginal φ) w x r a B)
    (two : GhMovingAt Z (ghRichOriginal φ) w y r b A) (ne : y ≠ x) :
    ∃ C s f α β U D V E W P m F k g h R S,
      Kh_counted_d w C ∧ Kh_counted_d w f ∧ GhEchoArrow Z false w y b A r B C s f ∧ M.mem r s ∧
      GhEchoMore Z false w y B C s ∧ Rd_closed_d C ∧ GhMovePoint (M:=M) φ C s y ∧
      GhCutFrame Z B w r x α U D ∧ GhCutFrame Z A w r y α V E ∧ GhCutFrame Z C w s y β W P ∧
      Rd_entry_d α β f ∧ Rd_entry_d V W f ∧ M.MemberSubset U W ∧
      GhMovingInput Z B w r x α U D m F k g R ∧ GhMovingInput Z C w s x β W P m F k h S ∧
      GhMovingSplit Z U R D W S P F m k g h := by
  obtain ⟨_,_,_,tb,rb,_,α,U,D,first⟩ := gh_moving_frame Z hw φ one
  obtain ⟨tr,rud,wb,ta,ra,ba,δ,V,E,second⟩ := gh_moving_frame Z hw φ two
  obtain rfl := gh_move_height Z first second
  obtain ⟨C,s,f,ch,fh,arrow,more⟩ := two.2.2.2 B one.1
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have hit := gh_echo_image Z hw _ closed false two.1 ta ba arrow two.2.2.1.2.2.2.2.2
  obtain ⟨rc,ok⟩ := (gh_move_with_rud Z (.conj decode φ) arrow.1).mp hit
  obtain ⟨code,test⟩ := (gh_move_pair_read φ).mp ok
  have wc := arrow.1 A arrow.2.1 w (ta b ba w wb)
  obtain ⟨β,W,P,third⟩ := (gh_cut_frames Z arrow.1 rc hw wc).mp code
  have arr := arrow
  obtain ⟨tc,_,bc,_,shift,el,rs,_,_,_,keep⟩ := arr
  have map : GhHullMap Z w C b A f := ⟨ta,gh_thin_small Z hw two.1,ta b ba,keep,el⟩
  obtain ⟨m,F,k,g,h,R,S,comp⟩ :=
    gh_moving_compare Z hw tb rb tc rc bc map ra tr rud wb rs first second third ne
  change M.mem r s ∧ _ at shift
  exact ⟨C,s,f,α,β,U,D,V,E,W,P,m,F,k,g,h,R,S,ch,fh,arrow,shift.1,more,rc,test,first,second,third,comp⟩

#print axioms gh_moving_compare
#print axioms gh_moving_frame
#print axioms gh_moving_root
end UltimateL.Intro.RankMarker
