import UltimateL_WoodinGHMovingPath

/-! Actual HC replies on one side of the split. The x-echo fixes x as
its answer. The y-echo fixes x because the previous challenge was the
first x-carrier. These are two different elementary maps. -/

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

def GhMovingResult (w B C q y x α V E m F k g S b T r f β W P h Y : M.Domain) : Prop :=
  Kh_counted_d w T ∧ Kh_counted_d w f ∧ GhEchoArrow Z false w y B C q b T r f ∧
    M.mem q r ∧ Rd_closed_d T ∧ GhMovePoint (M:=M) φ T r y ∧ GhCutFrame Z T w r y β W P ∧
    Rd_entry_d α β f ∧ Rd_entry_d V W f ∧ Rd_entry_d g h f ∧
    GhMovingInput Z T w r x β W P m F k h Y ∧ GhMovingTransport Z w f m F V S E W Y P

def GhMovingReply (w B C q y x α V E m F k g S : M.Domain) : Prop :=
  ∀ b, Kh_counted_d w b → ∃ T r f β W P h Y,
    GhMovingResult Z φ w B C q y x α V E m F k g S b T r f β W P h Y

include hw cl in
set_option maxHeartbeats 3100000 in
theorem gh_moving_reply (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.mem B C)
    (fix : x = y ∨ M.mem x B) (test : GhMovePoint (M:=M) φ C q y)
    (first : GhCutFrame Z C w q y α V E) (src : GhMovingInput Z C w q x α V E m F k g S)
    (more : GhEchoMore Z false w y B C q) :
    GhMovingReply Z φ w B C q y x α V E m F k g S := by
  intro b bh
  obtain ⟨T,r,f,th,fh,step⟩ := more b bh
  have arr := step
  obtain ⟨tt,ct,_,_,shift,el,qr,yy,_,_,keep⟩ := arr
  have map : GhHullMap Z w T B C f := ⟨tc,gh_thin_small Z hw ch,tc B bc,keep,el⟩
  have xx : Rd_entry_d x x f := fix.elim (fun eq => eq.symm ▸ yy) (keep x)
  have wc := tc B bc w wb
  have root := (gh_cut_frames Z tc rc hw wc).mpr ⟨α,V,E,first⟩
  have point : GhMovePoint (M:=M) (ghRichOriginal φ) C q y :=
    (gh_move_with_rud Z (.conj decode φ) tc).mpr ⟨rc,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have up := gh_echo_image Z hw _ closed false ch tc bc step point
  obtain ⟨rt,yes⟩ := (gh_move_with_rud Z (.conj decode φ) tt).mp up
  obtain ⟨hit,ok⟩ := (gh_move_pair_read φ).mp yes
  obtain ⟨β,W,P,second⟩ := (gh_cut_frames Z tt rt hw (tt C ct w wc)).mp hit
  obtain ⟨h,Y,img⟩ := gh_moving_image Z hw map rc tt rt tb rb wb qr xx first second src
  change M.mem q r ∧ _ at shift
  exact ⟨T,r,f,β,W,P,h,Y,th,fh,step,shift.1,rt,ok,second,img⟩

/-- These data are chosen once, before either subsequent challenge. -/
def GhMovingPair (w x y r a B C s α β U D W P m F k g h R S : M.Domain) : Prop :=
  M.mem r s ∧ M.mem B C ∧ M.MemberSubset U W ∧
  GhCutFrame Z B w r x α U D ∧ GhCutFrame Z C w s y β W P ∧
  GhMovingInput Z B w r x α U D m F k g R ∧ GhMovingInput Z C w s x β W P m F k h S ∧
  GhMovingPath Z w U R D W S P F m k g h k g h ∧
  (∃ b A f V E, GhMovingAt Z (ghRichOriginal φ) w y r b A ∧ GhCutFrame Z A w r y α V E ∧
    GhEchoArrow Z false w y b A r B C s f ∧ Rd_closed_d C) ∧
  GhMovingReply Z φ w a B r x x α U D m F k g R ∧ GhMovingReply Z φ w B C s y x β W P m F k h S

include hw cl in
set_option maxHeartbeats 4400000 in
theorem gh_moving_pair (one : GhMovingAt Z (ghRichOriginal φ) w x r a B)
    (two : GhMovingAt Z (ghRichOriginal φ) w y r b A) (ne : y ≠ x) :
    ∃ C s α β U D W P m F k g h R S, GhMovingPair Z φ w x y r a B C s α β U D W P m F k g h R S := by
  obtain ⟨C,s,f,α,β,U,D,V,E,W,P,m,F,k,g,h,R,S,ch,_,arr,rs,more,rc,test,
    first,second,third,_,_,uw,left,right,split⟩ := gh_moving_root Z hw φ cl one two ne
  obtain ⟨ta,ra,wa,tb,rb,ab,_⟩ := gh_moving_frame Z hw φ one
  have ok := ((gh_move_pair_read φ).mp
    ((gh_move_with_rud Z (.conj decode φ) tb).mp one.2.2.1.2.2.2.2.2).2).2
  have ext : GhEchoMore Z false w x a B r := by
    intro d dh
    obtain ⟨T,q,f,th,fh,step,_⟩ := one.2.2.2 d dh
    exact ⟨T,q,f,th,fh,step⟩
  have left' := gh_moving_reply Z hw φ cl ta ra wa one.1 tb rb ab (.inl rfl) ok first left ext
  have xb := tb U (gh_hold_domain Z first).2.2.1 x (gh_moving_member Z first)
  have right' := gh_moving_reply Z hw φ cl tb rb (tb a ab w wa) ch arr.1 rc arr.2.2.1
    (.inr xb) test third right more
  exact ⟨C,s,α,β,U,D,W,P,m,F,k,g,h,R,S,rs,arr.2.2.1,uw,first,third,left,right,
    gh_moving_start Z left.2.1 left.2.2.1 right.2.2.1 split,
    ⟨b,A,f,V,E,two,second,arr,rc⟩,left',right'⟩

#print axioms gh_moving_reply
#print axioms gh_moving_pair
end UltimateL.Intro.RankMarker
