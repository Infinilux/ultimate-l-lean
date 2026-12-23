import UltimateL_WoodinGHMovingMinimalCommonRow

/-! Use the actual two synchronized target frames. Either a uniquely
accepted input is shared and starts an original decoder path with one
literal environment, or neither successful input is in the other model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ I x y f g a B r d s C N : M.Domain}

def GhMovingNativeMinimum (w C N s x y : M.Domain) : Prop :=
  ∃ α U D V E m F k g R S j u c i l,
    GhCutFrame Z C w s x α U D ∧ GhCutFrame Z N w s y α V E ∧
    GhMovingInput Z C w s x α U D m F k g R ∧ GhMovingInput Z N w s x α V E m F k g S ∧
    GhMovingPath Z w U R D V S E F m k g g j u u ∧
    (∀ k', M.mem k' j → ∀ a, ¬GhMovingPath Z w U R D V S E F m k g g k' a a) ∧
    Rd_entry_d j c F ∧ Sop_d J 3 c i l ∧ M.mem i w ∧ M.mem l j ∧
    ((GhMovingSplit Z U R D V S E F m j u u ∧ GhNativeLostWrite Z U R D N F m u i l) ∨
      (GhMovingSplit Z V S E U R D F m j u u ∧ GhNativeLostWrite Z V S E C F m u i l))

set_option maxHeartbeats 6500000 in
theorem gh_moving_common_input_minimum (hw : M.IsOmega w)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (wc : M.mem w C) (cx : GhFixedHit (M:=M) C s x)
    (tn : M.TransitiveSet N) (rn : Rd_closed_d N) (wn : M.mem w N) (ny : GhFixedHit (M:=M) N s y)
    (ne : y ≠ x) (xn : M.mem x N) : GhMovingNativeMinimum Z w C N s x y := by
  obtain ⟨α,U,D,old⟩ := (gh_cut_frames Z tc rc hw wc).mp cx
  obtain ⟨β,V,E,new⟩ := (gh_cut_frames Z tn rn hw wn).mp ny
  obtain rfl := gh_move_height Z old new
  obtain ⟨_,_,uc,rank,sp⟩ := gh_hold_domain Z old
  obtain ⟨_,_,vn,rank',sq⟩ := gh_hold_domain Z new
  have cross z (zu : M.mem z U) (inN : M.mem z N) := gh_rich_rank_up Z tc tn uc vn rank rank' zu inN
  have back z (zv : M.mem z V) (inC : M.mem z C) := gh_rich_rank_up Z tn tc vn uc rank' rank zv inC
  have xu := gh_moving_member Z old
  have xv := cross x xu xn
  obtain ⟨m,F,k,g,c,R,G,tape,ltab,km,gd,yes⟩ := gh_moving_input Z hw tc rc old xu
  obtain ⟨m',F',k',g',c',S,H,other,rtab,_,ge,no⟩ := gh_moving_input Z hw tn rn new xv
  obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_exit_tape_align Z hw tape other
  obtain ⟨_,_,_,pr,sm,ev⟩ := gh_hold_contents Z ltab
  obtain ⟨_,_,_,_,sn,ev'⟩ := gh_hold_contents Z rtab
  have base : GhMovingSplit Z U R D V S E F m k g g := ⟨yes.mpr rfl,fun ok => ne (no.mp ok).symm⟩
  obtain ⟨j,u,inst,i,l,walk,minimum,rd,op,iw,lj,out⟩ :=
    gh_moving_minimal_common_row Z sm sn pr ev ev' (gh_move_stable Z tc rc wc uc sp)
      (gh_move_stable Z tn rn wn vn sq) cross back km gd ge base
  exact ⟨α,U,D,V,E,m,F,k,g,R,S,j,u,inst,i,l,old,new,⟨tape,km,gd,c,G,ltab⟩,
    ⟨other,km,ge,c',H,rtab⟩,walk,minimum,rd,op,iw,lj,out⟩

private theorem after_arrow (hw : M.IsOmega w) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (src : GhMovingAt Z (ghRichOriginal φ) w x r a B)
    {h : M.Domain} (ar : GhEchoArrow Z false w x a B r d C s h) :
    M.TransitiveSet C ∧ Rd_closed_d C ∧ M.mem w C ∧ GhFixedHit (M:=M) C s x := by
  obtain ⟨_,_,_,tb,_,ab,_⟩ := gh_moving_frame Z hw φ src
  have cl' : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have dst := gh_echo_image Z hw _ cl' false src.1 tb ab ar src.2.2.1.2.2.2.2.2
  obtain ⟨rc,ok⟩ := (gh_move_with_rud Z (.conj decode φ) ar.1).mp dst
  exact ⟨ar.1,rc,ar.1 B ar.2.1 w src.2.2.1.2.2.1,((gh_move_pair_read φ).mp ok).1⟩

set_option maxHeartbeats 6500000 in
theorem gh_moving_synchronized_minimum (φ : Formula 1 2) (cl : φ.FreeClosed)
    (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)
    (first : GhMovingAt Z (ghRichOriginal φ) w x r a B) (od : M.IsOrdinal d) (dh : Kh_counted_d w d) :
    ∃ C s h, GhEchoArrow Z false w x a B r d C s h ∧ GhEchoMore Z false w x d C s ∧
      ∀ L, M.CardinalLessOrEqual J L w →
        ∃ y a' B' C' h' p, M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧ y ≠ x ∧
          GhMovingAt Z (ghRichOriginal φ) w y r a' B' ∧
          GhEchoArrow Z false w y a' B' r d C' s h' ∧ GhEchoMore Z false w y d C' s ∧
          (∃ n v, M.mem n w ∧ M.mem v w ∧ KPair_d M p n v) ∧ M.mem p x ∧ ¬M.mem p y ∧
          Rd_entry_d p p h ∧ Rd_entry_d p p h' ∧ GhMovePoint (M:=M) ghMovingDigit C s p ∧
          ¬ GhMovePoint (M:=M) ghMovingDigit C' s p ∧
          ((M.mem x C' ∧ GhMovingNativeMinimum Z w C C' s x y) ∨
           (M.mem y C ∧ GhMovingNativeMinimum Z w C' C s y x) ∨
           (¬ M.mem x C' ∧ ¬ M.mem y C ∧
            (∀ z, GhFixedHit (M:=M) C s z → ¬ M.mem z C') ∧
            (∀ z, GhFixedHit (M:=M) C' s z → ¬ M.mem z C))) := by
  classical
  obtain ⟨C,s,h,_,_,_,_,ar,more,all⟩ :=
    gh_moving_synchronized_digit Z φ cl gap wide first od dh
  obtain ⟨tc,rc,wc,cx⟩ := after_arrow Z gap.real.1 φ cl first ar
  refine ⟨C,s,h,ar,more,?_⟩
  intro L small
  obtain ⟨y,a',B',C',h',n,v,p,yr,out,non,ne,next,_,_,_,ar',more',nw,vw,kp,px,py,pp,qq,_,_,pos,neg⟩ :=
    all L small
  obtain ⟨tn,rn,wn,ny⟩ := after_arrow Z gap.real.1 φ cl next ar'
  refine ⟨y,a',B',C',h',p,yr,out,non,ne,next,ar',more',⟨n,v,nw,vw,kp⟩,px,py,pp,qq,pos,neg,?_⟩
  by_cases xn : M.mem x C'
  · exact .inl ⟨xn,gh_moving_common_input_minimum Z gap.real.1 tc rc wc cx tn rn wn ny ne xn⟩
  by_cases yc : M.mem y C
  · exact .inr (.inl ⟨yc,gh_moving_common_input_minimum Z gap.real.1 tn rn wn ny tc rc wc cx ne.symm yc⟩)
  exact .inr (.inr ⟨xn,yc,fun z h => (gh_fixed_hit_unique Z gap.real.1 tc rc wc h cx) ▸ xn,
    fun z h => (gh_fixed_hit_unique Z gap.real.1 tn rn wn h ny) ▸ yc⟩)

#print axioms gh_moving_common_input_minimum
#print axioms gh_moving_synchronized_minimum
end UltimateL.Intro.RankMarker
