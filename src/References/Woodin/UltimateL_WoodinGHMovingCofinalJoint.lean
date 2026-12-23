import UltimateL_WoodinGHMovingSynchronizedDigit

/-! A real next reply contains both earlier targets and the arbitrary new
HC challenge. Read the old observation there at s, never at the new t.
One mismatch direction persists cofinally, with y and its digit fixed
before the next challenge. The upper model does decode y at its moved t. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ I x y f g a B r d s C N p : M.Domain}

def GhMovingJointCarrier (w x y d C N s p T t h : M.Domain) : Prop :=
  Kh_counted_d w T ∧ Kh_counted_d w h ∧ M.TransitiveSet T ∧ Rd_closed_d T ∧
  M.mem C T ∧ M.mem N T ∧ M.mem x T ∧ M.mem y T ∧ M.mem p T ∧ M.mem s T ∧ M.mem s t ∧
  (∃ A, GhEchoArrow Z false w y d N s A T t h) ∧ GhFixedHit (M:=M) T t y ∧
  ¬GhMovePoint (M:=M) ghMovingDigit T t p

def GhMovingOldDigitCofinal (sign : Bool) (w x y d C N s p : M.Domain) : Prop :=
  ∀ A, Kh_counted_d w A → ∃ T t h, M.mem A T ∧ GhMovingJointCarrier Z w x y d C N s p T t h ∧
    (if sign then GhMovePoint (M:=M) ghMovingDigit T s p else ¬GhMovePoint (M:=M) ghMovingDigit T s p)

set_option maxHeartbeats 4900000 in
theorem gh_moving_joint_cofinal (hw : M.IsOmega w) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (ch : Kh_counted_d w C) (xc : M.mem x C) (pc : M.mem p C)
    (nh : Kh_counted_d w N) (tn : M.TransitiveSet N) (dn : M.mem d N) (wn : M.mem w N)
    (before : GhMovePoint (M:=M) (ghRichOriginal φ) N s y)
    (more : GhEchoMore Z false w y d N s) (miss : ¬M.mem p y) :
    GhMovingOldDigitCofinal Z true w x y d C N s p ∨ GhMovingOldDigitCofinal Z false w x y d C N s p := by
  classical
  have supply A (ah : Kh_counted_d w A) : ∃ T t h, M.mem A T ∧ GhMovingJointCarrier Z w x y d C N s p T t h := by
    obtain ⟨L,tl,sl,al,cl'⟩ := gh_hull_support Z hw ah ch
    have lh := gh_counted_subset Z hw tl sl (show M.MemberSubset L L from fun _ => id)
    obtain ⟨T,t,h,th,hh,arrow⟩ := more L lh
    have tr := arrow.1
    have nt := arrow.2.1
    have lt := arrow.2.2.1
    have ct := tr L lt C cl'
    have pt := tr C ct p pc
    have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
    have dst := gh_echo_image Z hw _ closed false nh tn dn arrow before
    obtain ⟨rt,ok⟩ := (gh_move_with_rud Z (.conj decode φ) tr).mp dst
    have hit := ((gh_move_pair_read φ).mp ok).1
    have shift : M.mem s t ∧ _ := arrow.2.2.2.2.1
    have neg := fun yes => miss ((gh_moving_digit_reads Z hw tr rt (tr N nt w wn) pt hit).mp yes)
    exact ⟨T,t,h,tr L lt A al,th,hh,tr,rt,ct,nt,tr C ct x xc,tr N nt y before.choose_spec.choose,
      pt,tr N nt s before.choose,shift.1,⟨L,arrow⟩,hit,neg⟩
  by_cases yes : GhMovingOldDigitCofinal Z true w x y d C N s p
  · exact .inl yes
  obtain ⟨A,ah,stop⟩ : ∃ A, Kh_counted_d w A ∧
      ¬ ∃ T t h, M.mem A T ∧ GhMovingJointCarrier Z w x y d C N s p T t h ∧
        GhMovePoint (M:=M) ghMovingDigit T s p := by
    apply Classical.byContradiction
    intro none
    exact yes (fun A ha => Classical.byContradiction (fun empty => none ⟨A,ha,empty⟩))
  right
  intro B bh
  obtain ⟨L,tl,sl,al,bl⟩ := gh_hull_support Z hw ah bh
  obtain ⟨T,t,h,lt,jo⟩ := supply L (gh_counted_subset Z hw tl sl (show M.MemberSubset L L from fun _ => id))
  have tr := jo.2.2.1
  exact ⟨T,t,h,tr L lt B bl,jo,fun pos => stop ⟨T,t,h,tr L lt A al,jo,pos⟩⟩

set_option maxHeartbeats 5100000 in
theorem gh_moving_cofinal_joint_split (φ : Formula 1 2) (cl : φ.FreeClosed)
    (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)
    (first : GhMovingAt Z (ghRichOriginal φ) w x r a B) (od : M.IsOrdinal d) (dh : Kh_counted_d w d) :
    ∃ C s h, GhEchoArrow Z false w x a B r d C s h ∧
      ∀ L, M.CardinalLessOrEqual J L w →
        ∃ y a' B' N h' p, M.mem y R ∧ ¬M.mem y L ∧ ¬Od_d y ∧ y ≠ x ∧
          GhMovingAt Z (ghRichOriginal φ) w y r a' B' ∧ GhEchoArrow Z false w y a' B' r d N s h' ∧
          M.mem p x ∧ ¬M.mem p y ∧ Rd_entry_d p p h ∧ Rd_entry_d p p h' ∧
          GhMovePoint (M:=M) ghMovingDigit C s p ∧ ¬GhMovePoint (M:=M) ghMovingDigit N s p ∧
          ((GhMovingOldDigitCofinal Z true w x y d C N s p) ∨
           (GhMovingOldDigitCofinal Z false w x y d C N s p)) := by
  obtain ⟨C,s,h,ch,_,_,_,ar,_,all⟩ := gh_moving_synchronized_digit Z φ cl gap wide first od dh
  have xc := (gh_echo_elem_inj Z ar.2.2.2.2.2.1).1.output_mem_of_pairMember ar.2.2.2.2.2.2.2.1
  refine ⟨C,s,h,ar,?_⟩
  intro L ls
  obtain ⟨y,a',B',N,h',_,_,p,yr,out,non,ne,next,nh,_,dn,ar',more,_,_,_,px,py,pp,qq,_,_,pos,neg⟩ :=
    all L ls
  obtain ⟨_,_,_,tb,_,ab,_⟩ := gh_moving_frame Z gap.real.1 φ next
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have before := gh_echo_image Z gap.real.1 _ closed false next.1 tb ab ar' next.2.2.1.2.2.2.2.2
  have wn := ar'.1 B' ar'.2.1 w next.2.2.1.2.2.1
  exact ⟨y,a',B',N,h',p,yr,out,non,ne,next,ar',px,py,pp,qq,pos,neg,
    gh_moving_joint_cofinal Z gap.real.1 φ cl ch xc pos.choose_spec.choose nh ar'.1 dn wn before more py⟩

#print axioms gh_moving_joint_cofinal
#print axioms gh_moving_cofinal_joint_split
end UltimateL.Intro.RankMarker
