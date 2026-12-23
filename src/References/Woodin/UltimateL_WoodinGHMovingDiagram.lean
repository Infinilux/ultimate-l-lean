import UltimateL_WoodinGHMovingAtomic

/-! Compare atomic rows first at the common code, then along the
rival's own echo, then at the new code. Only the middle comparison
uses elementarity. -/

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

theorem gh_moving_atom_read (fn : M.IsSetFunctionFromTo J g w U)
    (pr : Sfm_d J w m F) (sm : Smem_d J c U R) (ev : Seval_d J U R D F m G)
    (gd : M.mem g D) (rd : Rd_entry_d r d F) (ia : Rd_entry_d i a g) (jb : Rd_entry_d j b g) :
    (Sop_d J 0 d i j → (Ssat_d J U R D F m r g ↔ M.mem a b)) ∧
    (Sop_d J 1 d i j → (Ssat_d J U R D F m r g ↔ a = b)) := by
  constructor
  · intro op
    rw [ssat_op_l J Z pr ev rd 0 op g,and_iff_right gd]
    constructor
    · rintro ⟨x,y,ix,jy,xy⟩
      obtain rfl := fn.1.2 i a x ia ix
      obtain rfl := fn.1.2 j b y jb jy
      exact ((sm.2 a b).mp xy).2.2
    exact fun ab => ⟨a,b,ia,jb,(sm.2 a b).mpr
      ⟨fn.output_mem_of_pairMember ia,fn.output_mem_of_pairMember jb,ab⟩⟩
  intro op
  rw [ssat_op_l J Z pr ev rd 1 op g,and_iff_right gd]
  constructor
  · rintro ⟨x,ix,jx⟩
    exact (fn.1.2 i a x ia ix).trans (fn.1.2 j b x jb jx).symm
  rintro rfl
  exact ⟨a,ia,jb⟩

set_option maxHeartbeats 2900000 in
theorem gh_moving_same_atom (real : Baire_d J w L) (xr : M.mem x L) (yr : M.mem y L)
    (tb : M.TransitiveSet B) (tc : M.TransitiveSet C)
    (left : GhMovingInput Z B w q x α U D m F k g R)
    (right : GhMovingInput Z C w q y β V E m F k h S)
    (rd : Rd_entry_d r d F) (iw : M.mem i w) (jw : M.mem j w)
    (op : Sop_d J 0 d i j ∨ Sop_d J 1 d i j) :
    Ssat_d J U R D F m r g ↔ Ssat_d J V S E F m r h := by
  obtain ⟨one,_,gd,_,_,tab⟩ := left
  obtain ⟨two,_,he,_,_,tab'⟩ := right
  obtain ⟨_,_,sp,pr,sm,ev⟩ := gh_hold_contents Z tab
  obtain ⟨_,_,sq,_,sn,ev'⟩ := gh_hold_contents Z tab'
  have fn := (sp.2 g (tb D sp.1 g gd)).mp gd
  have gn := (sq.2 h (tc E sq.1 h he)).mp he
  obtain ⟨a,_,ia⟩ := fn.2.2 i iw
  obtain ⟨b,_,ib⟩ := gn.2.2 i iw
  obtain ⟨c,_,jc⟩ := fn.2.2 j jw
  obtain ⟨d,_,jd⟩ := gn.2.2 j jw
  have diag := gh_moving_diagram Z real xr yr one two ia ib jc jd
  have l := gh_moving_atom_read Z fn pr sm ev gd rd ia jc
  have r := gh_moving_atom_read Z gn pr sn ev' he rd ib jd
  rcases op with o|o
  · exact (l.1 o).trans (diag.2.trans (r.1 o).symm)
  exact (l.2 o).trans (diag.1.trans (r.2 o).symm)

set_option maxHeartbeats 4300000 in
theorem gh_moving_atomic (real : Baire_d J w L) (xr : M.mem x L) (yr : M.mem y L)
    (start : GhMovingAt Z (ghRichOriginal φ) w x r a B)
    (pair : GhMovingPair Z φ w x y r a B C s α β U D W P m F k g h R S)
    (lm : M.mem l m) (ld : Rd_entry_d l d F) (iw : M.mem i w) (jw : M.mem j w)
    (op : Sop_d J 0 d i j ∨ Sop_d J 1 d i j) :
    Ssat_d J U R D F m l g ↔ Ssat_d J W S P F m l h := by
  have hw := real.1
  obtain ⟨_,_,_,tb,_⟩ := gh_moving_frame Z hw φ start
  obtain ⟨_,_,_,_,third,left,right,_,⟨b,A,f,V,E,two,second,step,rc⟩,_⟩ := pair
  obtain ⟨tr,rud,wb,ta,ra,ba,_⟩ := gh_moving_frame Z hw φ two
  obtain ⟨m',F',k',u,c,Y,H,tape,tab,km,ue,_⟩ :=
    gh_moving_input Z hw ta ra second (gh_moving_member Z second)
  obtain ⟨_,rfl,rfl,rfl⟩ := gh_moving_same_program Z hw left.1 tape
  have input : GhMovingInput Z A w r y α V E m F k u Y := ⟨tape,km,ue,c,H,tab⟩
  obtain ⟨tc,_,_,_,_,el,rs,yy,_,_,keep⟩ := step
  have map : GhHullMap Z w C b A f := ⟨ta,gh_thin_small Z hw two.1,ta b ba,keep,el⟩
  obtain ⟨v,T,_,_,uv,out,move⟩ :=
    gh_moving_image Z hw map ra tc rc tr rud wb rs yy second third input
  exact (gh_moving_same_atom Z real xr yr tb ta left input ld iw jw op).trans
    ((move.rows l lm u ue v uv).2.trans (gh_moving_same_atom Z real yr xr tc tc out right ld iw jw op))

#print axioms gh_moving_atom_read
#print axioms gh_moving_same_atom
#print axioms gh_moving_atomic
end UltimateL.Intro.RankMarker
