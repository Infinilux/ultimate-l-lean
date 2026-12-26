import UltimateL_WoodinGHMovingDiagram

/-! A non-vacuous strict child for the moving branch. Minimize only
among reachable splits at the two actual initial assignments. The
winning witness is chosen before the opponent's response. -/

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

set_option maxHeartbeats 3400000 in
theorem gh_moving_nor (pr : Sfm_d J w m F) (ev : Seval_d J U R D F m G)
    (ev' : Seval_d J W S P F m H) (lm : M.mem l m)
    (ld : Rd_entry_d l d F) (op : Sop_d J 2 d i j) (il : M.mem i l) (jl : M.mem j l)
    (path : GhMovingPath Z w U R D W S P F m k g h l g h) :
    ∃ o, GhMovingEdge Z w U R D W S P F m l g h o g h := by
  obtain ⟨_,gd,hp,_,_,_,_,sign,_⟩ := path
  have sub t (tl : M.mem t l) := pr.2.1.1.transitive l lm t tl
  have old := ssat_nor_l J Z pr ev ld op gd
  have new := ssat_nor_l J Z pr ev' ld op hp
  rcases sign with p|n
  · have neither := old.mp p.1
    rcases Classical.byContradiction (fun no => p.2 (new.mpr no)) with hit|hit
    · exact ⟨i,lm,gd,hp,sub i il,il,gd,hp,d,i,j,ld,.inl ⟨op,il,jl,.inl rfl,rfl,rfl,
        .inl ⟨p,hit,fun yes => neither (.inl yes)⟩⟩⟩
    exact ⟨j,lm,gd,hp,sub j jl,jl,gd,hp,d,i,j,ld,.inl ⟨op,il,jl,.inr rfl,rfl,rfl,
      .inl ⟨p,hit,fun yes => neither (.inr yes)⟩⟩⟩
  have neither := new.mp n.1
  rcases Classical.byContradiction (fun no => n.2 (old.mpr no)) with hit|hit
  · exact ⟨i,lm,gd,hp,sub i il,il,gd,hp,d,i,j,ld,.inl ⟨op,il,jl,.inl rfl,rfl,rfl,
      .inr ⟨n,hit,fun yes => neither (.inl yes)⟩⟩⟩
  exact ⟨j,lm,gd,hp,sub j jl,jl,gd,hp,d,i,j,ld,.inl ⟨op,il,jl,.inr rfl,rfl,rfl,
    .inr ⟨n,hit,fun yes => neither (.inr yes)⟩⟩⟩

set_option maxHeartbeats 6400000 in
theorem gh_moving_exit (real : Baire_d J w L) (xr : M.mem x L) (yr : M.mem y L)
    (start : GhMovingAt Z (ghRichOriginal φ) w x r a B)
    (pair : GhMovingPair Z φ w x y r a B C s α β U D W P m F k g h R S) :
    ∃ l d i j, GhMovingPath Z w U R D W S P F m k g h l g h ∧
      Rd_entry_d l d F ∧ Sop_d J 3 d i j ∧ M.mem i w ∧ M.mem j l ∧
      ((∃ z b, M.mem z U ∧ Senv_update_d J g i z b ∧ Ssat_d J U R D F m j b ∧
        ∀ v, M.mem v W → ∃ c, Senv_update_d J h i v c ∧
          GhMovingEdge Z w U R D W S P F m l g h j b c) ∨
       (∃ v c, M.mem v W ∧ Senv_update_d J h i v c ∧ Ssat_d J W S P F m j c ∧
        ∀ z, M.mem z U → ∃ b, Senv_update_d J g i z b ∧
          GhMovingEdge Z w U R D W S P F m l g h j b c)) := by
  obtain ⟨_,_,_,tb,rb,_⟩ := gh_moving_frame Z real.1 φ start
  have saved := pair
  obtain ⟨_,_,_,_,_,⟨_,km,gd,_,_,src⟩,⟨_,_,hp,_,_,dst⟩,root,
    ⟨_,_,_,_,_,_,_,arrow,rc⟩,_⟩ := saved
  obtain ⟨wb,ub,sp,pr,_,ev⟩ := gh_hold_contents Z src
  obtain ⟨wc,vc,sq,_,_,ev'⟩ := gh_hold_contents Z dst
  have old := gh_move_stable Z tb rb wb ub sp
  have new := gh_move_stable Z arrow.1 rc wc vc sq
  obtainₛ Q,read := ⟪l ∈ m | ghMovingPath_sat_l(w,U,R,D,W,S,P,F,m,k,g,h,l,g,h)⟫ using J
  obtain ⟨l,lq,least⟩ := KP.mem_minimal_exists_d K ⟨k,(read k).mpr ⟨km,root⟩⟩
  obtain ⟨lm,path⟩ := (read l).mp lq
  have sign := path.2.2.2.2.2.2.2.1
  obtain ⟨d,ld⟩ := (pr.2.1.2.2 l).mp lm
  have exclude {i j} (iw : M.mem i w) (jw : M.mem j w)
      (op : Sop_d J 0 d i j ∨ Sop_d J 1 d i j) : False := by
    have same := gh_moving_atomic Z φ real xr yr start pair lm ld iw jw op
    exact sign.elim (fun p => p.2 (same.mp p.1)) (fun n => n.2 (same.mpr n.1))
  rcases pr.2.2 l d ld with ⟨i,j,op,iw,jw⟩|⟨i,j,op,iw,jw⟩|⟨i,j,op,il,jl⟩|⟨i,j,op,iw,jl⟩
  · exact (exclude iw jw (.inl op)).elim
  · exact (exclude iw jw (.inr op)).elim
  · obtain ⟨o,edge⟩ := gh_moving_nor Z pr ev ev' lm ld op il jl path
    obtain ⟨ol,reach⟩ := gh_moving_follow Z path edge
    exact (least o ((read o).mpr ⟨edge.2.2.2.1,reach⟩) ol).elim
  refine ⟨l,d,i,j,path,ld,op,iw,jl,?_⟩
  have jm := pr.2.1.1.transitive l lm j jl
  have left := ssat_exists_l J Z pr ev ld op gd
  have right := ssat_exists_l J Z pr ev' ld op hp
  rcases sign with p|n
  · obtain ⟨z,b,zu,up,hit⟩ := left.mp p.1
    refine .inl ⟨z,b,zu,up,hit,?_⟩
    intro v vw
    obtain ⟨c,put,_⟩ := senv_update_exists_l J Z (new h hp).1 iw vw
    exact ⟨c,put,lm,gd,hp,jm,jl,(old g gd).2 i iw z zu b up,(new h hp).2 i iw v vw c put,
      d,i,j,ld,.inr ⟨op,iw,rfl,⟨z,zu,up⟩,⟨v,vw,put⟩,
        .inl ⟨p,hit,fun yes => p.2 (right.mpr ⟨v,c,vw,put,yes⟩)⟩⟩⟩
  obtain ⟨v,c,vw,put,hit⟩ := right.mp n.1
  refine .inr ⟨v,c,vw,put,hit,?_⟩
  intro z zu
  obtain ⟨b,up,_⟩ := senv_update_exists_l J Z (old g gd).1 iw zu
  exact ⟨b,up,lm,gd,hp,jm,jl,(old g gd).2 i iw z zu b up,(new h hp).2 i iw v vw c put,
    d,i,j,ld,.inr ⟨op,iw,rfl,⟨z,zu,up⟩,⟨v,vw,put⟩,
      .inr ⟨n,hit,fun yes => n.2 (left.mpr ⟨z,b,zu,up,yes⟩)⟩⟩⟩

#print axioms gh_moving_nor
#print axioms gh_moving_exit
end UltimateL.Intro.RankMarker
