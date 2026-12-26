import UltimateL_WoodinGHSeedCompleteLaw

/-! Evaluate a source representative at the new point after moving its graph.
Only the range of the individual function needs to belong to C. -/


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

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable (seed : GhSeedPoint (M:=M) C f p s H)

set_predicate GhSeedValue / ghSeedValue_m (f s g a) in M using Z.1, J :=
  ⟪∃ g', rd_entry0_sat_l(g,g',f) ∧ rd_entry0_sat_l(s,a,g')⟫

include hw map rc tt in
set_option maxHeartbeats 2400000 in
theorem gh_seed_move_function (pp : Rd_entry_d p p' f) (gc : M.mem g C) (fn : Fn0_d p C g) :
    ∃ X X' g', Rd_entry_d g g' f ∧ Rd_entry_d X X' f ∧
      M.mem X' T ∧ Fn0_d p X g ∧ Fn0_d p' X' g' := by
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  obtain ⟨X,xc,ran⟩ := rc.exists_l K .range gc gc gc
  obtain ⟨X',xt,xx⟩ := emb.1.1.2.2 X xc
  obtain ⟨g',_,gg⟩ := emb.1.1.2.2 g gc
  have fg := fn0_function_l K fn
  have bound : Fn0_d p X g := by
    apply fn0_of_function_l K
    refine ⟨fg.1,fg.2.1,?_⟩
    intro x xp
    obtain ⟨a,_,xa⟩ := fg.2.2 x xp
    exact ⟨a,(ran a).mpr ⟨x,xa⟩,xa⟩
  exact ⟨X,X',g',gg,xx,xt,bound,(emb.function_l Z hw map.1 tt mc mt pp xx gg).mp bound⟩

include hw map rc tt seed in
theorem gh_seed_evaluate (gc : M.mem g C) (fn : Fn0_d p C g) :
    ∃ a, M.mem a T ∧ GhSeedValue (M:=M) f s g a := by
  obtain ⟨_,_,pp,sp,_⟩ := seed
  obtain ⟨_,X',g',gg,_,xt,_,fg⟩ := gh_seed_move_function Z hw map rc tt pp gc fn
  obtain ⟨a,ax,sa⟩ := (fn0_function_l K fg).2.2 s sp
  exact ⟨a,tt X' xt a ax,g',gg,sa⟩

include hw map rc tt seed in
theorem gh_seed_value_unique (gc : M.mem g C) (fn : Fn0_d p C g)
    (val : GhSeedValue (M:=M) f s g a) (val' : GhSeedValue (M:=M) f s g b) : a = b := by
  obtain ⟨_,_,pp,_⟩ := seed
  obtain ⟨_,_,g',gg,_,_,_,fg⟩ := gh_seed_move_function Z hw map rc tt pp gc fn
  have ff := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  obtain ⟨u,gu,sa⟩ := val
  obtain ⟨v,gv,sb⟩ := val'
  obtain rfl := ff.1.2 g g' u gg gu
  obtain rfl := ff.1.2 g g' v gg gv
  exact (fn0_function_l K fg).1.2 s a b sa sb

#print axioms gh_seed_move_function
#print axioms gh_seed_evaluate
#print axioms gh_seed_value_unique
end UltimateL.Intro.RankMarker
