import UltimateL_WoodinGHHoldShift

/-! In a return to the first answer, descend below the actual existential
instruction. A loss of the child may occur on either leg of the return. -/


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

set_option maxHeartbeats 4700000 in
set_predicate GhHoldDrop / ghHoldDrop_m (w q x α V U W E D P r u) in M using Z, Z.1, J :=
  ⟪∃ m F k g c a t S R Y H G L, GhExitTape(w,q,x,α,V,m,F,k,g) ∧
    Smem_d(c,V,S) ∧ Smem_d(a,U,R) ∧ Smem_d(t,W,Y) ∧
    Seval_d(V,S,E,F,m,H) ∧ Seval_d(U,R,D,F,m,G) ∧ Seval_d(W,Y,P,F,m,L) ∧
    r ∈ m ∧ u ∈ E ∧ ghNegReach_sat_l(w,V,F,k,g,r,u) ∧ ∃ d i j,
    rd_entry0_sat_l(r,d,F) ∧ gh_ex_edge_read(d,i,j) ∧ i ∈ w ∧ j ∈ r ∧
    ((∃ z ∈ V, ∃ b ∈ E, Senv_update_d(u,i,z,b) ∧ Ssat_d(V,S,E,F,m,j,b) ∧
        ¬ Ssat_d(U,R,D,F,m,j,b)) ∨
      (∃ z ∈ U, ∃ b ∈ D, Senv_update_d(u,i,z,b) ∧ Ssat_d(U,R,D,F,m,j,b) ∧
        ¬ Ssat_d(W,Y,P,F,m,j,b)))⟫

include hw map rc tt rt in
set_option maxHeartbeats 4800000 in
theorem gh_hold_drop (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (bb : Rd_entry_d B B f)
    (base : GhCutFrame Z B w q x α X A)
    (first : GhCutFrame Z C w q x α V E) (third : GhCutFrame Z T w q x α W E')
    (uw : M.MemberSubset U W) (exit : GhExitAt Z w q x α V U E D r u) :
    GhHoldShift (M:=M) f B w V u ∨ GhHoldDrop Z w q x α V U W E D E' r u := by
  classical
  obtain ⟨m,F,k,g,c,a,S,R,H,G,tape,sm,sn,ev,ev',_,_,rm,ue,reach,
    d,i,j,v,b,rd,op,iw,jr,vu,_,up,hit,absent⟩ := exit
  obtain ⟨c₀,S₀,H₀,src⟩ := gh_hold_table Z hw map.1 rc first tape
  obtain ⟨c',S',H',dst⟩ := gh_hold_table Z hw tt rt third tape
  obtain ⟨_,_,_,pr,s₀,_⟩ := gh_hold_contents Z src
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sm s₀
  obtain ⟨_,_,_,_,s₁,ev₁⟩ := gh_hold_contents Z dst
  have wb := (gh_hold_domain Z base).1
  have vw := gh_hold_levels Z hw map rc tt rt base first third
  have rows := gh_hold_transfer Z hw map rc tt rt tb rb wb src dst vw
  rcases gh_hold_shift Z hw map tt tb wb bb src dst rows rm ue with uu|moved
  · refine .inr ⟨m,F,k,g,c,a,c',S,R,S',H,G,H',tape,sm,sn,s₁,ev,ev',ev₁,rm,ue,reach,
      d,i,j,rd,op,iw,jr,?_⟩
    have jm := pr.2.1.1.transitive r rm j jr
    by_cases yes : Ssat_d J V S E F m r u
    · obtain ⟨z,h,zv,upd,ok⟩ := (ssat_exists_l J Z pr ev rd op ue).mp yes
      exact .inl ⟨z,zv,h,gh_hold_sat_mem Z pr ev jm ok,upd,ok,absent z zv h upd⟩
    refine .inr ⟨v,vu,b,gh_hold_sat_mem Z pr ev' jm hit,up,hit,?_⟩
    intro ok
    have old := (gh_hold_pullback Z src dst rows rd op ue uu).mpr ⟨v,b,uw v vu,up,ok⟩
    exact yes ((ssat_exists_l J Z pr ev rd op ue).mpr old)
  exact .inl moved

#print axioms gh_hold_drop
end UltimateL.Intro.RankMarker
