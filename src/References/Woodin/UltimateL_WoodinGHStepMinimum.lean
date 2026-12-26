import UltimateL_WoodinGHHoldExitDerivation

/-! Extract the first genuine gain of truth under an arbitrary bound
on the internal program. All lower rows agree on all source assignments. -/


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

set_option maxHeartbeats 3300000 in
set_predicate GhStepAt / ghStepAt_m (w V U S R E D F m r u) in M using J, Z, Z.1 :=
  ⟪r ∈ m ∧ u ∈ E ∧ ¬ Ssat_d(V,S,E,F,m,r,u) ∧ Ssat_d(U,R,D,F,m,r,u) ∧
    (∀ l ∈ r, ∀ h ∈ E, Ssat_d(V,S,E,F,m,l,h) ↔ Ssat_d(U,R,D,F,m,l,h)) ∧
    ∃ d i j v b, rd_entry0_sat_l(r,d,F) ∧ gh_ex_edge_read(d,i,j) ∧ i ∈ w ∧ j ∈ r ∧
      v ∈ U ∧ ¬ v ∈ V ∧ Senv_update_d(u,i,v,b) ∧ Ssat_d(U,R,D,F,m,j,b) ∧
      ∀ z ∈ V, ∀ h, Senv_update_d(u,i,z,h) → ¬ Ssat_d(U,R,D,F,m,j,h)⟫

set_option maxHeartbeats 2700000 in
theorem gh_step_minimum
    (small : GhStableSpace Z w V E) (vu : M.MemberSubset V U) (ed : M.MemberSubset E D)
    (old : Smem_d J c V S) (new : Smem_d J a U R) (pr : Sfm_d J w m F)
    (tab : Seval_d J V S E F m H) (tbl : Seval_d J U R D F m G)
    (ord : M.IsOrdinal L) (lm : M.MemberSubset L m) (kl : M.mem k L) (ge : M.mem g E)
    (diff : ¬ (Ssat_d J V S E F m k g ↔ Ssat_d J U R D F m k g)) :
    ∃ r u, M.mem r L ∧ GhStepAt Z w V U S R E D F m r u := by
  have slice : GhRankSlice Z F L :=
    ⟨fun r _ i j rl _ _ ir jr =>
      ⟨ord.transitive r rl i ir,ord.transitive r rl j jr⟩,
      fun r _ _ j rl _ _ jr => ord.transitive r rl j jr⟩
  obtain ⟨r,d,i,j,u,v,b,rl,rd,op,iw,jr,jl,ue,hit,out,up,yes,avoid,prev⟩ :=
    gh_rank_exit_of_disagreement Z small vu ed old new pr tab tbl lm slice kl ge diff
  have pos := (ssat_exists_l J Z pr tbl rd op (ed u ue)).mpr ⟨v,b,hit,up,yes⟩
  refine ⟨r,u,rl,lm r rl,ue,?_,pos,fun l lr => prev l (ord.transitive r rl l lr) lr,
    d,i,j,v,b,rd,op,iw,jr,hit,out,up,yes,avoid⟩
  intro existsOld
  obtain ⟨z,h,zv,upd,sat⟩ := (ssat_exists_l J Z pr tab rd op ue).mp existsOld
  exact avoid z zv h upd ((prev j jl jr h ((small u ue).2 i iw z zv h upd)).mp sat)

#print axioms gh_step_minimum
end UltimateL.Intro.RankMarker
