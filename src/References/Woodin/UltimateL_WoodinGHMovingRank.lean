import UltimateL_WoodinGHMovingInput

/-! After an echo the new relative height need only dominate the old
one. This suffices to test the old real in the larger carrier. -/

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

include hw in
set_option maxHeartbeats 2300000 in
theorem gh_moving_bound (map : GhHullMap Z w T B C f) (tt : M.TransitiveSet T)
    (oa : M.IsOrdinal α) (ab : Rd_entry_d α β f) : M.MemberSubset α β := by
  obtain ⟨c,S,d,P,mc,mt,emb⟩ := map.2.2.2.2
  have ob := emb.ordinal_l Z hw map.1 tt mc mt ab oa
  rcases KP.ordinal_trichotomy_l K oa ob with rfl|lt|lt
  · exact fun _ => id
  · exact ob.transitive α lt
  exfalso
  have fn := emb.1.1
  have ac := fn.input_mem_of_pairMember ab
  obtainₛ L,bad := ⟪i ∈ α | ∃ j ∈ i, rd_entry0_sat_l(i,j,f)⟫
  obtain ⟨b,_,bb⟩ := fn.2.2 β (map.1 α ac β lt)
  have bl := (bad β).mpr ⟨lt,b,(emb.member_l J Z hw mc mt bb ab).mp lt,bb⟩
  obtain ⟨i,il,least⟩ := KP.mem_minimal_exists_d K ⟨β,bl⟩
  obtain ⟨ia,j,ji,ij⟩ := (bad i).mp il
  have ja := oa.transitive i ia j ji
  obtain ⟨k,_,jk⟩ := fn.2.2 j (map.1 α ac j ja)
  exact least j ((bad j).mpr ⟨ja,k,(emb.member_l J Z hw mc mt jk ij).mp ji,jk⟩) ji

include Z in
set_option maxHeartbeats 3300000 in
theorem gh_moving_rank_up (tb : M.TransitiveSet B) (tc : M.TransitiveSet C)
    (ub : M.mem U B) (vc : M.mem V C) (left : Vr_d B α U) (right : Vr_d C β V)
    (le : M.MemberSubset α β) (tu : M.mem t U) (inC : M.mem t C) : M.mem t V := by
  obtain ⟨D,F,db,_,h⟩ := left
  obtain ⟨E,G,_,_,k⟩ := right
  have ord := (h U ub).1
  have fn := (h U ub).2.1
  have gn := (k V vc).2.1
  obtainₛ L,bad := ⟪δ ∈ α | ∃ P Q, rd_entry0_sat_l(δ,P,F) ∧ rd_entry0_sat_l(δ,Q,G) ∧
    ∃ z ∈ P, z ∈ C ∧ ¬ z ∈ Q⟫
  have down {A X i j z} (low : M.MemberSubset i α) (inc : M.MemberSubset i j) (zc : M.mem z C)
      (step : Vc_step_d i D F A z) (other : Vc_step_d j E G X z)
      (za : M.mem z A) (nz : ¬ M.mem z X) : ∃ γ, M.mem γ L ∧ M.mem γ i := by
    obtain ⟨γ,gi,P,_,fp,sub⟩ := step.mp za
    obtain ⟨Q,qe,gq⟩ := gn.2.1 γ (le γ (low γ gi))
    apply Classical.byContradiction
    intro none
    apply nz
    refine other.mpr ⟨γ,inc γ gi,Q,qe,gq,?_⟩
    intro u uz
    exact Classical.byContradiction fun nu =>
      none ⟨γ,(bad γ).mpr ⟨low γ gi,P,Q,fp,gq,u,sub u uz,tc z zc u uz,nu⟩,gi⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨γ,gl,_⟩ := down (fun _ => id) le inC (h t (tb U ub t tu)).2.2.2 (k t inC).2.2.2 tu no
  obtain ⟨δ,dl,first⟩ := KP.mem_minimal_exists_d K ⟨γ,gl⟩
  obtain ⟨da,P,Q,fp,gq,z,zp,zc,nz⟩ := (bad δ).mp dl
  have pd := (fn.bound_l fp).2
  have qe := (gn.bound_l gq).2
  have zb := tb P (tb D db P pd) z zp
  obtain ⟨i,il,id'⟩ := down (ord.transitive δ da) (fun _ => id) zc
    ((h z zb).2.2.1 δ da P pd fp) ((k z zc).2.2.1 δ (le δ da) Q qe gq) zp nz
  exact first i il id'

#print axioms gh_moving_bound
#print axioms gh_moving_rank_up
end UltimateL.Intro.RankMarker
