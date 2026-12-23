import UltimateL_WoodinGHStepCompetition

/-! Bounded tests of the new point read membership in the old trace. -/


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


set_option maxHeartbeats 3400000 in
set_predicate GhSeedPoint / ghSeedPoint_m (C f p s H) in M using Z.1, J :=
  ⟪∃ p', p ∈ C ∧ rd_entry0_sat_l(p,p',f) ∧ s ∈ p' ∧
    (∀ a ∈ C, ¬ rd_entry0_sat_l(a,s,f)) ∧ GhStepTrace(C,f,p,s,H)⟫

theorem gh_seed_of_step (st : GhStepSeed Z C T f z p s H) :
    GhSeedPoint (M:=M) C f p s H := by
  obtain ⟨p',⟨_,pc,_,pp,_⟩,sp,_,out,read⟩ := st
  exact ⟨p',pc,pp,sp,out,read⟩

include Z in
theorem gh_seed_of_new (pc : M.mem p C) (pp : Rd_entry_d p p' f) (sp : M.mem s p')
    (out : ∀ a, M.mem a C → ¬ Rd_entry_d a s f) :
    ∃ H, GhSeedPoint (M:=M) C f p s H := by
  obtainₛ H,read := ⟪A ∈ C | A ⊆ p ∧ ∃ A', rd_entry0_sat_l(A,A',f) ∧ s ∈ A'⟫
  exact ⟨H,p',pc,pp,sp,out,read⟩

variable (seed : GhSeedPoint (M:=M) C f p s H)

include hw map tt in
theorem gh_seed_all {l : Nat} (ψ : Formula 1 (l+1)) (cl : ψ.FreeClosed) (hd : ψ.IsDelta0)
    (ρ σ : Env M l) (imgs : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) f) (i : Fin l) :
    (∀ x, M.mem x (ρ.bound i) → Formula.satisfies (ρ.push x) ψ) ↔
      ∀ x, M.mem x (σ.bound i) → Formula.satisfies (σ.push x) ψ := by
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  exact (Formula.satisfies_forallMem_iff ρ (.bound i) ψ).symm.trans
    ((smap_delta_l J Z hw map.1 tt mc mt emb (.forallMem (.bound i) ψ) ⟨⟨rfl,rfl⟩,cl⟩
      (.forallMem _ hd) ρ σ imgs).trans (Formula.satisfies_forallMem_iff σ (.bound i) ψ))

include map seed in
theorem gh_seed_read (aa : Rd_entry_d A A' f) (ap : M.MemberSubset A p) :
    M.mem A H ↔ M.mem s A' := by
  obtain ⟨_,_,_,_,_,tr⟩ := seed
  have ff := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  refine ⟨fun ah => ?_,fun sa => (tr A).mpr ⟨ff.input_mem_of_pairMember aa,ap,A',aa,sa⟩⟩
  obtain ⟨_,_,d,ad,sd⟩ := (tr A).mp ah
  exact ff.1.2 A d A' ad aa ▸ sd

include hw map tt seed in
theorem gh_seed_proper (ah : M.mem A H) : ∃ x, M.mem x A := by
  obtain ⟨_,_,_,_,_,tr⟩ := seed
  obtain ⟨ac,_,A',aa,sa⟩ := (tr A).mp ah
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  let ρ (A : M.Domain) : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have read (A) : Formula.satisfies (ρ A) (.existsMem .newest (.mem .newest (.bound 1)) : Formula 1 1) ↔
      ∃ x, M.mem x A ∧ M.mem x A := by
    simp only [Formula.satisfies_existsMem_iff,Formula.satisfies_mem_iff]
    rfl
  have lift := smap_delta_l J Z hw map.1 tt mc mt emb
    (.existsMem .newest (.mem .newest (.bound 1)) : Formula 1 1)
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ (.existsMem _ (.mem ..)) (ρ A) (ρ A') (fun _ => aa)
  obtain ⟨x,xa,_⟩ := (read A).mp (lift.mpr ((read A').mpr ⟨s,sa,sa⟩))
  exact ⟨x,xa⟩

#print axioms gh_seed_all
#print axioms gh_seed_read
#print axioms gh_seed_proper
#print axioms gh_seed_of_step
#print axioms gh_seed_of_new
end UltimateL.Intro.RankMarker
