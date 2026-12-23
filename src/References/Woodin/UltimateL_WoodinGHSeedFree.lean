import UltimateL_WoodinGHSeedUltra

/-! All co-singletons are large, even without a setwise fixed support B. -/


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

include hw map rc tt seed in
set_option maxHeartbeats 2300000 in
theorem gh_seed_free (ap : M.mem a p) :
    ∃ A, M.mem A H ∧ ∀ x, M.mem x A ↔ M.mem x p ∧ x ≠ a := by
  have st := seed
  obtain ⟨_,pc,_,_,out,tr⟩ := st
  have ac := map.1 p pc a ap
  obtain ⟨a',_,aa⟩ := (gh_echo_elem_inj Z
    (show GhEchoElem Z w C T f from map.2.2.2.2)).1.2.2 a ac
  obtain ⟨D,pair⟩ := rd_fun_exists_l K .pair a a a
  have dc' := rc .pair a a a ac ac ac D pair
  have one x : M.mem x D ↔ x = a := (pair x).trans ⟨fun h => h.elim id id,Or.inl⟩
  have dp : M.MemberSubset D p := fun x hx => (one x).mp hx ▸ ap
  obtain ⟨X,field,ultra⟩ := gh_seed_ultra Z hw map rc tt seed
  have dx := (field D).mpr ⟨dc',dp⟩
  obtain ⟨A,ax,cut⟩ := ultra.field.diff D dx
  refine ⟨A,?_,fun x => (cut x).trans (and_congr_right fun _ => not_congr (one x))⟩
  rcases ultra.decides D A dx ax cut with dh|ah
  · obtain ⟨_,_,D',dd,sd⟩ := (tr D).mp dh
    let ρ (D a : M.Domain) : Env M 2 := ⟨fun i => [D,a].get i,fun _ => D⟩
    let ψ : Formula 1 3 := .conj (Formula.subset .newest (.bound 2)) (Formula.subset (.bound 2) .newest)
    have read := gh_seed_all Z hw map tt ψ ⟨(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,
        (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
      (.conj (.atom ..) (.atom ..)) (ρ D a) (ρ D' a')
      (Fin.cases dd (Fin.cases aa (fun i => i.elim0))) 0
    simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff] at read
    have eq : M.MemberSubset s a' ∧ M.MemberSubset a' s := read.mp (by
      intro x xd
      obtain rfl := (one x).mp xd
      exact ⟨fun _ h => h,fun _ h => h⟩) s sd
    have sa := Z.1.eq_of_same_members s a' (fun x => ⟨eq.1 x,eq.2 x⟩)
    subst s
    exact (out a ac aa).elim
  exact ah

#print axioms gh_seed_free
end UltimateL.Intro.RankMarker
