import UltimateL_WoodinGHSeedDelta

/-! The trace meets intersections and decides complements on the actual source field. -/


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

include hw map tt seed in
set_option maxHeartbeats 2000000 in
theorem gh_seed_meet (ah : M.mem A H) (dh : M.mem D H) (ec : M.mem E C)
    (defE : ∀ a, M.mem a E ↔ M.mem a A ∧ M.mem a D) : M.mem E H := by
  have tr := seed
  obtain ⟨p',_,pp,sp,_,read⟩ := tr
  obtain ⟨_,ap,A',aa,sa⟩ := (read A).mp ah
  obtain ⟨_,_,D',dd,sd⟩ := (read D).mp dh
  obtain ⟨E',_,ee⟩ := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1.2.2 E ec
  let ρ (p A D E : M.Domain) : Env M 4 := ⟨fun i => [p,A,D,E].get i,fun _ => p⟩
  let ψ : Formula 1 5 := .imp (.conj (.mem .newest (.bound 2)) (.mem .newest (.bound 3)))
    (.mem .newest (.bound 4))
  have both := gh_seed_all Z hw map tt ψ ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨rfl,rfl⟩⟩
    (.imp (.conj (.mem ..) (.mem ..)) (.mem ..)) (ρ p A D E) (ρ p' A' D' E')
    (Fin.cases pp (Fin.cases aa (Fin.cases dd (Fin.cases ee (fun i => i.elim0))))) 0
  refine (gh_seed_read Z map seed ee (fun x xe => ap x ((defE x).mp xe).1)).mpr ?_
  simp only [ψ,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at both
  exact both.mp (fun a _ => (defE a).mpr) s sp ⟨sa,sd⟩

include hw map tt seed in
set_option maxHeartbeats 2000000 in
theorem gh_seed_decides (ac : M.mem A C) (ap : M.MemberSubset A p) (dc' : M.mem D C)
    (cut : ∀ a, M.mem a D ↔ M.mem a p ∧ ¬ M.mem a A) : M.mem A H ∨ M.mem D H := by
  have st := seed
  obtain ⟨p',_,pp,sp,_⟩ := st
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  obtain ⟨A',_,aa⟩ := fn.2.2 A ac
  obtain ⟨D',_,dd⟩ := fn.2.2 D dc'
  let ρ (p A D : M.Domain) : Env M 3 := ⟨fun i => [p,A,D].get i,fun _ => p⟩
  let ψ : Formula 1 4 := .disj (.mem .newest (.bound 2)) (.mem .newest (.bound 3))
  have one := gh_seed_all Z hw map tt ψ ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    (.disj (.mem ..) (.mem ..)) (ρ p A D) (ρ p' A' D')
    (Fin.cases pp (Fin.cases aa (Fin.cases dd (fun i => i.elim0)))) 0
  rw [gh_seed_read Z map seed aa ap,gh_seed_read Z map seed dd (fun a ad => ((cut a).mp ad).1)]
  simp only [ψ,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff] at one
  exact one.mp (fun a hp => (Classical.em (M.mem a A)).imp id
    (fun ha => (cut a).mpr ⟨hp,ha⟩)) s sp

#print axioms gh_seed_meet
#print axioms gh_seed_decides
end UltimateL.Intro.RankMarker
