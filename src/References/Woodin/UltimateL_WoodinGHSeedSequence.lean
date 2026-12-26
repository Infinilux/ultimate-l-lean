import UltimateL_WoodinGHSeedMeet

/-! Countable completeness for sequences whose graph is actually in the source.
The proof also works for an arbitrary index set fixed setwise and pointwise. -/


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
set_option maxHeartbeats 3800000 in
theorem gh_seed_sequence (aa : Rd_entry_d A A f)
    (fixed : ∀ i, M.mem i A → Rd_entry_d i i f)
    (gc : M.mem g C) (fn : M.IsSetFunctionFromTo J g A H) :
    ∃ D, M.mem D H ∧ ∀ x, M.mem x D ↔
      M.mem x p ∧ ∀ i, M.mem i A → ∀ X, Rd_entry_d i X g → M.mem x X := by
  obtain ⟨R,rc',ran⟩ := rc.exists_l K .range gc gc gc
  have rh : M.MemberSubset R H := by
    intro X xr
    obtain ⟨i,ix⟩ := (ran X).mp xr
    exact fn.output_mem_of_pairMember ix
  obtain ⟨c,S,d,Y,mc,mt,emb⟩ := map.2.2.2.2
  obtain ⟨R',_,rr⟩ := emb.1.1.2.2 R rc'
  obtain ⟨g',_,gg⟩ := emb.1.1.2.2 g gc
  have onto : ∀ t, M.mem t R' → ∃ X, M.mem X R ∧ Rd_entry_d X t f := by
    let ρ (R g : M.Domain) : Env M 3 := ⟨fun i => [R,A,g].get i,fun _ => R⟩
    let ψ : Formula 1 4 := .existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 4))
    have law := gh_seed_all Z hw map tt ψ (by simp -implicitDefEqProofs [ψ])
      (.existsMem _ (rd_entry0_delta_l ..)) (ρ R g) (ρ R' g')
      (Fin.cases rr (Fin.cases aa (Fin.cases gg (fun i => i.elim0)))) 0
    simp only [ψ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1] at law
    have cover : ∀ t, M.mem t R' → ∃ i, M.mem i A ∧ Rd_entry_d i t g' := law.mp (by
      intro X xr
      obtain ⟨i,ix⟩ := (ran X).mp xr
      exact ⟨i,fn.input_mem_of_pairMember ix,ix⟩)
    have tog := (emb.function_l Z hw map.1 tt mc mt aa rr gg)
    intro t tr
    obtain ⟨i,ia,it⟩ := cover t tr
    obtain ⟨X,_,ix⟩ := fn.2.2 i ia
    have xr := (ran X).mpr ⟨i,ix⟩
    obtain ⟨z,_,xz⟩ := emb.1.1.2.2 X (map.1 R rc' X xr)
    have iz := (emb.entry_l Z hw map.1 tt mc mt (fixed i ia) xz gg).mp ix
    have bound : Fn0_d A R g := by
      apply fn0_of_function_l K
      exact ⟨fn.1,fn.2.1,
        fun i ia => by
          obtain ⟨v,_,iv⟩ := fn.2.2 i ia
          exact ⟨v,(ran v).mpr ⟨i,iv⟩,iv⟩⟩
    exact ⟨X,xr,(fn0_function_l K (tog.mp bound)).1.2 i z t iz it ▸ xz⟩
  obtain ⟨D,dh,meet⟩ := gh_seed_exact Z hw map rc tt seed rr rh onto
  refine ⟨D,dh,fun x => (meet x).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · exact fun h i _ X ix => h X ((ran X).mpr ⟨i,ix⟩)
  intro h X xr
  obtain ⟨i,ix⟩ := (ran X).mp xr
  exact h i (fn.input_mem_of_pairMember ix) X ix

#print axioms gh_seed_sequence
end UltimateL.Intro.RankMarker
