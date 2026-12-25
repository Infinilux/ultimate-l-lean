import UltimateL_WoodinIssue30LocalReading
import UltimateL_WoodinBoundedHomReturn

/-!
# Issue 30: local signs at the given collapse, not a replacement H

For each real of ℝ* require a branch of just one sound sign at
the selected birth stage. The tree can vary with the real and its
alphabet is unrestricted. We do not require an enumeration of the
stages, an identification of the sums chosen by Collection, or
complementarity on reals outside ℝ*. The other hypothesis is the
local tree-production conclusion for cofinally high forcing bounds.
Neither input asserts one fixed pair for all bounds or all reals.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
variable (s : OrdinaryHCStage (w:=w) (δ:=δ) C e)
local_alias "D" => s.model
local_alias "W" => ZFC.models_zf_l s.zfc
local_alias "I₀" => kp_pair_l (ZF.modelsKP W)
local_alias "a" => s.j.map w

include hi g eg in
/-- Return a genuine birth at the same generic. The old comparison
set A belongs to s.model; X belongs to the full extension and may
contain new reals. A and X are not identified as sets. -/
theorem issue30_birth_of_local_readings
    (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ)
    {R A : D.Domain} {X : E.Domain}
    (localAt : ∀ k, D.mem k (s.j.map δ) → ∃ γ, D.IsCardinal I₀ γ ∧ D.mem k γ ∧
      ∃ L Q F V B, GroundPair W a R A L Q F V B ∧
        ∀ P₀ D₀, D.CardinalLess I₀ P₀ γ → Cond_order_d D P₀ D₀ P₀ →
          Cr_force_cover_d (M:=D) P₀ D₀ a Q F V B)
    (sub : ∀ x, E.mem x X → StandardRStar Z w δ P U G x)
    (signed : ∀ x, StandardRStar Z w δ P U G x →
      ∃ L Q F V : D.Domain, D.IsCartesianProduct I₀ Q a L ∧
        Fseq_space_d I₀ a Q F ∧ Tree_d F V ∧
        (∀ y, Fn0_d a a y → Tp_projection_d I₀ a a Q F V y → (D.mem y A ↔ E.mem x X)) ∧
        Tp_projection_d J (e.map w) (e.map w) (s.i.map Q) (s.i.map F) (s.i.map V) x) :
    RStarHomBirth C hi g (e:=e) X := by
  have od := image_ordinal_l s.j.map s.j.inj s.j.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP W)) card.1.1
  obtain ⟨Ω,Q,F,T,S,ord,pair,all⟩ :=
    issue30_cofinal_strict_pair s.zfc od (s.j.mem.mpr card.2) localAt
  refine ⟨s,Ω,Q,F,T,S,ord,pair.2.1,pair.2.2.1,pair.2.2.2.1,pair.2.2.2.2.1,all,?_⟩
  obtain ⟨Ω',_,rfl⟩ := every_ordinal_old Z (Levy.poset Z s.low) s.gen s.j s.ground ord
  obtain ⟨Q',q⟩ := ZF.exists_cartesianProduct Z I w Ω'
  obtain ⟨F',words⟩ := ZF.fseq_space_exists_l I Z hw Q'
  have q' := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    s.j.map s.j.inj s.j.full q
  obtain rfl : Q = s.j.map Q' := W.1.eq_of_same_members _ _ (fun x =>
    (pair.2.1 x).trans (q' x).symm)
  have words' := image_fseq_l Z W s.j.map s.j.inj s.j.full hw pair.1.1 words
  obtain rfl : F = s.j.map F' := W.1.eq_of_same_members _ _ (fun x =>
    (pair.2.2.1 x).trans (words' x).symm)
  intro x
  by_cases r : StandardRStar Z w δ P U G x
  · obtain ⟨L,B,K',V,letters,wt,tree,sound,branch⟩ := signed x r
    have two : Tp_projection_d J (e.map w) (e.map w) (e.map Q') (e.map F') (s.i.map T) x ↔
        ¬ Tp_projection_d J (e.map w) (e.map w) (e.map Q') (e.map F') (s.i.map S) x :=
      projections_complement_on_rstar C hi g eg hw card.2 card.1 s q words
        pair.2.2.2.1 pair.2.2.2.2.1 all r
    rw [← s.square w,← s.square Q',← s.square F'] at two
    rw [← s.square w] at branch
    have same := issue30_read_signed_point s.zfc ZE s.i pair two letters wt tree
      (E.mem x X) sound branch
    rw [s.square w] at same
    exact same.symm.trans (and_iff_right r).symm
  · exact ⟨fun h => (r (sub x h)).elim,fun h => (r h.1).elim⟩

#print axioms issue30_birth_of_local_readings
end UltimateL.Intro.WeakCollapse.ProductLevy
