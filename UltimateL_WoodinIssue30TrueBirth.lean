import UltimateL_WoodinIssue30ZeroStage
/-!
# Uniform complementarity at the actual zero stage, not just per ground poset
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric Window
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : FullMap M T) (ground : ∀ z, Gval_d M B S B H z (j.map z))

open SmallStep OrdinaryMeasures

set_predicate SmallAt / smallAt_m (a:6) bound in M using Z,Z.1,I :=
  ⟪∀ P U, Formula.satisfies_cardinalLess_iff(P,a[0] ) → cond_order_sat_l(P,U,P) →
      qComplements_sat_l(P,U,a[1] ,a[2] ,a[3] ,a[4] ,a[5] )⟫

theorem small_onto {N : Structure.{0}} (c : N.Models ZFC) (e : FullMap M N)
    (onto : Function.Surjective e.map) {A D V W : M.Domain}
    (all : SmallComplement Z Λ w A D V W) :
    SmallComplement (ZFC.models_zf_l c) (e.map Λ) (e.map w)
      (e.map A) (e.map D) (e.map V) (e.map W) := by
  let ρ : Env M 6 := ⟨fun i => [Λ,w,A,D,V,W].get i,fun _ => w⟩
  apply (smallAt_sat_l c (image_env_l e.map ρ)).mp
  apply (formula_image_l e.map onto (fun _ _ => e.mem.symm) smallAt_m ρ).mp
  exact (smallAt_sat_l C ρ).mpr all

include lim wl cof in
theorem unbounded_card : M.IsUncountableCardinal I w Λ := by
  refine ⟨⟨lim.1,?_⟩,wl⟩
  intro a al
  exact (bounded_cardinal C lim cof ⟨a,al,
    ZF.exists_inclusionInjection Z I (show M.MemberSubset a a from fun _ h => h)⟩).2

local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=Λ) C j
include hw lim wl L orig ground in
theorem actual_birth {R A Ω Q D V W : M.Domain} {X : T.Domain}
    (ord : M.IsOrdinal Ω) (pair : GroundPair Z w R A Ω Q D V W)
    (all : SmallComplement Z Λ w Q D V W)
    (read : ∀ y, T.mem y X ↔ StandardRStar Z w Λ B S H y ∧
        Tp_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (Levy.poset Z L) Z orig)))
          (j.map w) (j.map w) (j.map Q) (j.map D) (j.map V) y) :
    RStarHomBirth C L orig (e:=j) X := by
  obtain ⟨s,onto⟩ := zero_stage C hw lim wl L orig j ground
  have el : Elementary s.j.map :=
    fun φ _ ρ => formula_image_l s.j.map onto (fun _ _ => s.j.mem.symm) φ ρ
  have lifted := (image_ground_pair C s.zfc el).mp pair
  have os := image_ordinal_l s.j.map s.j.inj s.j.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l s.zfc))) ord
  refine ⟨s,s.j.map Ω,s.j.map Q,s.j.map D,s.j.map V,s.j.map W,os,
    lifted.2.1,lifted.2.2.1,lifted.2.2.2.1,lifted.2.2.2.2.1,
    small_onto C s.zfc s.j onto all,?_⟩
  intro y
  rw [s.square,s.square,s.square]
  exact read y

#print axioms small_onto
#print axioms unbounded_card
#print axioms actual_birth
end UltimateL.Intro.WeakCollapse.Steel66
