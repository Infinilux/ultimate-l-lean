import UltimateL_WoodinIssue30ActualStarPair
import UltimateL_WoodinBoundedHomReturn
import YesMetaZFC.Model.Forcing.Boolean.Trivial
/-!
# The ordinary zero stage is literally a stage of the given collapse

We prove surjectivity of its check embedding using internal name
induction for the singleton generic. We do not assume it is equal
to the ground structure or identify separate quotient types.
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

local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=Λ) C j

theorem one_condition {o K P U : M.Domain}
    (empty : ∀ x, ¬ M.mem x o) (low : Levy Z w o K P U)
    {g : M.Domain → Prop} (gen : Generic_d M P U P g) : g = (· = o) := by
  have unique p (hp : M.mem p P) : p = o := by
    have h := (low.conditions p).mp hp
    apply Z.1.eq_of_same_members
    intro t
    refine iff_of_false (fun ht => ?_) (empty t)
    obtain ⟨a,b,pair⟩ := h.1.1.1.1 _ ht
    obtain ⟨ξ,dead,_⟩ := h.2 a b ⟨_,pair,ht⟩
    exact empty ξ dead
  obtain ⟨p,gp⟩ := gen.inhabited
  have only q h := unique q (gen.proper q h).1
  funext q
  exact propext ⟨only q,fun eq => ((only p gp).trans eq.symm) ▸ gp⟩

theorem onto_at_zero {o K P U : M.Domain}
    (empty : ∀ x, ¬ M.mem x o) (low : Levy Z w o K P U)
    {g : M.Domain → Prop} (gen : Generic_d M P U P g)
    (i : FullMap M (extension_l M Z P U P g))
    (ci : ∀ a, Gval_d M P U P g a (i.map a)) :
    Function.Surjective i.map := by
  have eq := one_condition C empty low gen
  subst g
  obtain ⟨k,ck,full,_⟩ := check_map_l (Levy.poset Z low) Z gen (show o = o from rfl)
  have agree : i.map = k := funext fun a =>
    ((gval_check_map_l (Levy.poset Z low) Z gen (show o = o from rfl) k ck a _).mp (ci a)).symm
  rw [agree]
  exact trivial_check_onto_l (Levy.poset Z low) Z gen k ck full

include hw lim wl L orig ground in
theorem zero_stage : ∃ s : Stage, Function.Surjective s.j.map := by
  obtain ⟨o,empty,ow⟩ := hw.1.1
  have ol := lim.1.transitive w wl o ow
  obtain ⟨K,P,U,low⟩ := levy_exists Z w o
  obtain ⟨gen,h,keep⟩ := levy_step C low L (lim.1.mem ol) (lim.1.transitive o ol) hw orig
  obtain ⟨i,ci⟩ := check_embedding Z (Levy.poset Z low) gen
  have eq a : h (i.map a) = j.map a := by
    obtain ⟨p,t,hp,ct,val⟩ := ci a
    have lifted : Gval_d M B S B H a (h (i.map a)) :=
      ⟨p,t,hp.2,ct,keep.values _ _ val⟩
    exact lifted.unique_l (Levy.poset Z L) Z orig (ground a)
  exact ⟨⟨o,ol,K,P,U,low,gen,i,⟨h,keep.inj,keep.full⟩,ci,eq⟩,
    onto_at_zero C empty low gen i ci⟩

#print axioms one_condition
#print axioms onto_at_zero
#print axioms zero_stage
end UltimateL.Intro.WeakCollapse.Steel66
