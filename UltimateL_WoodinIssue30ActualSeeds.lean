import UltimateL_WoodinIssue30ComparePrefix
/-!
# Actual seeds for every selected member of the small tower

Apply the existing quotient to the identity graph on that condition.
This turns the intersection with the uncollapsed hull into an element
of the same K. Intersecting a seed with an image can therefore be
tested using only elements of K.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


open UltimateL.Sealing ProductLevy
variable {K W : Structure.{0}}
def HasSeed (j : W.Domain → K.Domain) (p : W.Domain) :=
  ∃ A z, W.IsUnionOf A p ∧ K.mem z (j p) ∧
    ∀ t, K.mem t z ↔ ∃ a, W.mem a A ∧ j a = t

section
variable (h : M.Models KP)
set_predicate IdentityOn / identityOn_m (a:2) bound in M using h.1 :=
  ⟪∀ z ∈ a[0] , Rd_entry_d(z,z,a[1] )⟫
end
noncomputable def identityQ : Lr_formula := ⟨2,identityOn_m,identityOn_m_freeClosed⟩

variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ}
  {R : List Request} {ψ : Rt_form_m 4} (s : SmallFactor D Λ V b R ψ)

theorem SmallFactor.selected_seed (q : OnStages Φ) (idq : identityQ ∈ Φ)
    {p : D.left.Domain} (hp : M.mem p.val s.G) : HasSeed s.j p := by
  have ht := (s.selected p).mp hp
  obtain ⟨_,A,t,un,eq,hit⟩ := (s.stages.seed p).mp ht
  obtain ⟨f,fn,graph⟩ := fn0_identity_l s.native p
  have base := fn0_function_l s.native fn
  let r : Rep C w V X s.π s.native := ⟨p,A,un,f,base.1,base.2.1,ht⟩
  let ρ : Env D.left 2 := ⟨fun i => [p,f].get i,fun _ => p⟩
  have law : Formula.satisfies ρ identityOn_m :=
    (identityOn_sat_l s.native ρ).mpr (fun x hx => (graph x x).mpr ⟨hx,rfl⟩)
  have upper : ∀ z, M.mem z (s.π p) → Rd_entry_d (M:=M) z z (s.π f) :=
    (identityOn_sat_l k (image_env_l s.π ρ)).mp ((s.ground.sat identityQ idq ρ).mp law)
  have atT : Value r t := ⟨t,(s.ground.seed A t).mpr eq,upper t hit⟩
  have val := (q.atoms.lift s.ground r).unique (s.quotient.read r) atT
  refine ⟨A,s.quotient.value r,un,(s.factor.mem _ _).mpr ?_,?_⟩
  · rw [val,s.triangle]
    exact hit
  intro u
  rw [s.factor.mem,val,eq]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [←s.triangle]
  exact ⟨fun h => s.factor.inj h,congrArg s.σ⟩

#print axioms SmallFactor.selected_seed
end UltimateL.Intro.WeakCollapse.Steel66
