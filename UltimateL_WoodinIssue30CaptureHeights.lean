import UltimateL_WoodinIssue30CaptureStop
/-!
# Steel 6.7: simultaneous capture at all relevant successor Woodins

Start with any actual countable-tower condition b below Λ and any
object-countable seed. Preserve the b-trace while meeting every
predense task at every successor Woodin in the resulting hull
whose rank contains the support of b. No cofinal omega-sequence
of Woodins is assumed.
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}


set_predicate SuccessorWoodin / successorWoodin_m (δ) in M using I,Z.1 :=
  ⟪woodin_sat_l(δ) ∧ ∃ γ ∈ δ, ∀ ε ∈ δ, woodin_sat_l(ε) → ε ∈ γ⟫

set_predicate Target / target_m (U δ) in M using C,I,Z.1 :=
  ⟪SuccessorWoodin(δ) ∧ ∃ W, v_sat_l(δ,W) ∧ U ∈ W⟫

theorem heights (ord : M.IsOrdinal Λ) (w U : M.Domain) :
    ∃ A, Heights C w A U Λ ∧ ∀ δ, M.mem δ A ↔ M.mem δ Λ ∧ Target C U δ := by
  obtainₛ A, spec := ⟪δ ∈ Λ | Target(U,δ)⟫ using I
  refine ⟨A,⟨ord,fun δ hδ => ((spec δ).mp hδ).1,
    fun δ hδ => ((spec δ).mp hδ).2.1.1,?_,?_⟩,spec⟩
  · intro δ V da rank
    obtain ⟨W,ew,uw⟩ := ((spec δ).mp da).2.2
    exact (ZF.v_unique_l I Z ew rank) ▸ uw
  · intro δ da
    obtain ⟨γ,gd,gap⟩ := ((spec δ).mp da).2.1.2
    exact ⟨γ,gd,fun ε ea ed => gap ε ed ((spec ε).mp ea).2.1.1⟩

def Captures (w Λ U X : M.Domain) : Prop :=
  ∀ δ, M.mem δ Λ → M.mem δ X → SuccessorWoodin C δ →
    ∀ W, V_d I δ W → M.mem U W → ∀ D, M.mem D X → M.MemberSubset D W →
      Ct_predense_d I w W D → Ch_capture_d D X

variable {b S : M.Domain}
theorem capture_hull (hw : M.IsOmega w) (rank : V_d I Λ V)
    (cond : Ct_cond_d I w V b) (small : M.CardinalLessOrEqual I S w) :
    ∃ U χ H X, M.IsUnionOf U b ∧ Base C w χ H X ∧ M.MemberSubset S X ∧
      M.mem Λ X ∧ M.mem V X ∧ M.mem b X ∧ M.mem U X ∧
      (∃ t, M.mem t b ∧ Sp_inter_d U X t) ∧ Captures C w Λ U X := by
  obtain ⟨⟨_,U,B,union,stationary⟩,points⟩ := cond
  obtain ⟨A,a,read⟩ := heights C (v_ordinal_l I rank) w U
  obtain ⟨T,G,book⟩ := a.book hw
  let p : Fin 7 → M.Domain := fun i => [w,Λ,V,b,U,T,G].get i
  obtain ⟨P,fin,values⟩ := ZF.finite_params_l I Z hw p
  obtainₛ Q, join := ⟪S ∪ P⟫
  have count := ZF.countable_union_two_l I Z hw small (ZF.finite_countable_l I Z hw fin) join
  obtain ⟨χ,H,reg,high,her,qh⟩ := ZFC.h_cover_l I C hw Q
  have tr := ZF.h_transitive_l I Z her
  have seed := tr Q qh
  have par i : M.mem (p i) Q := (join _).mpr (.inr ((values _).mpr ⟨i,rfl⟩))
  obtain ⟨c,R,model,rel⟩ := smdl_membership_l I Z (X:=H) ⟨w,seed w (par 0)⟩
  obtain ⟨X,d,J,sub,el,qx,cx,t,ht,trace⟩ := ch_stationary_initial_l I C hw model seed count
    (tr U (seed U (par 4))) ⟨stationary,points⟩
  have base : Base C w χ H X :=
    ⟨reg,high,her,⟨c,R,d,J,⟨model,rel⟩,sub,el⟩,cx,qx w (par 0)⟩
  obtain ⟨Y,ey,cy,xy,preserve,ready⟩ := capture a hw base book (qx _ (par 5)) (qx _ (par 6))
  have param i := xy _ (qx _ (par i))
  refine ⟨U,χ,H,Y,union,⟨reg,high,her,ey,cy,param 0⟩,
    fun x xs => xy x (qx x ((join x).mpr (.inl xs))),param 1,param 2,param 3,param 4,
    ⟨t,ht,?_⟩,?_⟩
  · intro x
    exact (trace x).trans ⟨fun h => ⟨xy x h.1,h.2⟩,fun h => ⟨(preserve x h.2).mp h.1,h.2⟩⟩
  · intro δ dl dy succ W ew uw
    exact ready δ ((read δ).mpr ⟨dl,succ,W,ew,uw⟩) dy W ew

#print axioms capture_hull
end UltimateL.Intro.WeakCollapse.Steel67
