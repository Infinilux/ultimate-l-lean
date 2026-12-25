import UltimateL_WoodinIssue30RichInaccessible
/-!
# Sizes needed for the prefix quotient, at the actual tower height

No enumeration of the old model from outside is used. The carrier fits
the collapse alphabet, and any old prefix below the height is smaller.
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


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ)
  (t u : s.stages.Stage) (ut : D.left.mem u.height t.height)
local_alias "Lₜ" => s.localGround hw q t
local_alias "zₜ" => ZFC.models_zf_l (s.level_zfc hw q t)
local_alias "iₜ" => kp_pair_l (ZF.modelsKP zₜ)
local_alias "nₜ" => s.levelOmega hw q t
local_alias "Qᵤ" => s.localTower hw q t u ut
local_alias "Gᵤ" => s.localFilter hw q t u
local_alias "eₜ" => s.levelMap hw q t


theorem local_inaccessible :
    Lₜ.IsRegularCardinal iₜ (s.localHeight hw q t u ut) ∧
    Lₜ.IsStrongLimitCardinal iₜ (s.localHeight hw q t u ut) := by
  obtain ⟨_,_,_,_,reg,strong,_⟩ := u.woodin.1
  exact (s.level_rich hw q t).inaccessible (s.level_zfc hw q t) s.native reg strong

theorem tower_size :
    Lₜ.IsUncountableCardinal iₜ nₜ (s.localHeight hw q t u ut) ∧
      Lₜ.CardinalLessOrEqual iₜ Qᵤ (s.localHeight hw q t u ut) ∧
      ∀ A : Lₜ.Domain, M.mem A.val u.level.val →
        ∃ μ, Lₜ.mem μ (s.localHeight hw q t u ut) ∧ Lₜ.CardinalLessOrEqual iₜ A μ := by
  obtain ⟨reg,strong⟩ := s.local_inaccessible hw q t u ut
  have above := (s.local_limit hw q t u ut).2
  have rank := s.local_rank hw q t u ut
  have hw' := s.level_omega hw q t
  have z : Lₜ.Models ZF := zₜ
  let U := s.localLevel hw q t u ut
  obtain ⟨f,bf⟩ := ZFC.inaccessible_enumeration_l iₜ (s.level_zfc hw q t) hw' above reg strong rank
  obtainₛ g,hg := ⟪invₛ(f)⟫ via bf
  obtainₛ j,hj := ⟪Qᵤ ↪ U⟫ using iₜ via (fun p hp =>
    ((s.local_carrier hw q t u ut p).mp hp).1.1)
  exact ⟨⟨reg.1,above⟩,ZF.exists_compositionInjection zₜ iₜ hj hg.1,
    fun _ h => ZFC.inaccessible_member_small_l (s.level_zfc hw q t) hw' above reg strong rank h⟩

end SmallFactor
#print axioms SmallFactor.tower_size
end UltimateL.Intro.WeakCollapse.Steel66

namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
namespace TowerView
variable {Q : M.Domain} {g₀ g₁ : M.Domain → Prop}
    (u : TowerView C w δ V P g₀) (v : TowerView C w ε W Q g₁)
    (uv : M.mem δ ε) (cut : ∀ p, g₀ p ↔ g₁ p ∧ M.mem p P)


include uv cut in
theorem fresh_collapse :
    ∃ B T, Fseq_space_d I w δ B ∧ Cond_order_d M B T B ∧
      (∀ a b, Entry_d M a b T ↔ M.mem a B ∧ M.mem b B ∧ M.MemberSubset b a) ∧
      ∃ H K, (∀ y, v.ext.mem y H ↔ ∃ p, g₀ p ∧ v.j.map p = y) ∧
        v.ext.MemberSubset K (v.j.map B) ∧
        Generic_d u.ext (u.j.map B) (u.j.map T) (u.j.map B)
          (Em_generic_d u.j.map (fun p => v.ext.mem (v.j.map p) K)) := by
  obtain ⟨B,T,space,O,ord⟩ := fseq_collapse_order_l Z u.omega δ
  have bv := ZF.v_fseq_mem_l I Z v.rank v.limit u.omega (ZF.v_ordinal_mem_l I Z v.rank v.low)
    (ZF.v_ordinal_mem_l I Z v.rank uv) space
  obtain ⟨o,empty,ow⟩ := u.omega.1.1
  have ob := (space o).mpr ⟨o,ow,ds_empty_fun_l I empty⟩
  obtain ⟨H,K,read,sub,_,gen⟩ := u.generic_above v uv cut bv O ob
  exact ⟨B,T,space,O,ord,H,K,read,sub,gen⟩

end TowerView
#print axioms TowerView.fresh_collapse
end UltimateL.Intro.WeakCollapse.Steel66
