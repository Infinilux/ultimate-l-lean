import UltimateL_WoodinKWJoinHit
import UltimateL_WoodinKWSupport
import UltimateL_WoodinKWStretch

/-! An actual bounded filter can be extended to meet any prescribed
ground dense set for the entire Lévy collapse. Every step still has a
realization in the original exterior, even at a singular height. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 680000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows
include small

theorem gh_kw_dense_step {v α K₀ Q T δ K₁ P S D : N.Domain} {U : N.Domain → Prop}
    (hw : N.IsOmega v) (stage : GhKWStage C e (Ω:=Ω) v α K₀ Q T U)
    (high : Levy W v δ K₁ P S) (height : e.map δ=Ω) (dense : Dense_set_d N P S P D) :
    ∃ β K₂ B O G,N.mem α β ∧ GhKWStage C e (Ω:=Ω) v β K₂ B O G ∧
       (∀ p, U p ↔ N.mem p Q ∧ G p) ∧ ∃ r, G r ∧ N.mem r D := by
  have od := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr
    (show M.IsOrdinal (e.map δ) from height.symm ▸ small.one.1)
  have ad : N.mem α δ := e.mem.mp (height.symm ▸ stage.cut)
  have wd : N.mem v δ := by
    apply e.mem.mp
    rw [height,(image_omega_kp_l e.map e.inj e.full W K hw).eq_l Z.1 small.nat]
    exact (small.one.2 w (small.nat.isOrdinal K)).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))
  obtain ⟨A,L,tail⟩ := ordinary_tail_exists C K₀ P
  obtain ⟨q,t,r,uq,ta,rd,join⟩ := gh_kw_project_dense C hw stage.levy high
    (od.mem ad) (od.transitive α ad) tail stage.generic dense
  obtain ⟨tp,off⟩ := (tail.conditions t).mp ta
  obtain ⟨a,lt,supp⟩ := gh_kw_support C hw od wd high tp
  obtain ⟨β,cb,ab,smallβ,cut⟩ := gh_kw_power_step Z C e small hw stage.cut
    (show M.mem (e.map a) Ω from height ▸ e.mem.mpr lt)
  obtain ⟨K₂,B,O,next⟩ := levy_exists W v β
  obtain ⟨A',L',tail'⟩ := ordinary_tail_exists C K₀ B
  have ta' := (tail'.conditions t).mpr ⟨supp cb.1.1 smallβ next,off⟩
  obtain ⟨G,st,keep,gr⟩ := gh_kw_join_hit Z C e small hw stage next cut ab tail' uq ta' join
  exact ⟨β,K₂,B,O,G,ab,st,keep,r,gr,rd⟩

#print axioms gh_kw_dense_step
end UltimateL.Intro.RankMarker
