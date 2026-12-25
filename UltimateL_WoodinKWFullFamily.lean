import UltimateL_WoodinKWDenseRun
import UltimateL_WoodinKWSmallPowers

/-! Lifting smallness to *arbitrary* full ZFC submodels of this exterior:
not only HOD but also, for example, its actual point extensions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 520000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)
include small C

theorem gh_kw_full_family {A B : N.Domain}
    (sub : ∀ z, N.mem z B → N.MemberSubset z A) (count : M.CardinalLessOrEqual J (e.map A) w) :
    M.CardinalLessOrEqual J (e.map B) w ∧ ∀ κ, N.IsCardinalOf I κ B → M.mem (e.map κ) Ω := by
  have bound κ (card : N.IsCardinalOf I κ B) : M.mem (e.map κ) Ω := by
    obtain ⟨h,hi⟩ := card.2
    have ord := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp card.1.1
    refine small.bound ord (image_injection_l e.map e.inj e.full hi.1) ?_ count
    intro z hb a ha
    obtain ⟨x,xb,rfl⟩ := (e.full B z).mp hb
    obtain ⟨y,yx,rfl⟩ := (e.full x a).mp ha
    exact e.mem.mpr (sub x xb y yx)
  refine ⟨?_,bound⟩
  obtain ⟨κ,card⟩ := ZFC.cardinal_rep_l I C B
  obtain ⟨f,hf⟩ := card.2.symm W I
  obtain ⟨g,hg⟩ := (small.one.2 (e.map κ) (small.one.1.mem (bound κ card))).mp (bound κ card)
  exact ZF.exists_compositionInjection Z J (image_injection_l e.map e.inj e.full hf.1) hg

theorem gh_kw_full_generic {Q T p : N.Domain}
    (O : Cond_order_d N Q T Q) (count : M.CardinalLessOrEqual J (e.map Q) w)
    (hp : N.mem p Q) :
    ∃ H, M.mem (e.map p) H ∧ M.MemberSubset H (e.map Q) ∧
      Generic_d N Q T Q (fun q => M.mem (e.map q) H) := by
  obtain ⟨D,read⟩ := dense_family_l W Q T Q
  have full : N.mem Q D := (read Q).mpr
    ⟨fun a ha => ⟨ha,fun eq => KP.mem_irrefl_d (ZF.modelsKP W) Q (eq ▸ ha)⟩,
     fun a ha ne => ⟨a,below_refl_l O ha ne,ha⟩⟩
  obtain ⟨i,hi⟩ := (gh_kw_full_family Z C e small (B:=D)
    (fun a ha q hq => (((read a).mp ha).1 q hq).1) count).1
  obtain ⟨d,hd,rt⟩ := ZF.injection_retract_l J Z hi (fun _ h => h) (e.mem.mpr full)
  have onto : M.IsSetSurjectiveOnto J d w (e.map D) := by
    intro A hA
    obtain ⟨n,hn,An⟩ := hi.1.2.2 A hA
    exact ⟨n,hn,rt A n An⟩
  have L := image_cond_order_l (ZF.modelsKP W) Z.1 e.map e.inj e.full O
  obtain ⟨H,pH,g⟩ := gh_kw_dense_run Z L small.nat count (by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := (e.full D A).mp ha
    exact image_global_dense_kp_l Z.1 e.map e.inj e.full (ZF.modelsKP W) ((read B).mp hb))
    hd onto (e.mem.mpr hp)
  exact ⟨H,pH,fun q hq => (g.proper q hq).1,
    g.ground_global_kp_l Z.1 e.map e.inj e.full (ZF.modelsKP W) O
      (fun A hA => e.mem.mpr ((read A).mpr hA))⟩

#print axioms gh_kw_full_family
#print axioms gh_kw_full_generic
end UltimateL.Intro.RankMarker
