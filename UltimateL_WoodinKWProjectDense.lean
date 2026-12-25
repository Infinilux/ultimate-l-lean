import UltimateL_WoodinKWStage

/-! Meet the projection of a specified full dense family at a given
bounded stage. Keep the exact joined condition for the later lift. -/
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
include C

theorem gh_kw_levy_inc {v α β K₀ Q T K₁ P S : N.Domain} (hw : N.IsOmega v)
    (base : Levy W v α K₀ Q T) (high : Levy W v β K₁ P S)
    (oa : N.IsOrdinal α) (ad : N.MemberSubset α β) : N.MemberSubset Q P := by
  obtain ⟨_,reg,edge⟩ := initial_embedding C base high oa ad hw
  exact fun q hq => (reg.domain q q ((edge q q).mpr ⟨hq,rfl⟩)).2.2.1

theorem gh_kw_project_dense {v α δ K₀ Q T K₁ P S B O D : N.Domain} {U : N.Domain → Prop}
    (hw : N.IsOmega v) (base : Levy W v α K₀ Q T) (high : Levy W v δ K₁ P S)
    (oa : N.IsOrdinal α) (ad : N.MemberSubset α δ) (tail : OrdinaryTail K₀ P B O)
    (gu : Generic_d N Q T Q U) (dense : Dense_set_d N P S P D) :
    ∃ q t r, U q ∧ N.mem t B ∧ N.mem r D ∧ JoinGraphs q t r := by
  have zf := W
  obtainₛ X,read := ⟪q ∈ Q | ∃ t ∈ B, ∃ r ∈ D, JoinGraphs(q,t,r)⟫
  obtain ⟨b,bg⟩ := gu.inhabited
  obtain ⟨q,uq,qx⟩ := gu.meets b bg X (by
    intro p pb
    have pp := gh_kw_levy_inc C hw base high oa ad p pb.1
    obtain ⟨r,rp,rd⟩ := dense.2 p pp (fun eq => KP.mem_irrefl_d (ZF.modelsKP W) P (eq ▸ pp))
    obtain ⟨q,t,qq,tb,join⟩ := ordinary_split C base high tail oa rp.1
    refine ⟨q,⟨qq,fun eq => KP.mem_irrefl_d (ZF.modelsKP W) Q (eq ▸ qq),
      (base.order q p).mpr ⟨qq,pb.1,?_⟩⟩,(read q).mpr ⟨qq,t,tb,r,rd,join⟩⟩
    intro z zp
    exact (join_front tail tb join (old_front C base pb.1 zp)).mp
      (((high.order r p).mp rp.2.2).2.2 z zp))
  obtain ⟨_,t,tb,r,rd,join⟩ := (read q).mp qx
  exact ⟨q,t,r,uq,tb,rd,join⟩

#print axioms gh_kw_project_dense
end UltimateL.Intro.RankMarker
