import UltimateL_WoodinKWPrefixFamily
import YesMetaZFC.Model.Forcing.Names.CheckPools

/-! Collect all bounded check-subset names in the actual full
extension. This construction needs neither a sequence of cardinals
cofinal in δ nor regularity. It works at an arbitrary ordinal height. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 870000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

include C
theorem gh_kw_bounded_names {v δ K₁ P S D : N.Domain} {G : N.Domain → Prop}
    (hw : N.IsOmega v) (od : N.IsOrdinal δ) (hi : Levy W v δ K₁ P S)
    (g : Generic_d N P S P G) :
    let E := extension_l N W P S P G
    ∃ Y,∀ y,E.mem y Y ↔ ∃ α K₀ Q T b τ,N.mem α δ ∧ Levy W v α K₀ Q T ∧
      N.mem b Q ∧ Ck_bound_d Q b D τ ∧ Qval_d N P S P G τ y := by
  intro E
  have zf := W
  obtain ⟨A,prefixes⟩ := gh_kw_prefix_family C hw od hi
  obtain ⟨U,pool⟩ := ck_pools_l W P D
  obtainₛ L,read := ⟪τ ∈ U | ∃ Q ∈ A, ∃ b ∈ Q, ck_bound_sat_l(Q,b,D,τ)⟫
  obtainₛ t,prod := ⟪L × P⟫ using I
  have name : Name_d N P t := by
    apply (name_unfold_l N (name_ops_l N W) P t).mpr
    intro a ha
    obtain ⟨τ,tl,p,pp,kp⟩ := (prod a).mp ha
    obtain ⟨b,bp,h⟩ := (pool τ).mp ((read τ).mp tl).1
    exact ⟨τ,p,kp,pp,h.name_l W bp⟩
  obtain ⟨Y,ty⟩ := name_value_l (R:=S) (z:=P) (U:=G) name
  refine ⟨Y,fun y => (qval_mem_l (Levy.poset W hi) W g ty).trans ⟨?_,?_⟩⟩
  · rintro ⟨τ,p,⟨a,kp,at'⟩,_,val⟩
    obtain ⟨s,sl,q,_,kq⟩ := (prod a).mp at'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N kq kp
    obtain ⟨_,Q,qa,b,bq,bd⟩ := (read _).mp sl
    obtain ⟨α,K₀,T,ad,low⟩ := (prefixes Q).mp qa
    exact ⟨α,K₀,Q,T,b,_,ad,low,bq,bd,val⟩
  · rintro ⟨α,K₀,Q,T,b,τ,ad,low,bq,bd,val⟩
    have inc := gh_kw_levy_inc C hw low hi (od.mem ad) (od.transitive α ad)
    have large : Ck_bound_d P b D τ := by
      intro a ha
      obtain ⟨s,p,d,kp,pq,dd,ck⟩ := bd a ha
      exact ⟨s,p,d,kp,inc p pq,dd,ck⟩
    have tl := (read τ).mpr ⟨(pool τ).mpr ⟨b,inc b bq,large⟩,Q,
      (prefixes Q).mpr ⟨α,K₀,T,ad,low⟩,b,bq,bd⟩
    obtain ⟨p,gp⟩ := g.inhabited
    obtain ⟨a,kp⟩ := I.total τ p
    exact ⟨τ,p,⟨a,kp,(prod a).mpr ⟨τ,tl,p,(g.proper p gp).1,kp⟩⟩,gp,val⟩

#print axioms gh_kw_bounded_names
end UltimateL.Intro.RankMarker
