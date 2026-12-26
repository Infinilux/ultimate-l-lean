import UltimateL_WoodinGHRealHitHeight

/-! Bound the certificates for a real one graph entry at a time.
The relation may have many witnesses. Only stage numbers are
selected, and the model need not have a choice of certificates. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable {b p : M.Domain} (φ : BinarySchema 1)

def GhEntryCover (q x U : M.Domain) : Prop :=
  ∀ p, M.mem p x → ∃ t, M.mem t U ∧ φ.denote (ja_env_l q) p t

set_predicate GhEntryAt / ghEntryAt_m (w x q S i j) in M using Z.1, φ :=
  ⟪∃ v ∈ w, ∃ p ∈ x, kpair0_sat_l(p,i,v) ∧
    ∃ C, Relative.ja_value_sat_l(S,j,C) ∧ ∃ t ∈ C,
      binary_pred_anchor_l(constₛ(1,q),p,t,q)⟫

include wk reg ju in
set_option maxHeartbeats 1800000 in
theorem gh_entry_cover_bound (fn : Fn0_d w w x) (top : GhEntryCover (M:=M) φ q x U) :
    ∃ z, M.mem z κ ∧ ∀ b T, M.mem b κ → M.MemberSubset z b → Ja_d (M:=M) S b T →
      GhEntryCover (M:=M) φ q x T := by
  obtainₛ G,_rel,graph := ⟪i,j ∈ κ | GhEntryAt[φ] (w,x,q,S,i,j)⟫ using J
  have total i (iw : M.mem i w) : ∃ j, M.mem j κ ∧ Rd_entry_d i j G := by
    obtain ⟨v,vw,p,pair,px⟩ := fn.2.1 i iw
    obtain ⟨t,tu,sat⟩ := top p px
    obtain ⟨j,jk,C,jc,tc⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 t).mp tu
    exact ⟨j,jk,(graph i j).mpr
      ⟨reg.isCardinal.1.transitive _ wk _ iw,jk,v,vw,p,px,pair,C,jc,t,tc,sat⟩⟩
  obtain ⟨z,zk,bound⟩ := gh_club_short_choice Z reg wk total
  refine ⟨z,zk,fun b T _ zb jt p px => ?_⟩
  obtain ⟨i,iw,v,vw,pair⟩ := fn.1 p px
  obtain ⟨j,jz,ij⟩ := bound i iw
  obtain ⟨_,_,u,uw,h,hx,hit,C,jc,t,tc,sat⟩ := (graph i j).mp ij
  obtain rfl := fn.2.2 i iw v vw u uw ⟨p,pair,px⟩ ⟨h,hit,hx⟩
  obtain rfl := kpair_unique_l M Z.1 pair hit
  exact ⟨t,ja_mono_l S P₀ (jt.1.transitive.memberSubset (zb j jz)) jc jt.2 t tc,sat⟩

include real wk reg ju in
theorem gh_entry_cover_iff (xr : M.mem x R) :
    GhEntryCover (M:=M) φ q x U ↔
      ∃ b T, M.mem b κ ∧ Ja_d (M:=M) S b T ∧ GhEntryCover (M:=M) φ q x T := by
  constructor
  · intro top
    obtain ⟨b,bk,read⟩ := gh_entry_cover_bound Z wk reg ju φ
      (fn0_of_function_l K ((real.2 x).mp xr)) top
    obtain ⟨T,jt⟩ := ja_value_exists_l S P₀ b
    have lev : Ja_d (M:=M) S b T := ⟨ju.1.mem bk,jt⟩
    exact ⟨b,T,bk,lev,read b T bk (fun _ => id) lev⟩
  rintro ⟨b,T,bk,jt,cover⟩ p px
  obtain ⟨t,tt,sat⟩ := cover p px
  exact ⟨t,ja_mono_l S P₀ (ju.1.transitive.memberSubset bk) jt.2 ju.2 t tt,sat⟩

#print axioms gh_entry_cover_bound
#print axioms gh_entry_cover_iff
end UltimateL.Intro.RankMarker
