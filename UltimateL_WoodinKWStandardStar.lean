import UltimateL_WoodinKWBoundedNames
import UltimateL_WoodinRStarHartogs

/-! The literal standard union of bounded reals is an actual set of
the full Lévy extension at any ordinal height. In particular the proof
does not put an ω-cofinal ladder into either the AD model or its HOD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1090000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows
open UltimateL.Intro.WeakCollapse.ProductLevy

include C
theorem gh_kw_standard_star {v δ K₁ P S : N.Domain} {G : N.Domain → Prop}
    (hw : N.IsOmega v) (od : N.IsOrdinal δ) (hi : Levy W v δ K₁ P S)
    (g : Generic_d N P S P G) :
    let E := extension_l N W P S P G
    ∃ R,∀ y,E.mem y R ↔ StandardRStar W v δ P S G y := by
  intro E
  have L := Levy.poset W hi
  have ze := preserves_zf_l L W g
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct W I v v
  obtain ⟨Y,yr⟩ := gh_kw_bounded_names (D:=D) C hw od hi g
  obtain ⟨ω,ho⟩ := ZF.exists_omega ze
  obtainₛ R,read := ⟪x ∈ Y | fn0_sat_l(ω,ω,x)⟫
  refine ⟨R,fun x => (read x).trans ⟨?_,?_⟩⟩
  · rintro ⟨xy,fn⟩
    obtain ⟨α,K₀,Q,T,b,τ,ad,lo,bq,bd,val⟩ := (yr x).mp xy
    obtain ⟨gu,j,keep⟩ := levy_step C lo hi (od.mem ad) (od.transitive α ad) hw g
    let H := fun p => N.mem p Q ∧ G p
    let A := extension_l N W Q T Q H
    have o := Levy.poset W lo
    have za := preserves_zf_l o W gu
    obtain ⟨c,cg⟩ := gu.inhabited
    obtain ⟨i,ic,fi,ii⟩ := check_map_l o W gu cg
    have own := (gval_check_map_l o W gu cg i ic v (i v)).mpr rfl
    have ni := image_omega_kp_l i ii fi W (ZF.modelsKP za) hw
    have eq := (image_omega_kp_l j keep.inj keep.full za (ZF.modelsKP ze) ni).eq_l ze.1 ho
    obtain ⟨a,ta⟩ := name_value_l (R:=T) (z:=Q) (U:=H) (bd.name_l W bq)
    have ax := qval_unique_l (keep.values a τ ta) val
    refine ⟨α,K₀,Q,T,ad,lo,gu,τ,a,i v,ta,val,own,?_⟩
    apply (image_fn0_weak_iff_l (ZF.modelsKP za) ze.1 j keep.inj keep.full).mpr
    rw [eq,ax]
    exact fn
  · rintro ⟨α,K₀,Q,T,ad,lo,gu,hit⟩
    let H := fun p => N.mem p Q ∧ G p
    let A := extension_l N W Q T Q H
    have o := Levy.poset W lo
    have za := preserves_zf_l o W gu
    obtain ⟨_,j,keep⟩ := levy_step C lo hi (od.mem ad) (od.transitive α ad) hw g
    obtain ⟨a,ν,own,fn,ax⟩ := (born_iff W keep x).mp hit
    obtain ⟨c,cg⟩ := gu.inhabited
    obtain ⟨i,ic,fi,ii⟩ := check_map_l o W gu cg
    have eqν := (gval_check_map_l o W gu cg i ic v ν).mp own
    subst ν
    have ni := image_omega_kp_l i ii fi W (ZF.modelsKP za) hw
    have eq := (image_omega_kp_l j keep.inj keep.full za (ZF.modelsKP ze) ni).eq_l ze.1 ho
    have sub : A.MemberSubset a (i D) := by
      have pr := image_product_l (hEN:=za.1) (hPN:=KP.exists_pair (ZF.modelsKP za)) i ii fi prod
      intro r ra
      obtain ⟨m,hm,n,hn,code⟩ := fn.1 r ra
      exact (pr r).mpr ⟨m,hm,n,hn,code⟩
    obtain ⟨U,pool⟩ := ck_pool_exists_l W (gu.proper c cg).1 D
    obtain ⟨t,ct,_,_⟩ := zf_check_l N W (gu.proper c cg).1 D
    obtain ⟨τ,tu,ta⟩ := pool.represent_l W o (gu.proper c cg).1 ct gu (ic D t ct) sub
    refine ⟨(yr x).mpr ⟨α,K₀,Q,T,c,τ,ad,lo,(gu.proper c cg).1,(pool τ).mp tu,
      ax ▸ keep.values a τ ta⟩,?_⟩
    have hy := image_fn0_weak_l (ZF.modelsKP za) ze.1 j keep.inj keep.full fn
    rw [eq,ax] at hy
    exact hy

#print axioms gh_kw_standard_star
end UltimateL.Intro.RankMarker
