import UltimateL_WoodinGHPrefixReflection

/-! Read the least offered rank. The finite coordinate is indexed
by a fixed injection of A × ω into the chart ordinal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F a b t u T H κ : M.Domain} (real : Baire_d J ω R)
    (tags : GhTags (M := M) R a b t u)

variable {G P U γ : M.Domain} (resp : GhResponses (M := M) ω R P)
    (ad : AD_d J) (ranks : GhRanks (M := M) R κ H)
    (prior : GhPrior (M := M) R H γ G)
    (chart : GhUniform Z ω R γ G P a b t u U)

variable (ok : M.IsOrdinal κ) (refl : GhReflect (M := M) R H κ T)
    (tests : GhTests Z ω R θ P a b t u T) (ot : M.IsOrdinal θ) (kt : M.mem κ θ)

variable {A X h D S : M.Domain} (prod : M.IsCartesianProduct J X A ω)
    (inj : M.IsSetInjectionFromTo J h X γ)

set_predicate GhMinOffer / ghMinOffer_m (ω R H κ G U x i v) in M using Z :=
  ⟪v ∈ κ ∧ (∃ y ∈ R, GhOffers(ω,R,G,U,x,i,y) ∧ GhAtStage(H,y,v)) ∧
    ¬ GhOfferedBelow(ω,R,H,G,U,x,i,v)⟫

def GhReadRanks (ω R H κ G U X h D : M.Domain) : Prop :=
  ∀ x p i n l, M.mem x R → M.mem p X → J.Codes p i n → Rd_entry_d p l h →
    ∀ v, GhDecode (M := M) D x i n v ↔ GhMinOffer Z ω R H κ G U x l v

include inj in
theorem gh_rank_decoder_exists (ω R H κ G U : M.Domain) :
    ∃ D, GhReadRanks Z ω R H κ G U X h D := by
  obtainₛ Q,pair := ⟪R × X⟫ using J
  obtainₛ W,w := ⟪Q ∪ κ⟫
  obtainₛ D,_dr,read := ⟪d,v ∈ W | ∃ x ∈ R, ∃ p ∈ X, ∃ l,
    kpair0_sat_l(d,x,p) ∧ rd_entry0_sat_l(p,l,h) ∧ GhMinOffer(ω,R,H,κ,G,U,x,l,v)⟫ using J
  refine ⟨D,fun x p i n l xr px pin pl v => ⟨?_,?_⟩⟩
  · rintro ⟨b,d,bin,dxb,dv⟩
    obtain ⟨_,_,_,_,_,_,_,e,m,k⟩ := (read d v).mp dv
    have pb := (kp_pair_l K).unique pin bin
    subst b
    obtain ⟨rfl,rfl⟩ := J.injective dxb e
    obtain rfl := inj.1.1.2 _ _ _ pl m
    exact k
  · intro k
    obtain ⟨d,dxp⟩ := J.total x p
    exact ⟨p,d,pin,dxp,(read d v).mpr ⟨(w d).mpr (.inl ((pair d).mpr ⟨x,xr,p,px,dxp⟩)),
      (w v).mpr (.inr k.1),x,xr,p,px,l,dxp,pl,k⟩⟩

variable (dec : GhReadRanks Z ω R H κ G U X h D)

include ok dec in
theorem gh_decode_below {x p i n l ξ} (xr : M.mem x R) (px : M.mem p X)
    (pin : J.Codes p i n) (pl : Rd_entry_d p l h) (ox : M.IsOrdinal ξ) (sub : M.MemberSubset ξ κ) :
    (∃ v, M.mem v ξ ∧ GhDecode (M := M) D x i n v) ↔ GhOfferedBelow Z ω R H G U x l ξ := by
  constructor
  · rintro ⟨v,vx,k⟩
    obtain ⟨_,⟨y,yr,m,g⟩,_⟩ := (dec x p i n l xr px pin pl v).mp k
    exact ⟨y,yr,m,v,vx,g⟩
  · rintro ⟨y,yr,m,v,vx,g⟩
    obtainₛ B,bx := ⟪s ∈ κ | ∃ z ∈ R, GhOffers(ω,R,G,U,x,l,z) ∧ GhAtStage(H,z,s)⟫
    obtainₛ C,c := ⟪s ∈ B | s ∈ ξ⟫
    obtain ⟨s,sc,min⟩ := KP.mem_minimal_exists_d K
      ⟨v,(c v).mpr ⟨(bx v).mpr ⟨sub v vx,y,yr,m,g⟩,vx⟩⟩
    obtain ⟨sb,sx⟩ := (c s).mp sc
    refine ⟨s,sx,(dec x p i n l xr px pin pl s).mpr
      ⟨sub s sx,((bx s).mp sb).2,?_⟩⟩
    rintro ⟨z,zr,k,j,js,r⟩
    exact min j ((c j).mpr ⟨(bx j).mpr ⟨ok.transitive s (sub s sx) j js,z,zr,k,r⟩,
      ox.transitive s sx j js⟩) js

#print axioms gh_rank_decoder_exists
#print axioms gh_decode_below
end UltimateL.Intro.RankMarker
