import UltimateL_WoodinGHCoordinateChoices

/-! Two tests on rank initial segments. The first bounds short
sequences. The second bounds the response to a specified set of
previous coordinates, without a pointclass closure assumption. -/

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

set_predicate GhInputs / ghInputs_m (ω R G b p γ ξ i q c) in M using Z :=
  ⟪∃ d e g h l m, GhTagPair(ω,R,b,p,d,e) ∧ GhSplit(ω,d,g,h) ∧ GhSplit(ω,e,l,m) ∧
    GhSplit(ω,m,q,c) ∧ rd_entry0_sat_l(g,γ,G) ∧ rd_entry0_sat_l(h,ξ,G) ∧ rd_entry0_sat_l(l,i,G)⟫

set_predicate GhReadyDigits / ghReadyDigits_m (ω R G U a γ ξ q x) in M using Z :=
  ⟪∀ l ∈ γ, GhOffers(ω,R,G,U,q,l,a) →
    ∃ y ∈ R, GhOffers(ω,R,G,U,x,l,y) ∧ ∃ v ∈ ξ, rd_entry0_sat_l(y,v,G)⟫

set_predicate GhRequests / ghRequests_m (ω R P a b t u G j p x y) in M using Z :=
  ⟪(∀ r U, GhSplit(ω,p,a,r) → GhUniform(ω,R,j,G,P,a,b,t,u,U) →
      ∀ i ∈ j, rd_entry0_sat_l(x,i,G) → GhOffers(ω,R,G,U,r,i,y)) ∧
    (∀ γ ξ i q c U z, GhInputs(ω,R,G,b,p,γ,ξ,i,q,c) → GhUniform(ω,R,γ,G,P,a,b,t,u,U) →
      GhReadyDigits(ω,R,G,U,a,γ,ξ,q,x) → z ∈ R → GhRun(P,c,x,z) → GhOffers(ω,R,G,U,z,i,y))⟫

def GhTests (ω R θ P a b t u T : M.Domain) : Prop :=
  ∀ G j p x y, (∀ z, M.mem z G → ∃ r, M.mem r R ∧ ∃ i, M.mem i θ ∧ KPair_d M z r i) →
    M.mem j θ → M.mem p R → M.mem x R → M.mem y R →
    (GhAsk (M := M) T G j p x y ↔ GhRequests Z ω R P a b t u G j p x y)

theorem gh_tests_exist (ω R θ P a b t u : M.Domain) :
    ∃ T, GhTests Z ω R θ P a b t u T := by
  obtainₛ X,hx := ⟪R × θ⟫ using J
  obtainₛ Y,hy := ⟪𝒫(X)⟫
  obtainₛ D,hd := ⟪Y × θ⟫ using J
  obtainₛ E,he := ⟪R × R⟫ using J
  obtainₛ B,hb := ⟪R × E⟫ using J
  obtainₛ W,hw := ⟪D ∪ B⟫
  obtainₛ T,_tr,read := ⟪m,n ∈ W | ∃ G j p x y r, kpair0_sat_l(m,G,j) ∧ kpair0_sat_l(r,x,y) ∧
    kpair0_sat_l(n,p,r) ∧ GhRequests(ω,R,P,a,b,t,u,G,j,p,x,y)⟫ using J
  refine ⟨T,fun G j p x y small jt pr xr yr => ⟨?_,?_⟩⟩
  · rintro ⟨m,r,n,mj,rxy,npr,mn⟩
    obtain ⟨_,_,_,_,_,_,_,_,mi,rx,ns,h⟩ := (read m n).mp mn
    obtain ⟨rfl,rfl⟩ := J.injective mj mi
    obtain ⟨rfl,rfl⟩ := J.injective npr ns
    obtain ⟨rfl,rfl⟩ := J.injective rxy rx
    exact h
  · intro h
    obtain ⟨m,mj⟩ := J.total G j
    obtain ⟨r,rxy⟩ := J.total x y
    obtain ⟨n,npr⟩ := J.total p r
    have gy := (hy G).mpr (fun z zg => (hx z).mpr (small z zg))
    have md := (hd m).mpr ⟨G,gy,j,jt,mj⟩
    have re := (he r).mpr ⟨x,xr,y,yr,rxy⟩
    have nb := (hb n).mpr ⟨p,pr,r,re,npr⟩
    exact ⟨m,r,n,mj,rxy,npr,(read m n).mpr
      ⟨(hw m).mpr (.inl md),(hw n).mpr (.inr nb),G,j,p,x,y,r,mj,rxy,npr,h⟩⟩

#print axioms gh_tests_exist
end UltimateL.Intro.RankMarker
