import UltimateL_WoodinGHPrefixInputs

/-! Local boundedness of a continuous response on the exact set of
codes whose specified earlier coordinates have small witnesses. -/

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

variable {ξ i q f : M.Domain}

set_predicate GhOfferedBelow / ghOfferedBelow_m (ω R H G U x i ξ) in M using Z :=
  ⟪∃ y ∈ R, GhOffers(ω,R,G,U,x,i,y) ∧ GhUnder(H,ξ,y)⟫

set_predicate GhPrefixReady / ghPrefixReady_m (ω R H G U a γ ξ q x) in M using Z :=
  ⟪∀ l ∈ γ, GhOffers(ω,R,G,U,q,l,a) → GhOfferedBelow(ω,R,H,G,U,x,l,ξ)⟫

include prior in
theorem gh_before_read {j L x} (seg : GhPrior (M := M) R H j L)
    (sub : M.MemberSubset γ j) (low : M.MemberSubset ξ j) :
    GhPrefixReady Z ω R H G U a γ ξ q x ↔ GhReadyDigits Z ω R L U a γ ξ q x := by
  constructor
  · intro h l lg m
    obtain ⟨y,yr,n,v,vx,r⟩ := h l lg ((gh_segment_offer Z prior seg sub lg).mpr m)
    exact ⟨y,yr,(gh_segment_offer Z prior seg sub lg).mp n,v,vx,
      (gh_prior_read Z seg).mpr ⟨yr,low v vx,r⟩⟩
  · intro h l lg m
    obtain ⟨y,yr,n,v,vx,r⟩ := h l lg ((gh_segment_offer Z prior seg sub lg).mp m)
    exact ⟨y,yr,(gh_segment_offer Z prior seg sub lg).mpr n,v,vx,((gh_prior_read Z seg).mp r).2.2⟩

set_option maxHeartbeats 1200000 in
include real tags resp ranks prior chart refl tests ot kt in
theorem gh_prefix_reflection (lim : M.IsLimitOrdinal κ) (gk : M.mem γ κ)
    (xk : M.mem ξ κ) (ig : M.mem i γ) (qr : M.mem q R) (map : Map (M := M) ω R f)
    (total : ∀ x, M.mem x R → ∀ z, M.mem z R → Rd_entry_d x z f →
      GhPrefixReady Z ω R H G U a γ ξ q x → GhOfferedBelow Z ω R H G U z i κ) :
    ∃ l, M.mem l κ ∧ ∀ x, M.mem x R → ∀ z, M.mem z R → Rd_entry_d x z f →
      GhPrefixReady Z ω R H G U a γ ξ q x → GhOfferedBelow Z ω R H G U z i l := by
  have both : ∃ j, M.mem j κ ∧ M.mem γ j ∧ M.mem ξ j := by
    rcases lim.1.compare_eq_l Z.1 gk xk with rfl|gx|xg
    · obtain ⟨j,jk,h⟩ := lim.2.2 _ gk
      exact ⟨j,jk,h,h⟩
    · obtain ⟨j,jk,h⟩ := lim.2.2 _ xk
      exact ⟨j,jk,(lim.1.mem jk).transitive ξ h γ gx,h⟩
    · obtain ⟨j,jk,h⟩ := lim.2.2 _ gk
      exact ⟨j,jk,h,(lim.1.mem jk).transitive γ h ξ xg⟩
  obtain ⟨j,jk,gj,xj⟩ := both
  have sub := (lim.1.mem jk).transitive γ gj
  have low := (lim.1.mem jk).transitive ξ xj
  obtain ⟨L,seg⟩ := gh_prior_exists Z R H j
  have chart' := gh_segment_chart Z prior chart seg sub
  obtain ⟨c,cr,run⟩ := resp f map
  obtain ⟨p,pr,ip⟩ := gh_inputs_exist Z real tags ranks lim.1 seg jk gj xj (sub i ig) qr cr
  have ask x (xr : M.mem x R) : ∃ y, M.mem y R ∧ GhUnder (M := M) H κ y ∧
      GhRequests Z ω R P a b t u L j p x y := by
    obtain ⟨z,zr,xz⟩ := map.1.2.1 x xr
    have avail : ∃ y, M.mem y R ∧ GhUnder (M := M) H κ y ∧
        (GhPrefixReady Z ω R H G U a γ ξ q x → GhOffers Z ω R G U z i y) := by
      by_cases h : GhPrefixReady Z ω R H G U a γ ξ q x
      · obtain ⟨y,yr,m,yk⟩ := total x xr z zr xz h
        exact ⟨y,yr,yk,fun _ => m⟩
      · obtain ⟨y,yr,g⟩ := ranks.onto γ gk
        exact ⟨y,yr,⟨γ,gk,g⟩,fun k => (h k).elim⟩
    obtain ⟨y,yr,yk,v⟩ := avail
    refine ⟨y,yr,yk,?_,?_⟩
    · intro _ _ h
      obtain ⟨_,_,_,_,_,_,m,_⟩ := ip
      exact (gh_tag_ne Z real.1 (Ne.symm tags.ab) m h).elim
    · intro δ η d q' c' V z' ip' ch ready zr' h
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_input_unique Z real ranks seg ip' ip
      obtain rfl := gh_uniform_unique Z ch chart'
      obtain rfl := (fn0_function_l K map.1).1.2 _ _ _ ((run x z' xr zr').mp h) xz
      exact (gh_segment_offer Z prior seg sub ig).mp
        (v ((gh_before_read Z prior seg sub low).mpr ready))
  obtain ⟨l,lk,bound⟩ := gh_request_bound Z seg refl tests ot kt jk pr ask
  refine ⟨l,lk,fun x xr z zr xz h => ?_⟩
  obtain ⟨y,yr,yl,k⟩ := bound x xr
  exact ⟨y,yr,(gh_segment_offer Z prior seg sub ig).mpr
    (k.2 γ ξ i q c U z ip chart' ((gh_before_read Z prior seg sub low).mp h) zr
      ((run x z xr zr).mpr xz)),yl⟩

#print axioms gh_before_read
#print axioms gh_prefix_reflection
end UltimateL.Intro.RankMarker
