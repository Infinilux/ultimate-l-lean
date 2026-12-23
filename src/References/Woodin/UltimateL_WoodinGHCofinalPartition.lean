import UltimateL_WoodinGHRankPrefixes
import UltimateL_WoodinGHPositiveDescent

/-! Under AD the weak partition cardinals in the binary club
formulation are cofinal below Θ. Use only the bounds on the
prefixes actually tested by the response strategy. -/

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

include real tags resp ad ranks refl tests ot kt in
theorem gh_reflected_partition (lim : M.IsLimitOrdinal κ) (wk : M.mem ω κ) :
    GhWeakPartition Z ω κ := by
  have reg := gh_rank_regular Z real tags resp ad ranks refl tests ot kt lim
  intro A S X δ tk small order space E sub
  have ord := lim.1
  obtainₛ B,prod := ⟪A × ω⟫ using J
  obtain ⟨l,lk,h,inj⟩ := gh_blocks_small Z real.1 wk ord tk small (fun _ h => h) prod
  obtain ⟨G,g⟩ := gh_prior_exists Z R H l
  obtain ⟨U,v⟩ := gh_uniform_exists Z ω R l G P a b t u
  have choices := gh_coordinate_choices Z real tags resp ad ranks g v ord lk
  obtain ⟨D,dec⟩ := gh_rank_decoder_exists Z inj ω R H κ G U
  have decoder := gh_array_decoder Z tags ranks ord prod inj dec choices
  obtain ⟨f,map,p,law⟩ := gh_game_response Z real ad order κ D E
  have bound ξ (xk : M.mem ξ κ) i (ia : M.mem i A) n (nw : M.mem n ω) :
      ∃ η, M.mem η κ ∧ GhDigitBound (M := M) ω R A S D f i n ξ η :=
    gh_rank_digit_bound Z real tags resp ranks g v refl tests ot kt prod inj dec choices lim lk
      map (fun x xr y yr xy => (law x xr y yr xy).1) xk ia nw
  obtain ⟨C,hc,cl⟩ := gh_response_club Z real.1 wk reg tk small bound
  refine ⟨C,hc,p,?_⟩
  intro a ax ac
  have ca := (space a).mp ax
  obtain ⟨x,xr,y,yr,xy,leads,joint⟩ := gh_play_ladders Z real.1 ord decoder ca ac map.1 cl
  refine Iff.trans ?_ ((law x xr y yr xy).2 leads)
  constructor
  · exact fun ae => ⟨a,ae,joint⟩
  · rintro ⟨b,be,bj⟩
    obtain rfl := gh_joint_unique Z ord ca.1 ((space b).mp (sub b be)).1 joint bj
    exact be


include real ad in
theorem gh_cofinal_weak (th : Theta J R θ) : GhWeakBelow Z ω θ := by
  intro ν vt
  obtain ⟨P,resp⟩ := gh_responses Z real
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  obtain ⟨T,tests⟩ := gh_tests_exist Z ω R θ P a b t u
  obtain ⟨κ,H,vk,wk,kt,lim,ranks,refl⟩ := gh_reflecting_ranks Z real th vt T
  exact ⟨κ,vk,kt,gh_rank_regular Z real tags resp ad ranks refl tests th.1 kt lim,
    gh_reflected_partition Z real tags resp ad ranks refl tests th.1 kt lim wk⟩

#print axioms gh_reflected_partition
#print axioms gh_cofinal_weak
end UltimateL.Intro.RankMarker
