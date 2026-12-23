import UltimateL_WoodinGHCodingClass

/-! Martin's implication from good coding to the weak partition
property. Both the index set and the order are internal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω R κ θ A S D Δ : M.Domain} (real : Baire_d J ω R) (ad : AD_d J)
    (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
    (tk : M.mem θ κ) (small : M.CardinalLessOrEqual J A θ)
    (order : M.IsSetCodedWellOrder J S A)
    (closed : GhShortClosed Z R κ Δ) (good : GhGoodCode (M := M) ω R κ A D Δ)

include real ad wk reg tk small order closed good in
theorem gh_martin_club {X E : M.Domain} (space : GhCorrectSpace (M := M) ω κ A S X)
    (sub : M.MemberSubset E X) :
    ∃ C, Oc_club_d κ C ∧ ∃ p : Prop, ∀ a, M.mem a X → GhInside a C → (M.mem a E ↔ p) := by
  obtain ⟨f,map,p,law⟩ := gh_game_response Z real ad order κ D E
  have ord := reg.isCardinal.1
  have bound ξ (xk : M.mem ξ κ) i (ia : M.mem i A) n (nw : M.mem n ω) :
      ∃ η, M.mem η κ ∧ GhDigitBound (M := M) ω R A S D f i n ξ η := by
    obtain ⟨U,ud,u⟩ := gh_prefix_class Z real.1 wk ord tk small closed good S i n xk
    have total x (xu : M.mem x U) y (yr : M.mem y R) (xy : Rd_entry_d x y f) :
        ∃ v, M.mem v κ ∧ GhDecode (M := M) D y i n v := by
      obtain ⟨xr,th⟩ := (u x).mp xu
      apply (law x xr y yr xy).1 i ia n nw
      intro j ja m mw prior
      obtain ⟨v,vx,d⟩ := th j ja m mw prior
      exact ⟨v,ord.transitive ξ xk v vx,d⟩
    obtain ⟨η,ek,h⟩ := good.bounded i ia n nw U ud f map total
    exact ⟨η,ek,fun x xr y yr xy th => h x ((u x).mpr ⟨xr,th⟩) y yr xy⟩
  obtain ⟨C,hc,cl⟩ := gh_response_club Z real.1 wk reg tk small bound
  refine ⟨C,hc,p,?_⟩
  intro a ax ac
  have ca := (space a).mp ax
  obtain ⟨x,xr,y,yr,xy,leads,joint⟩ := gh_play_ladders Z real.1 ord good.toGhDecoder ca ac map.1 cl
  refine Iff.trans ?_ ((law x xr y yr xy).2 leads)
  constructor
  · exact fun ae => ⟨a,ae,joint⟩
  · rintro ⟨b,be,bj⟩
    obtain rfl := gh_joint_unique Z ord ca.1 ((space b).mp (sub b be)).1 joint bj
    exact be

def GhReasonable (ω R κ : M.Domain) : Prop :=
  ∀ A θ, M.mem θ κ → M.CardinalLessOrEqual J A θ →
    ∃ D Δ, GhShortClosed Z R κ Δ ∧ GhGoodCode (M := M) ω R κ A D Δ

include real ad wk reg in
theorem gh_martin_weak (code : GhReasonable Z ω R κ) : GhWeakPartition Z ω κ := by
  intro A S X θ tk small order space E sub
  obtain ⟨D,Δ,closed,good⟩ := code A θ tk small
  exact gh_martin_club Z real ad wk reg tk small order closed good space sub

#print axioms gh_martin_club
#print axioms gh_martin_weak
end UltimateL.Intro.RankMarker
