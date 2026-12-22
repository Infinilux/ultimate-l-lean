import UltimateL_WoodinGHRankTests

/-! Common bounds on real requests, in particular on charts
which offer representatives at every coordinate. -/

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

set_predicate GhUnder / ghUnder_m (H κ y) in M :=
  ⟪∃ i ∈ κ, GhAtStage(H,y,i)⟫

include refl tests ot kt prior in
theorem gh_request_bound (gk : M.mem γ κ) {p} (pr : M.mem p R)
    (total : ∀ x, M.mem x R → ∃ y, M.mem y R ∧ GhUnder (M := M) H κ y ∧
      GhRequests Z ω R P a b t u G γ p x y) :
    ∃ l, M.mem l κ ∧ ∀ x, M.mem x R → ∃ y, M.mem y R ∧ GhUnder (M := M) H l y ∧
      GhRequests Z ω R P a b t u G γ p x y := by
  have gt := ot.transitive κ kt γ gk
  have small z (zg : M.mem z G) : ∃ r, M.mem r R ∧ ∃ i, M.mem i θ ∧ KPair_d M z r i := by
    obtain ⟨r,rr,i,ig,h,_⟩ := (prior z).mp zg
    exact ⟨r,rr,i,ot.transitive γ gt i ig,h⟩
  obtain ⟨l,lk,h⟩ := refl γ G p gk prior pr (fun x xr => by
    obtain ⟨y,yr,yk,req⟩ := total x xr
    exact ⟨y,yr,yk,(tests G γ p x y small gt pr xr yr).mpr req⟩)
  refine ⟨l,lk,fun x xr => ?_⟩
  obtain ⟨y,yr,yl,ask⟩ := h x xr
  exact ⟨y,yr,yl,(tests G γ p x y small gt pr xr yr).mp ask⟩

include real tags ranks refl tests ot kt prior chart in
theorem gh_offer_bound (lim : M.IsLimitOrdinal κ) (gk : M.mem γ κ) {q} (qr : M.mem q R)
    (total : ∀ i, M.mem i γ → ∃ y, M.mem y R ∧ GhUnder (M := M) H κ y ∧ GhOffers Z ω R G U q i y) :
    ∃ l, M.mem l κ ∧ ∀ i, M.mem i γ → ∃ y, M.mem y R ∧
      GhUnder (M := M) H l y ∧ GhOffers Z ω R G U q i y := by
  obtain ⟨p,pr,sp⟩ := gh_split_pair Z real tags.ar qr
  have ask x (xr : M.mem x R) : ∃ y, M.mem y R ∧ GhUnder (M := M) H κ y ∧
      GhRequests Z ω R P a b t u G γ p x y := by
    have avail : ∃ y, M.mem y R ∧ GhUnder (M := M) H κ y ∧
        ∀ i, M.mem i γ → Rd_entry_d x i G → GhOffers Z ω R G U q i y := by
      by_cases h : ∃ i, M.mem i γ ∧ Rd_entry_d x i G
      · obtain ⟨i,ig,xi⟩ := h
        obtain ⟨y,yr,yk,v⟩ := total i ig
        exact ⟨y,yr,yk,fun j _ xj => ranks.unique x i j ((gh_prior_read Z prior).mp xi).2.2
          ((gh_prior_read Z prior).mp xj).2.2 ▸ v⟩
      · obtain ⟨y,yr,k⟩ := ranks.onto γ gk
        exact ⟨y,yr,⟨γ,gk,k⟩,fun i ig xi => (h ⟨i,ig,xi⟩).elim⟩
    obtain ⟨y,yr,yk,v⟩ := avail
    refine ⟨y,yr,yk,?_,?_⟩
    · intro r V s h
      obtain rfl := (gh_split_eq Z real.1 s sp).2
      obtain rfl := gh_uniform_unique Z h chart
      exact v
    · rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,h,_⟩
      exact (gh_tag_ne Z real.1 (Ne.symm tags.ab) h sp).elim
  obtain ⟨l,lk,bound⟩ := gh_request_bound Z prior refl tests ot kt gk pr ask
  refine ⟨l,lk,fun i ig => ?_⟩
  obtain ⟨x,xr,h⟩ := ranks.onto i (lim.1.transitive γ gk i ig)
  obtain ⟨y,yr,yl,k⟩ := bound x xr
  exact ⟨y,yr,yl,k.1 q U sp chart i ig ((gh_prior_read Z prior).mpr ⟨xr,ig,h⟩)⟩

#print axioms gh_request_bound
#print axioms gh_offer_bound
end UltimateL.Intro.RankMarker
