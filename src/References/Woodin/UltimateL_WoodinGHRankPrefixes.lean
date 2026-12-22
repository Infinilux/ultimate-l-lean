import UltimateL_WoodinGHRankArrays

/-! Translate the lexicographic prefix of a play into a real
mask on the ordinal coordinates and apply the reflected bound. -/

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

variable (dec : GhReadRanks Z ω R H κ G U X h D)
    (choices : GhCoordinateChoices Z ω R γ G U)

include choices tags in
theorem gh_coordinate_mask (B : M.Domain) :
    ∃ q, M.mem q R ∧ ∀ i, M.mem i γ → (GhOffers Z ω R G U q i a ↔ M.mem i B) := by
  obtainₛ Y,w := ⟪γ ∪ R⟫
  obtainₛ C,_cr,read := ⟪i,y ∈ Y | i ∈ B ↔ GhEqual(y,a)⟫ using J
  have total i (ig : M.mem i γ) : ∃ y, M.mem y R ∧ Rd_entry_d i y C := by
    by_cases h : M.mem i B
    · exact ⟨a,tags.ar,(read i a).mpr ⟨(w i).mpr (.inl ig),(w a).mpr (.inr tags.ar),iff_of_true h rfl⟩⟩
    · exact ⟨b,tags.br,(read i b).mpr ⟨(w i).mpr (.inl ig),(w b).mpr (.inr tags.br),
        iff_of_false h (Ne.symm tags.ab)⟩⟩
  obtain ⟨q,qr,hit,safe⟩ := choices C total
  refine ⟨q,qr,fun i ig => ⟨fun m =>
    ((read i a).mp (safe i a ig tags.ar m)).2.2.mpr rfl,?_⟩⟩
  intro ib
  obtain ⟨y,yr,m⟩ := hit i ig
  have ya : y = a := ((read i y).mp (safe i y ig yr m)).2.2.mp ib
  exact ya ▸ m

variable {ξ i n f : M.Domain}

include tags ok prod inj dec choices in
theorem gh_prefix_mask (S i n : M.Domain) (xk : M.mem ξ κ) :
    ∃ q, M.mem q R ∧ ∀ x, M.mem x R →
      (GhThrough (M := M) ω A S D x i n ξ ↔ GhPrefixReady Z ω R H G U a γ ξ q x) := by
  obtainₛ B,bx := ⟪l ∈ γ | ∃ p ∈ X, ∃ j ∈ A, ∃ m ∈ ω,
    rd_entry0_sat_l(p,l,h) ∧ kpair0_sat_l(p,j,m) ∧
      (rd_entry0_sat_l(j,i,S) ∨ (GhEqual(j,i) ∧ (m ∈ n ∨ GhEqual(m,n))))⟫
  obtain ⟨q,qr,read⟩ := gh_coordinate_mask Z tags choices B
  refine ⟨q,qr,fun x xr => ⟨?_,?_⟩⟩
  · intro th l lg sel
    obtain ⟨_,p,px,j,ja,m,mw,pl,pjm,earlier⟩ := (bx l).mp ((read l lg).mp sel)
    exact (gh_decode_below Z ok dec xr px pjm pl (ok.mem xk) (ok.transitive ξ xk)).mp
      (th j ja m mw earlier)
  · intro ready j ja m mw earlier
    obtain ⟨p,pjm⟩ := J.total j m
    have px := (prod p).mpr ⟨j,ja,m,mw,pjm⟩
    obtain ⟨l,lg,pl⟩ := inj.1.2.2 p px
    have sel := (read l lg).mpr ((bx l).mpr ⟨lg,p,px,j,ja,m,mw,pl,pjm,earlier⟩)
    exact (gh_decode_below Z ok dec xr px pjm pl (ok.mem xk) (ok.transitive ξ xk)).mpr
      (ready l lg sel)

include real tags resp ranks prior chart refl tests ot kt prod inj dec choices in
theorem gh_rank_digit_bound (lim : M.IsLimitOrdinal κ) (gk : M.mem γ κ)
    (map : Map (M := M) ω R f)
    (leads : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
      GhLeads (M := M) ω κ A S D x y)
    (xk : M.mem ξ κ) (ia : M.mem i A) (nw : M.mem n ω) :
    ∃ η, M.mem η κ ∧ GhDigitBound (M := M) ω R A S D f i n ξ η := by
  obtain ⟨q,qr,mask⟩ := gh_prefix_mask Z tags lim.1 prod inj dec choices S i n xk
  obtain ⟨p,pin⟩ := J.total i n
  have px := (prod p).mpr ⟨i,ia,n,nw,pin⟩
  obtain ⟨l,lg,pl⟩ := inj.1.2.2 p px
  have total x (xr : M.mem x R) y (yr : M.mem y R) (xy : Rd_entry_d x y f)
      (ready : GhPrefixReady Z ω R H G U a γ ξ q x) :
      GhOfferedBelow Z ω R H G U y l κ := by
    apply (gh_decode_below Z lim.1 dec yr px pin pl lim.1 (fun _ v => v)).mp
    apply leads x xr y yr xy i ia n nw
    intro j ja m mw earlier
    obtain ⟨v,vx,e⟩ := (mask x xr).mpr ready j ja m mw earlier
    exact ⟨v,lim.1.transitive ξ xk v vx,e⟩
  obtain ⟨η,ek,bound⟩ := gh_prefix_reflection Z real tags resp ranks prior chart refl tests ot kt
    lim gk xk lg qr map total
  exact ⟨η,ek,fun x xr y yr xy h =>
    (gh_decode_below Z lim.1 dec yr px pin pl (lim.1.mem ek) (lim.1.transitive η ek)).mpr
    (bound x xr y yr xy ((mask x xr).mp h))⟩

#print axioms gh_coordinate_mask
#print axioms gh_prefix_mask
#print axioms gh_rank_digit_bound
end UltimateL.Intro.RankMarker
