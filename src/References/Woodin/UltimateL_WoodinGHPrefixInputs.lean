import UltimateL_WoodinGHRegularRanks

/-! Prefix tests are real-coded. Moving to a longer segment leaves
the earlier chart and all bounded prefix tests unchanged. -/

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

variable {j L ξ i q c p : M.Domain}

include Z ranks in
theorem gh_segment_unique (seg : GhPrior (M := M) R H j L)
    {x v w} (xv : Rd_entry_d x v L) (xw : Rd_entry_d x w L) : v = w :=
  ranks.unique x v w ((gh_prior_read Z seg).mp xv).2.2 ((gh_prior_read Z seg).mp xw).2.2

include real ranks in
theorem gh_input_unique (seg : GhPrior (M := M) R H j L)
    {δ η l q' c'} (h : GhInputs Z ω R L b p γ ξ i q c)
    (k : GhInputs Z ω R L b p δ η l q' c') :
    γ = δ ∧ ξ = η ∧ i = l ∧ q = q' ∧ c = c' := by
  obtain ⟨_,_,_,_,_,_,m,n,o,v,g,s,r⟩ := h
  obtain ⟨_,_,_,_,_,_,m',n',o',v',g',s',r'⟩ := k
  obtain ⟨rfl,rfl⟩ := (gh_tag_pair_eq Z real.1 m m').2
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 n n'
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 o o'
  exact ⟨gh_segment_unique Z ranks seg g g',gh_segment_unique Z ranks seg s s',
    gh_segment_unique Z ranks seg r r',gh_split_eq Z real.1 v v'⟩

include real ranks tags ok in
theorem gh_inputs_exist (seg : GhPrior (M := M) R H j L) (jk : M.mem j κ)
    (gj : M.mem γ j) (xj : M.mem ξ j) (ij : M.mem i j) (qr : M.mem q R) (cr : M.mem c R) :
    ∃ p, M.mem p R ∧ GhInputs Z ω R L b p γ ξ i q c := by
  have fromSeg v (vj : M.mem v j) : ∃ y, M.mem y R ∧ Rd_entry_d y v L := by
    obtain ⟨y,yr,m⟩ := ranks.onto v (ok.transitive j jk v vj)
    exact ⟨y,yr,(gh_prior_read Z seg).mpr ⟨yr,vj,m⟩⟩
  obtain ⟨g,gr,hg⟩ := fromSeg γ gj
  obtain ⟨h,hr,hh⟩ := fromSeg ξ xj
  obtain ⟨l,lr,hl⟩ := fromSeg i ij
  obtain ⟨d,dr,hd⟩ := gh_split_pair Z real gr hr
  obtain ⟨m,mr,hm⟩ := gh_split_pair Z real qr cr
  obtain ⟨e,er,he⟩ := gh_split_pair Z real lr mr
  obtain ⟨p,pr,hp⟩ := gh_tag_pair Z real tags.br dr er
  exact ⟨p,pr,d,e,g,h,l,m,hp,hd,he,hm,hg,hh,hl⟩

include Z prior in
theorem gh_segment_agree (seg : GhPrior (M := M) R H j L)
    (sub : M.MemberSubset γ j) {x v} (vg : M.mem v γ) :
    Rd_entry_d x v G ↔ Rd_entry_d x v L :=
  (gh_prior_read Z prior).trans ((and_congr Iff.rfl
    ((and_iff_right vg).trans (and_iff_right (sub _ vg)).symm)).trans (gh_prior_read Z seg).symm)

include prior chart in
theorem gh_segment_chart (seg : GhPrior (M := M) R H j L)
    (sub : M.MemberSubset γ j) : GhUniform Z ω R γ L P a b t u U := by
  obtain ⟨D,h,k⟩ := chart
  refine ⟨D,fun z => (h z).trans ?_,k⟩
  constructor
  · rintro ⟨r,rr,v,vg,pair,x,xr,y,yr,s,xv⟩
    exact ⟨r,rr,v,vg,pair,x,xr,y,yr,s,(gh_segment_agree Z prior seg sub vg).mp xv⟩
  · rintro ⟨r,rr,v,vg,pair,x,xr,y,yr,s,xv⟩
    exact ⟨r,rr,v,vg,pair,x,xr,y,yr,s,(gh_segment_agree Z prior seg sub vg).mpr xv⟩

include prior in
theorem gh_segment_offer (seg : GhPrior (M := M) R H j L)
    (sub : M.MemberSubset γ j) {y} (ig : M.mem i γ) :
    GhOffers Z ω R G U p i y ↔ GhOffers Z ω R L U p i y :=
  ⟨fun ⟨x,xr,xi,h⟩ => ⟨x,xr,(gh_segment_agree Z prior seg sub ig).mp xi,h⟩,
    fun ⟨x,xr,xi,h⟩ => ⟨x,xr,(gh_segment_agree Z prior seg sub ig).mpr xi,h⟩⟩

#print axioms gh_segment_unique
#print axioms gh_input_unique
#print axioms gh_inputs_exist
#print axioms gh_segment_agree
#print axioms gh_segment_chart
#print axioms gh_segment_offer
end UltimateL.Intro.RankMarker
