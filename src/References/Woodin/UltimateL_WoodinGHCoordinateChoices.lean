import UltimateL_WoodinGHUniformChart

/-! A fixed chart, determined by the earlier rank segment, suffices
for real-valued multivalued choices over the entire segment. -/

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

set_predicate GhOffers / ghOffers_m (ω R G U p i y) in M using Z :=
  ⟪∃ x ∈ R, rd_entry0_sat_l(x,i,G) ∧ GhChoiceRow(ω,R,U,p,x,y)⟫

def GhCoordinateChoices (ω R γ G U : M.Domain) : Prop :=
  ∀ A, (∀ i, M.mem i γ → ∃ y, M.mem y R ∧ Rd_entry_d i y A) →
    ∃ p, M.mem p R ∧
      (∀ i, M.mem i γ → ∃ y, M.mem y R ∧ GhOffers Z ω R G U p i y) ∧
      ∀ i y, M.mem i γ → M.mem y R → GhOffers Z ω R G U p i y → Rd_entry_d i y A

include real tags resp ad ranks prior chart in
theorem gh_coordinate_choices (ok : M.IsOrdinal κ) (gk : M.mem γ κ) :
    GhCoordinateChoices Z ω R γ G U := by
  obtain ⟨L,l,prog⟩ := gh_uniform_programs Z chart
  have unique r i j (ri : Rd_entry_d r i L) (rj : Rd_entry_d r j L) : i = j := by
    obtain ⟨_,_,_,_,_,_,s,xi⟩ := (gh_pair_norm_read Z l).mp ri
    obtain ⟨_,_,_,_,_,_,d,xj⟩ := (gh_pair_norm_read Z l).mp rj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s d
    exact ranks.unique _ _ _ ((gh_prior_read Z prior).mp xi).2.2 ((gh_prior_read Z prior).mp xj).2.2
  have surj i (ig : M.mem i γ) : ∃ x, M.mem x R ∧ Rd_entry_d x i G := by
    obtain ⟨x,xr,h⟩ := ranks.onto i (ok.transitive γ gk i ig)
    exact ⟨x,xr,(gh_prior_read Z prior).mpr ⟨xr,ig,h⟩⟩
  have onto i (ig : M.mem i γ) : ∃ r, M.mem r R ∧ Rd_entry_d r i L := by
    obtain ⟨x,xr,xi⟩ := surj i ig
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr xr
    exact ⟨r,rr,(gh_pair_norm_read Z l).mpr ⟨rr,ig,x,xr,x,xr,h,xi⟩⟩
  have ops := gh_program_ops Z real tags resp prog (ok.mem gk) unique onto
  intro A hit
  obtainₛ B,bx := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R, ∃ i ∈ γ,
    GhSplit(ω,r,x,y) ∧ rd_entry0_sat_l(x,i,G) ∧ rd_entry0_sat_l(i,y,A)⟫
  have total i (ig : M.mem i γ) : ∃ r, M.mem r R ∧ M.mem r B ∧ Rd_entry_d r i L := by
    obtain ⟨x,xr,xi⟩ := surj i ig
    obtain ⟨y,yr,iy⟩ := hit i ig
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr yr
    exact ⟨r,rr,(bx r).mpr ⟨rr,x,xr,y,yr,i,ig,h,xi,iy⟩,
      (gh_pair_norm_read Z l).mpr ⟨rr,ig,x,xr,y,yr,h,xi⟩⟩
  obtain ⟨p,pr,safe,meets⟩ := gh_cover_of_ops Z real (ok.mem gk) ops total ad
  refine ⟨p,pr,?_,?_⟩
  · intro i ig
    obtain ⟨r,rr,rp,ri⟩ := meets i ig
    obtain ⟨_,_,x,xr,y,yr,h,xi⟩ := (gh_pair_norm_read Z l).mp ri
    exact ⟨y,yr,x,xr,xi,r,rr,h,rp⟩
  · rintro i y _ _ ⟨x,_,xi,r,rr,h,rp⟩
    obtain ⟨_,_,_,_,_,j,_,s,xj,jy⟩ := (bx r).mp (safe r rr rp)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s h
    obtain rfl := ranks.unique _ i j ((gh_prior_read Z prior).mp xi).2.2 ((gh_prior_read Z prior).mp xj).2.2
    exact jy

#print axioms gh_coordinate_choices
end UltimateL.Intro.RankMarker
