import UltimateL_WoodinGHMoschovakis

/-! Lift a real norm to pairs, keeping the original rank. This
produces one universal relation for partial choices meeting every rank. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F U A : M.Domain} (real : Baire_d J ω R)

variable (ad : AD_d J) (ord : M.IsOrdinal θ)
    (fn : ∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

set_predicate GhChoiceRow / ghChoiceRow_m (ω R U p x y) in M using Z :=
  ⟪∃ r ∈ R, GhSplit(ω,r,x,y) ∧ rd_entry0_sat_l(p,r,U)⟫

include real ad ord fn surj in
theorem gh_coding_choices :
    ∃ U, ∀ A, (∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F ∧
      ∃ y, M.mem y R ∧ Rd_entry_d x y A) →
      ∃ p, M.mem p R ∧
        (∀ x y, M.mem x R → M.mem y R → GhChoiceRow Z ω R U p x y → Rd_entry_d x y A) ∧
        ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F ∧
          ∃ y, M.mem y R ∧ GhChoiceRow Z ω R U p x y := by
  obtainₛ W,w := ⟪R ∪ θ⟫
  obtainₛ G,_gr,g := ⟪r,i ∈ W | ∃ x ∈ R, ∃ y ∈ R,
    GhSplit(ω,r,x,y) ∧ rd_entry0_sat_l(x,i,F)⟫ using J
  have unique r i j (ri : Rd_entry_d r i G) (rj : Rd_entry_d r j G) : i = j := by
    obtain ⟨_,_,_,_,_,_,s,xi⟩ := (g r i).mp ri
    obtain ⟨_,_,_,_,_,_,t,xj⟩ := (g r j).mp rj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    exact fn _ _ _ xi xj
  have onto i (it : M.mem i θ) : ∃ r, M.mem r R ∧ Rd_entry_d r i G := by
    obtain ⟨x,xr,xi⟩ := surj i it
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr xr
    exact ⟨r,rr,(g r i).mpr ⟨(w r).mpr (.inl rr),(w i).mpr (.inr it),x,xr,x,xr,h,xi⟩⟩
  obtain ⟨U,law⟩ := gh_moschovakis Z real ord unique onto ad
  refine ⟨U,fun A hit => ?_⟩
  obtainₛ B,b := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(ω,r,x,y) ∧ rd_entry0_sat_l(x,y,A)⟫
  have total i (it : M.mem i θ) : ∃ r, M.mem r R ∧ M.mem r B ∧ Rd_entry_d r i G := by
    obtain ⟨x,xr,xi,y,yr,xy⟩ := hit i it
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr yr
    exact ⟨r,rr,(b r).mpr ⟨rr,x,xr,y,yr,h,xy⟩,(g r i).mpr
      ⟨(w r).mpr (.inl rr),(w i).mpr (.inr it),x,xr,y,yr,h,xi⟩⟩
  obtain ⟨p,pr,safe,meets⟩ := law B total
  refine ⟨p,pr,?_,?_⟩
  · rintro x y _ _ ⟨r,rr,h,rp⟩
    obtain ⟨_,_,_,_,_,k,xy⟩ := (b r).mp (safe r rr rp)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 h k
    exact xy
  · intro i it
    obtain ⟨r,rr,rp,ri⟩ := meets i it
    obtain ⟨_,_,x,xr,y,yr,h,xi⟩ := (g r i).mp ri
    exact ⟨x,xr,xi,y,yr,r,rr,h,rp⟩


include real ad ord fn surj in
theorem gh_subset_chart :
    ∃ V, ∀ S, M.MemberSubset S θ → ∃ p, M.mem p R ∧ ∀ i, M.mem i θ →
      (M.mem i S ↔ ∃ x, M.mem x R ∧ Rd_entry_d p x V ∧ Rd_entry_d x i F) := by
  obtain ⟨U,choice⟩ := gh_coding_choices Z real ad ord fn surj
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  obtainₛ V,_vr,read := ⟪p,x ∈ R | GhChoiceRow(ω,R,U,p,x,a)⟫ using J
  refine ⟨V,fun S _ => ?_⟩
  obtainₛ A,_ar,law := ⟪x,y ∈ R | ∃ i ∈ θ, rd_entry0_sat_l(x,i,F) ∧ (i ∈ S ↔ GhEqual(y,a))⟫ using J
  have hit i (it : M.mem i θ) : ∃ x, M.mem x R ∧ Rd_entry_d x i F ∧
      ∃ y, M.mem y R ∧ Rd_entry_d x y A := by
    obtain ⟨x,xr,xi⟩ := surj i it
    refine ⟨x,xr,xi,?_⟩
    by_cases h : M.mem i S
    · exact ⟨a,tags.ar,(law x a).mpr ⟨xr,tags.ar,i,it,xi,iff_of_true h rfl⟩⟩
    · exact ⟨b,tags.br,(law x b).mpr ⟨xr,tags.br,i,it,xi,iff_of_false h (Ne.symm tags.ab)⟩⟩
  obtain ⟨p,pr,safe,meets⟩ := choice A hit
  refine ⟨p,pr,fun i it => ⟨?_,?_⟩⟩
  · intro is'
    obtain ⟨x,xr,xi,y,yr,h⟩ := meets i it
    obtain ⟨_,_,j,_,xj,e⟩ := (law x y).mp (safe x y xr yr h)
    obtain rfl := fn x i j xi xj
    exact ⟨x,xr,(read p x).mpr ⟨pr,xr,e.mp is' ▸ h⟩,xi⟩
  · rintro ⟨x,xr,px,xi⟩
    obtain ⟨_,_,j,_,xj,e⟩ := (law x a).mp (safe x a xr tags.ar ((read p x).mp px).2.2)
    exact (fn x j i xj xi) ▸ e.mpr rfl

#print axioms gh_coding_choices
#print axioms gh_subset_chart
end UltimateL.Intro.RankMarker
