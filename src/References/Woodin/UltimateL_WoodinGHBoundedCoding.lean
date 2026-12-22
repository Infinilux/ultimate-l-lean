import UltimateL_WoodinGHImageCoding

/-! Bounded Moschovakis coding. Only the real set and an ordinal
norm must be present in the KP structure. The very same decoder
covers every subset in the ambient AD universe. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open Pmax
variable {L : Structure.{0}} (k : L.Models KP) (e : FullMap L M)
variable {w R θ F : L.Domain} (real : Baire_d J (e.map w) (e.map R))

variable (ad : AD_d J) (ord : M.IsOrdinal (e.map θ))
    (fn : ∀ x i j, Rd_entry_d x i (e.map F) → Rd_entry_d x j (e.map F) → i = j)
    (surj : ∀ i, M.mem i (e.map θ) → ∃ x, M.mem x (e.map R) ∧ Rd_entry_d x i (e.map F))

include k real ad ord fn surj in
theorem gh_bounded_coding : ∃ V : L.Domain, GHBoundedCoding e R θ V F := by
  obtain ⟨G,g⟩ := gh_image_norm Z k e real θ F
  have unique r i j (ri : Rd_entry_d r i (e.map G)) (rj : Rd_entry_d r j (e.map G)) : i = j := by
    obtain ⟨_,_,_,_,_,_,s,xi⟩ := (g r i).mp ri
    obtain ⟨_,_,_,_,_,_,t,xj⟩ := (g r j).mp rj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    exact fn _ _ _ xi xj
  have onto i (it : M.mem i (e.map θ)) : ∃ r, M.mem r (e.map R) ∧ Rd_entry_d r i (e.map G) := by
    obtain ⟨x,xr,xi⟩ := surj i it
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr xr
    exact ⟨r,rr,(g r i).mpr ⟨rr,it,x,xr,x,xr,h,xi⟩⟩
  obtain ⟨U,law⟩ := gh_image_moschovakis Z k e real ad ord unique onto
  obtain ⟨a,b,_,_,tags⟩ := gh_image_tags Z e real
  obtain ⟨V,read⟩ := gh_image_decoder Z k e real U tags.ar
  refine ⟨V,fun S _ => ?_⟩
  let A := e.map R
  let T := e.map θ
  let N := e.map F
  let w' := e.map w
  let yes := e.map a
  obtainₛ B,test := ⟪r ∈ A | ∃ x ∈ A, ∃ y ∈ A, GhSplit(w',r,x,y) ∧
    ∃ i ∈ T, rd_entry0_sat_l(x,i,N) ∧ (i ∈ S ↔ GhEqual(y,yes))⟫
  have hit i (it : M.mem i T) : ∃ r, M.mem r A ∧ M.mem r B ∧ Rd_entry_d r i (e.map G) := by
    obtain ⟨x,xr,xi⟩ := surj i it
    have tag : ∃ y, M.mem y A ∧ (M.mem i S ↔ y = yes) := by
      by_cases h : M.mem i S
      · exact ⟨yes,tags.ar,iff_of_true h rfl⟩
      · exact ⟨e.map b,tags.br,iff_of_false h (Ne.symm tags.ab)⟩
    obtain ⟨y,yr,bit⟩ := tag
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr yr
    exact ⟨r,rr,(test r).mpr ⟨rr,x,xr,y,yr,h,i,it,xi,bit⟩,
      (g r i).mpr ⟨rr,it,x,xr,y,yr,h,xi⟩⟩
  obtain ⟨p,pr,safe,meets⟩ := law B hit
  refine ⟨p,pr,fun i it => ⟨?_,?_⟩⟩
  · intro is'
    obtain ⟨r,rr,rp,ri⟩ := meets i it
    obtain ⟨_,x,xr,y,_,s,j,_,xj,bit⟩ := (test r).mp (safe r rr rp)
    obtain ⟨_,_,_,_,_,_,t,xi⟩ := (g r i).mp ri
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    obtain rfl := fn _ _ _ xi xj
    have eq : y = e.map a := bit.mp is'
    exact ⟨x,xr,(read p x).mpr ⟨pr,xr,r,rr,eq ▸ s,rp⟩,xi⟩
  · rintro ⟨x,_,px,xi⟩
    obtain ⟨_,_,r,rr,s,rp⟩ := (read p x).mp px
    obtain ⟨_,_,_,_,_,t,j,_,xj,bit⟩ := (test r).mp (safe r rr rp)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    exact (fn _ _ _ xj xi) ▸ bit.mpr rfl

#print axioms gh_bounded_coding
end UltimateL.Intro.RankMarker
