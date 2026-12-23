import UltimateL_WoodinGHResponseRows

/-! A single selector on coded sequences rules out failure of real coding of measures. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable {s v k d p t e o : M.Domain}
variable (total : GhTotalResponses (M := M) R L)

variable (cover : ∀ B, M.MemberSubset B D → ∃ y, M.mem y R ∧ Rd_entry_d y B G)
    (space : Fseq_space_d J w P D)

include real ad np chart cover space in
set_option maxHeartbeats 1750000 in
theorem gh_cover_of_rows (avoids : GhAvoidRows Z w R D N G A)
    (pick : GhChoiceGraph Z R A) : GhMeasureCover Z w R P := by
  obtain ⟨L,runs,tot⟩ := gh_total_responses Z real
  obtain ⟨H,hf,sel⟩ := pick
  obtainₛ (point) F,ff,read := ⟪c ∈ R ↦ r ∈ R | ∃ s ∈ R,
    GhResponseRows(w,R,N,L,c,s) ∧ rd_entry0_sat_l(s,r,H)⟫ using J
  case value =>
    intro c cr
    obtain ⟨s,sr,rows,uniq⟩ := gh_response_rows Z real np tot cr
    obtain ⟨r,rr,sr'⟩ := hf.2.2 s sr
    refine ⟨r,rr,⟨s,sr,rows,sr'⟩,?_⟩
    rintro y ⟨t,tr,other,ty⟩
    obtain rfl := uniq t tr other
    exact hf.1.2 s r y sr' ty
  refine gh_measure_coding Z real ad runs chart ff (N := N) ?_ cover space
  intro c r hit d dd pattern
  obtain ⟨cr,s,_,rows,sr⟩ := (read c r).mp hit
  apply ((avoids s r).mp (sel s r sr)).2.2 d dd
  exact fun k kw => (pattern k kw).trans (gh_response_hit Z real tot cr rows kw)

#print axioms gh_cover_of_rows
end UltimateL.Intro.RankMarker
