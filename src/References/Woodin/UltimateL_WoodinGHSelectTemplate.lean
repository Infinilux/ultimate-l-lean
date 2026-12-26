import UltimateL_WoodinGHSelectInput

/-! Selection for projective tests with a presented predicate.
The original table may be non-OD. The selected predicate is given
by an OD homogeneous tree and an OD table below Θ. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}

variable {x : M.Domain} (fam : GhFamily (M := M) w P I D X) (num : GhNumbered Z θ D)
    (xf : Fn0_d w w x) (od : Od_d x)

open InnerModel.Relative

include real ad dc th pt index in
theorem gh_positive_of_od_table {Y : M.Domain} (of' : Od_d F)
    (pres : GhPresentation (M := M) w P I F) (read : GhAcceptedSet (M := M) w R P F Y) :
    GhPositiveBelow Z w θ Y := by
  obtain ⟨⟨C,tab⟩,rows,law⟩ := pres
  have bare : GhBare Z w θ (GhAccept (M := M) w P F) :=
    ⟨P,I,C,F,pt,index,of',tab,rows,fun z zf N h => ⟨law z zf N h,(gh_accept_iff h).symm⟩⟩
  obtainₛ B,r := ⟪z ∈ R | z ∉ Y⟫
  have comp z (zf : Fn0_d w w z) : M.mem z B ↔ ¬ M.mem z Y :=
    (r z).trans ⟨And.right,fun h => ⟨(real.2 z).mpr (fn0_function_l K zf),h⟩⟩
  have neg : GhPositiveBelow Z w θ B := gh_flip Z real ad dc th bare fun z zf =>
    (comp z zf).trans (not_congr ((read z).trans
      ⟨And.right,fun h => ⟨(real.2 z).mpr (fn0_function_l K zf),h⟩⟩))
  exact gh_small_complement Z real ad dc th neg fun z zf =>
    (Classical.not_not).symm.trans (not_congr (comp z zf).symm)

include real ad dc th pt index ox fam num in
set_option maxHeartbeats 900000 in
theorem gh_select_template {z f g Y : M.Domain}
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) (zr : M.mem z R)
    (odx : Od_d x) (odf : Od_d f) (odg : Od_d g) (odz : Od_d z)
    (φ : Rt_form_m 4) (fx : M.mem F X) (read : GhAcceptedSet (M := M) w R P F Y)
    (yes : GhRTFour φ Y R z x f g) :
    ∃ B, M.MemberSubset B R ∧ GhPositiveBelow Z w θ B ∧ GhRTFour φ B R z x f g ∧
      ∃ G, M.mem G X ∧ Od_d G ∧ GhAcceptedSet (M := M) w R P G B := by
  have cv := gh_family_cover Z real ad th index num fam
  obtain ⟨q,T,E,tr,law⟩ := gh_four_tests Z real ad dc th pt index ox cv fam xr fr gr odx odf odg φ
  have zf := fn0_of_function_l K ((real.2 z).mp zr)
  obtain ⟨G,gx,og,h⟩ := gh_select_input Z real ad dc th index ox cv fam num zf odz
    (gh_compute_eval Z tr) fx ((law F fx Y read z zr).mpr yes)
  obtain ⟨B,r⟩ := gh_accepted_sets Z w R P
  exact ⟨B G,fun a ha => ((r G a).mp ha).1,
    gh_positive_of_od_table Z real ad dc th pt index og ((fam G).mp gx).2 (r G),
    (law G gx _ (r G) z zr).mp h,G,gx,og,r G⟩

#print axioms gh_positive_of_od_table
#print axioms gh_select_template
end UltimateL.Intro.RankMarker
