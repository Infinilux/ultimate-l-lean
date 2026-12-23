import UltimateL_WoodinGHCandidateRelation

/-! A nonempty rejection section of a continuous operator at
an OD real has an OD input. No input table is assumed OD. -/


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

include real ad dc th index ox fam num xf od in
set_option maxHeartbeats 1800000 in
theorem gh_select_rejected (tr : GhContinuousMap Z w θ I X q T E)
    (fx : M.mem F X) (miss : ¬ GhEvaluates (M := M) w q T F x) :
    ∃ G, M.mem G X ∧ Od_d G ∧ ¬ GhEvaluates (M := M) w q T G x := by
  have hw := real.1
  have qt := tr.1.1
  obtain ⟨κ,kt,p,small,Q,B,pair,space,flip,_⟩ := gh_flip_family Z real ad dc th qt index
    (gh_numbered_cover Z real th tr.1.2.2.2.1)
  have oq := od_ordinal_l Z (th.1.mem qt)
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_parameter_l Z w) (ob_ordinal_l Z w (th.1.mem qt)) pair)
  obtain ⟨W,ow,read⟩ := gh_candidate_relation Z hw ox oq tr.1.2.1
    (od_ordinal_l Z (th.1.mem kt)) oQ (gh_words_od Z hw oQ space)
    (od_ordinal_l Z (th.1.mem small)) od
  have law G (gx : M.mem G X) : (∃ t, Rd_entry_d G t W) ↔ ¬ GhEvaluates (M := M) w q T G x := by
    obtain ⟨A,ga⟩ := gh_operation_value Z tr gx
    obtain ⟨af,pres⟩ := tr.1.2.2.2.2.2 G A ga
    obtain ⟨L,h⟩ := flip A (fun _ _ su => (af.bound_l su).2) pres
    exact (exists_congr (read G)).trans (gh_candidate_run Z hw xf h ga tr)
  have ok G t (gt : Rd_entry_d G t W) : Fn0_d I D G ∧ Fn0_d w p t :=
    ⟨((fam G).mp ((read G t).mp gt).1).1,((read G t).mp gt).2.1⟩
  obtain ⟨N,on',enum⟩ := gh_schedule Z hw
  obtain ⟨_,β,bt,H,oh,bij⟩ := num
  obtain ⟨G,u,og,gf,uf,h⟩ := gh_adherent_od Z hw index enum (th.1.mem bt) (th.1.mem small)
    bij ok ⟨F,(law F fx).mpr miss⟩ ow on' oh
  have c := gh_candidate_closed Z hw index enum fam tr xf gf uf h (fun G u => (read G u).mp)
  exact ⟨G,c.1,og,(law G c.1).mp ⟨u,(read G u).mpr c⟩⟩

include real ad dc th index ox cover fam num xf od in
theorem gh_select_input (op : GhComputes Z w θ I X test)
    (fx : M.mem F X) (yes : test F x) :
    ∃ G, M.mem G X ∧ Od_d G ∧ test G x := by
  obtain ⟨q,T,E,tr,law⟩ := gh_negate Z real ad dc th index ox cover op
  have eval G (gx : M.mem G X) : GhEvaluates (M := M) w q T G x ↔ ¬ test G x := by
    obtain ⟨A,ga⟩ := gh_operation_value Z tr gx
    exact (gh_evaluates_iff Z tr ga).trans (law G A ga x xf)
  obtain ⟨G,gx,og,h⟩ := gh_select_rejected Z real ad dc th index ox fam num xf od tr fx
    (fun k => (eval F fx).mp k yes)
  exact ⟨G,gx,og,Classical.byContradiction fun k => h ((eval G gx).mpr k)⟩

#print axioms gh_select_rejected
#print axioms gh_select_input
end UltimateL.Intro.RankMarker
