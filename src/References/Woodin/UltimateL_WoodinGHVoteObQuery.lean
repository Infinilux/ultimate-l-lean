import UltimateL_WoodinGHVoteTupleCode

/-! A relative basis for every finite real formula over a presented
predicate. A single real encodes the parameters before the choice
of a presentation. The presentation need only be definable from the
parameter used for selection. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {I : M.Domain}

include real ad dc in
set_option maxHeartbeats 2000000 in
theorem gh_ob_query_in_family (th : Theta J R θ) (pt : M.mem P θ)
    (index : Fseq_space_d J w w I) (ox : Od_d X) (cover : GhPoolCover Z R X)
    (fam : GhFamily (M := M) w P I D X) (fx : M.mem F X)
    (of' : Ob_d a F) (read : GhAcceptedSet (M := M) w R P F Y)
    {k} (p : Rt_form_m (k+1)) {v : Fin k → M.Domain}
    (code : GhQueryCode Z w R c v) (oc : Ob_d a c)
    (ne : ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v)) :
    ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v) ∧ Ob_d a y := by
  obtain ⟨cr,l,lf,ol,V,q,names,name,pack,unpack⟩ := code
  obtain ⟨B,r⟩ := gh_accepted_sets Z w R P
  have input : GhComputes Z w θ I X (fun G z => M.mem z (B G)) := by
    apply gh_compute_congr Z (gh_input_test Z real ad dc th pt index ox cover fam)
    intro G _ z zf
    exact (Iff.trans (show GhAccept (M := M) w P G z ↔ M.mem z R ∧ GhAccept (M := M) w P G z from
      ⟨fun h => ⟨(real.2 z).mpr (fn0_function_l K zf),h⟩,And.right⟩) (r G z).symm)
  obtain ⟨_,_,coords⟩ := gh_coordinates Z real
  obtain ⟨_,_,range,labels⟩ := gh_labels Z real
  obtain ⟨η,T,_,tr,law⟩ :=
    gh_template_tests Z real ad dc th index ox cover coords range labels input p V names
  obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
  obtain ⟨_,tf⟩ := tr.1.2.2.1
  have oa := gh_ob_entry Z (fn0_function_l K tf).1 of' (ob_of_od_l Z a tr.1.2.1) fa
  obtain ⟨_,_,_,_,small,pr,space,_,ot,proj⟩ :=
    gh_ob_tree_of_presentation Z real ad dc th tr.1.1 index (gh_operation_out Z tr fa) oa
  obtain rfl := Z.1.eq_of_same_members Y (B F) fun x => (read x).trans (r F x).symm
  obtain ⟨y,yr,hit⟩ := ne
  obtain ⟨z,zf,zc,zy⟩ := pack y yr
  have val := (proj z zf).trans (law F A fa z zf)
  dsimp only at val
  rw [unpack z zf zc,zy] at val
  obtain ⟨x,xf,xc,xh,ob⟩ := gh_ob_fiber Z real (th.1.mem small) pr space ot lf ol cr oc
    ⟨z,zf,zc,val.mpr hit⟩
  have ans := (law F A fa x xf).mp ((proj x xf).mp xh)
  dsimp only at ans
  rw [unpack x xf xc] at ans
  exact ⟨q x,(real.2 _).mpr (fn0_function_l K (name.2.2 x xf)),ans,gh_name_ob Z name xf ob⟩

def GhObPresented (w R θ a Y : M.Domain) : Prop :=
  ∃ P, M.mem P θ ∧ ∃ I F, Fseq_space_d J w w I ∧ Ob_d a F ∧
    GhPresentation (M := M) w P I F ∧ GhAcceptedSet (M := M) w R P F Y

include real ad dc in
set_option maxHeartbeats 1900000 in
theorem gh_ob_query_hit (th : Theta J R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)
    (minimum : ∀ T, Fseq_space_d J w w T → GhDegreeMinimum Z R T)
    (pres : GhObPresented Z w R θ a Y)
    {k} (p : Rt_form_m (k+1)) {v : Fin k → M.Domain}
    (code : GhQueryCode Z w R c v) (oc : Ob_d a c)
    (ne : ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v)) :
    ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v) ∧ Ob_d a y := by
  obtain ⟨P,pt,I,F,idx,of',tab,read⟩ := pres
  obtain ⟨_,fn⟩ := tab.1
  obtain ⟨D,od,pool,each,G,gf,onto⟩ := gh_od_measure_pool Z real sub seed all th idx
    minimum ad dc pt fn tab.2.1
  obtain ⟨β,H,bt,oh,bij⟩ := gh_pool_numbering Z real.1 od (fun x hx => (each x hx).2) th gf onto
  have num : GhNumbered Z θ D := ⟨od,β,bt,H,oh,bij⟩
  have oi := gh_words_od Z real.1 (od_ordinal_l Z (real.1.isOrdinal K)) idx
  obtain ⟨X,ox,fam⟩ := gh_family Z real.1 (th.1.mem pt) oi od
  exact gh_ob_query_in_family Z real ad dc th pt idx ox
    (gh_family_cover Z real ad th idx num fam) fam (gh_in_family Z fam tab pool)
    of' read p code oc ne

#print axioms gh_ob_query_in_family
#print axioms gh_ob_query_hit
end UltimateL.Intro.RankMarker
