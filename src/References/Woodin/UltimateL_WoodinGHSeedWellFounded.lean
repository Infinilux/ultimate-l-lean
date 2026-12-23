import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import UltimateL_WoodinGHSeedRelation

/-! Internal well-foundedness of the actual YesMetaZFC reduced power.
Take a membership-minimal target value among all representatives over the proposed subset. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable (seed : GhSeedPoint (M:=M) C f p s H)

include hw map rc tt seed in
set_option maxHeartbeats 3900000 in
theorem gh_seed_well_founded (source : Smem_d J d C R) (old : M.MemberSubset G C)
    (model : Rp_model_d J p C H R c G q X S) : Wf_rel_d X S := by
  intro Y yx ne
  obtainₛ L,read := ⟪a ∈ T | ∃ A ∈ Y, ∃ g ∈ G, rd_entry0_sat_l(g,A,q) ∧ GhSeedValue(f,s,g,a)⟫
  have reps A (ay : M.mem A Y) :
      ∃ g a, M.mem g G ∧ Rd_entry_d g A q ∧ M.mem a T ∧ GhSeedValue (M:=M) f s g a := by
    obtain ⟨g,ga⟩ := (model.map.range A).mp (yx A ay)
    have gg := model.map.projection.input_mem_of_pairMember ga
    obtain ⟨a,at',value⟩ := gh_seed_evaluate Z hw map rc tt seed (old g gg) (model.map.functions g gg)
    exact ⟨g,a,gg,ga,at',value⟩
  obtain ⟨A,ay⟩ := ne
  obtain ⟨g,a,gg,ga,at',val⟩ := reps A ay
  obtain ⟨b,bl,minimal⟩ := KP.mem_minimal_exists_d K
    ⟨a,(read a).mpr ⟨at',A,ay,g,gg,ga,val⟩⟩
  obtain ⟨_,D,dy,h,hg,hd,hb⟩ := (read b).mp bl
  refine ⟨D,dy,?_⟩
  intro E ey ed
  obtain ⟨u,t,ug,ue,tt',ut⟩ := reps E ey
  obtain ⟨W,wh,edge⟩ := (model.relation u h E D ue hd).mp ed
  apply minimal t ((read t).mpr ⟨tt',E,ey,u,ug,ue,ut⟩)
  apply gh_seed_relation Z hw map rc tt seed (old u ug) (model.map.functions u ug)
    (old h hg) (model.map.functions h hg) ut hb wh
  intro i iw
  obtain ⟨x,_,y,_,ix,iy,xy⟩ := edge i iw
  exact ⟨x,y,ix,iy,((source.2 x y).mp xy).2.2⟩

include hw map rc tt seed in
set_option maxHeartbeats 2600000 in
theorem gh_seed_power (source : Smem_d J d C R) :
    ∃ G c q X S, (∀ g, M.mem g G ↔ M.mem g C ∧ Fn0_d p C g) ∧
      Rp_model_d J p C H R c G q X S ∧ Wf_rel_d X S := by
  have copy := seed
  obtain ⟨_,pc,_⟩ := copy
  obtain ⟨g,gc,fg,_⟩ := source_constant_l K rc pc pc
  obtain ⟨_,_,ultra⟩ := gh_seed_ultra Z hw map rc tt seed
  obtain ⟨G,c,q,X,S,all,model⟩ := rp_family_model_l J Z ultra.base gc fg R
  exact ⟨G,c,q,X,S,all,model,gh_seed_well_founded Z hw map rc tt seed source
    (fun g gg => ((all g).mp gg).1) model⟩

#print axioms gh_seed_well_founded
#print axioms gh_seed_power
end UltimateL.Intro.RankMarker
