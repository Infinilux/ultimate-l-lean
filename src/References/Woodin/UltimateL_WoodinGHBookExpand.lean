import UltimateL_WoodinGHBookAction

/-! The range is precisely the rudimentary step, with the original range recovered by tag zero. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

variable {w R θ A B C D G E F I J₀ H L P Q S T U V W X Y N o r i j k s t b x y z : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable {π f g h u v α β γ : M.Domain → M.Domain} {n m : Nat}
    {p q : M.Domain → M.Domain → Prop}
variable (book : GhBook Z w R θ π)

variable {a c d e j₁ t₁ O H₁ : M.Domain} {l r τ δ : M.Domain → M.Domain}
    (ew : M.mem e w) (ez : ∀ i, ¬ M.mem i e)
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

include real ew in
theorem gh_expand_hit (en : GhBookOnto (M := M) R U F) (ex : GhExpand Z w R e F G)
    (iw : M.mem i w) (au : M.mem A U) (bu : M.mem B U) (cu : M.mem C U)
    (pick : GhPick (M := M) i A B C y) : ∃ x, M.mem x R ∧ Rd_entry_d x y G := by
  obtain ⟨a,ar,aa⟩ := en.2 A au
  obtain ⟨b,br,bb⟩ := en.2 B bu
  obtain ⟨c,cr,cc⟩ := en.2 C cu
  obtain ⟨x,xr,t,inputs,ti⟩ := gh_input_code Z real ew iw ar br cr
  exact ⟨x,xr,(ex.2 x y).mpr ⟨xr,t,a,b,c,i,A,B,C,inputs,ti,aa,bb,cc,pick⟩⟩

include real ew ez in
theorem gh_expand_onto (en : GhBookOnto (M := M) R U F) (step : Rd_step_d U V)
    (ex : GhExpand Z w R e F G) : GhBookOnto (M := M) R V G := by
  obtain ⟨G',gf,ex'⟩ := gh_expand_exists Z real ew en.1 step
  obtain rfl := gh_expand_unique Z ex ex'
  refine ⟨gf,?_⟩
  intro y yv
  rcases (step y).mp yv with yu | ⟨k,a,b,c,au,bu,cu,law⟩
  · exact gh_expand_hit Z real ew en ex ew yu yu yu (gh_pick_zero Z ez y y y)
  obtain ⟨i,tag⟩ := num_exists_l K (pc_tag_l k)
  exact gh_expand_hit Z real ew en ex (num_mem_l Z.1 real.1 tag) au bu cu
    (gh_pick_iff.mpr (.inl ⟨k,tag,law⟩))

include ew in
theorem gh_name_digit_read (na : GhRealName (M := M) w α) :
    ∃ δ : M.Domain → M.Domain, ∀ x, Fn0_d w w x → Rd_entry_d e (δ x) (α x) := by
  have val x : ∃ i, Fn0_d w w x → Rd_entry_d e i (α x) := by
    by_cases xf : Fn0_d w w x
    · obtain ⟨i,_,ei⟩ := (na.2.2 x xf).2.1 e ew
      exact ⟨i,fun _ => ei⟩
    exact ⟨e,fun h => (xf h).elim⟩
  exact ⟨fun x => Classical.choose (val x),fun x => Classical.choose_spec (val x)⟩

include real ad dc th book ew in
set_option maxHeartbeats 2000000 in
theorem gh_expand_choice (fn : Fn0_d R U F) (ex : GhExpand Z w R e F G)
    (ev : GhMapRead (M := M) w F π) (get : GhMapRead (M := M) w G τ) :
    GhBookChoice Z w R θ π 5 τ := by
  obtain ⟨t,a,b,c,nt,na,nb,nc,law⟩ := gh_input_names Z real
  obtain ⟨δ,read⟩ := gh_name_digit_read ew nt
  apply gh_choice_pick Z real ad dc th book ew nt read
    (gh_value_read Z π na) (gh_value_read Z π nb) (gh_value_read Z π nc)
  intro x xf
  have run := ((ex.2 x _).mp ((get x xf _).mpr rfl)).2
  exact (gh_instruction_read Z real fn (law x xf) (nt.2.2 x xf) (read x xf)
    ((ev _ (na.2.2 x xf) _).mpr rfl) ((ev _ (nb.2.2 x xf) _).mpr rfl)
    ((ev _ (nc.2.2 x xf) _).mpr rfl)).mp run

include real ad dc th ew ez in
theorem gh_expand_diagram (tr : M.TransitiveSet U) (diag : GhDiagram Z w R θ U F)
    (step : Rd_step_d U V) (ex : GhExpand Z w R e F G) :
    GhDiagram Z w R θ V G := by
  have en := gh_expand_onto Z real ew ez diag.1 step ex
  obtain ⟨π,ev⟩ := gh_map_read Z real diag.1.1
  obtain ⟨τ,get⟩ := gh_map_read Z real en.1
  have old := gh_diagram_book Z real ad dc th tr diag ev
  have new := gh_expand_choice Z real ad dc th old ew diag.1.1 ex ev get
  exact gh_diagram_intro Z real en get (gh_choice_member Z real ad dc th old new new)

#print axioms gh_expand_hit
#print axioms gh_expand_onto
#print axioms gh_name_digit_read
#print axioms gh_expand_choice
#print axioms gh_expand_diagram
end UltimateL.Intro.RankMarker
