import UltimateL_WoodinGHBookInputs
import UltimateL_WoodinGHBookDiagram

/-! An internal instruction reads three values from an actual function. Its definition uses no choice of representatives. -/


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

set_predicate GhInstruction / ghInstruction_m (w e F x y) in M using Z, Z.1, J, K :=
  ⟪∃ t a b c i u v z, GhFourInputs(w,x,t,a,b,c) ∧ rd_entry0_sat_l(e,i,t) ∧
    rd_entry0_sat_l(a,u,F) ∧ rd_entry0_sat_l(b,v,F) ∧ rd_entry0_sat_l(c,z,F) ∧ GhPick(i,u,v,z,y)⟫

set_predicate GhExpand / ghExpand_m (w R e F G) in M using Z, Z.1, J, K :=
  ⟪Formula.satisfies_isRelation_iff(G) ∧
    ∀ x y, rd_entry0_sat_l(x,y,G) ↔ x ∈ R ∧ GhInstruction(w,e,F,x,y)⟫

include real in
theorem gh_instruction_read (fn : Fn0_d R U F) (inputs : GhFourInputs Z w x t a b c)
    (tf : Fn0_d w w t) (ei : Rd_entry_d e i t)
    (aa : Rd_entry_d a A F) (bb : Rd_entry_d b B F) (cc : Rd_entry_d c C F) :
    GhInstruction Z w e F x y ↔ GhPick (M := M) i A B C y := by
  constructor
  · rintro ⟨t',a',b',c',i',p,q,r,h,et,ha,hb,hc,pick⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_inputs_unique Z real inputs h
    obtain rfl := (fn0_function_l K tf).1.2 e _ _ ei et
    have f := (fn0_function_l K fn).1.2
    obtain rfl := f a _ _ aa ha
    obtain rfl := f b _ _ bb hb
    obtain rfl := f c _ _ cc hc
    exact pick
  exact fun h => ⟨t,a,b,c,i,A,B,C,inputs,ei,aa,bb,cc,h⟩

include real ew in
theorem gh_instruction_total (fn : Fn0_d R U F) (xf : Fn0_d w w x) :
    ∃ y, GhInstruction Z w e F x y ∧ ∀ z, GhInstruction Z w e F x z → y = z := by
  obtain ⟨t,a,b,c,nt,na,nb,nc,read⟩ := gh_input_names Z real
  have val {u} (h : GhRealName (M := M) w u) := fn.2.1 (u x)
    ((real.2 _).mpr (fn0_function_l K (h.2.2 x xf)))
  obtain ⟨A,_,aa⟩ := val na
  obtain ⟨B,_,bb⟩ := val nb
  obtain ⟨C,_,cc⟩ := val nc
  have tf := nt.2.2 x xf
  obtain ⟨i,_,ei⟩ := tf.2.1 e ew
  have law y := gh_instruction_read Z real (y := y) fn (read x xf) tf ei aa bb cc
  obtain ⟨y,pick⟩ := gh_pick_exists Z i A B C
  exact ⟨y,(law y).mpr pick,fun z hit => gh_pick_unique Z pick ((law z).mp hit)⟩

theorem gh_instruction_bound (fn : Fn0_d R U F) (h : GhInstruction Z w e F x y) :
    M.mem y U ∨ Rd_value_d U y := by
  obtain ⟨_,_,_,_,i,A,B,C,_,_,aa,bb,cc,pick⟩ := h
  have au := (fn.bound_l aa).2
  rcases gh_pick_iff.mp pick with ⟨k,_,law⟩ | ⟨_,rfl⟩
  · exact .inr ⟨k,A,B,C,au,(fn.bound_l bb).2,(fn.bound_l cc).2,law⟩
  exact .inl au

theorem gh_expand_unique (a : GhExpand Z w R e F G) (b : GhExpand Z w R e F H) : G = H :=
  a.1.eq_of_pairMember_iff Z.1 b.1 (fun x y => (a.2 x y).trans (b.2 x y).symm)

include real ew in
theorem gh_expand_exists (fn : Fn0_d R U F) (step : Rd_step_d U V) :
    ∃ G, Fn0_d R V G ∧ GhExpand Z w R e F G := by
  obtainₛ (point) G,fg,read := ⟪x ∈ R ↦ y ∈ V | GhInstruction(w,e,F,x,y)⟫ using J
  case value =>
    intro x xr
    obtain ⟨y,h,unique⟩ := gh_instruction_total Z real ew fn (fn0_of_function_l K ((real.2 _).mp xr))
    exact ⟨y,(step y).mpr (gh_instruction_bound Z fn h),h,unique⟩
  exact ⟨G,fn0_of_function_l K fg,fg.1.1,read⟩

#print axioms gh_instruction_read
#print axioms gh_instruction_total
#print axioms gh_instruction_bound
#print axioms gh_expand_unique
#print axioms gh_expand_exists
end UltimateL.Intro.RankMarker
