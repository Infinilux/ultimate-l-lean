import UltimateL_WoodinGHEchoMap

/-! Small images and the hereditary size of the factor map. -/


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

include Z in
theorem gh_echo_range (inj : M.IsSetInjectionFromTo J j B T)
    (small : M.CardinalLessOrEqual J B w) :
    ∃ S, M.MemberSubset S T ∧ M.CardinalLessOrEqual J S w ∧
      ∀ x y, Rd_entry_d x y j → M.mem y S := by
  obtainₛ S,read := ⟪y ∈ T | ∃ x, rd_entry0_sat_l(x,y,j)⟫
  obtainₛ (point) f,fn,law := ⟪y ∈ S ↦ x ∈ B | rd_entry0_sat_l(x,y,j)⟫ using J
  case unique => exact fun y _ x z xy zy => inj.2 x z y xy zy
  case bound => exact fun _ _ _ xy => inj.1.input_mem_of_pairMember xy
  have fi : M.IsSetInjectionFromTo J f S B :=
    ⟨fn,fun x y z xz yz => inj.1.1.2 z x y ((law x z).mp xz).2 ((law y z).mp yz).2⟩
  obtain ⟨g,gi⟩ := small
  exact ⟨S,fun y ys => ((read y).mp ys).1,ZF.exists_compositionInjection Z J fi gi,
    fun x y xy => (read y).mpr ⟨inj.1.output_mem_of_pairMember xy,x,xy⟩⟩

include Z hw in
theorem gh_echo_graph (tc : M.TransitiveSet C) (small : M.CardinalLessOrEqual J C w)
    (bc : M.MemberSubset B C) (fn : M.IsSetFunctionFromTo J f B C) :
    Kh_counted_d w f := by
  obtain ⟨V,tv,sv,_,cp⟩ := countable_pair_enclosure Z hw tc small
  apply gh_counted_subset Z hw tv sv
  intro p pf
  obtain ⟨x,xb,y,yc,kp⟩ := (fn0_of_function_l K fn).1 p pf
  exact cp p x y (bc x xb) yc kp

include Z in
theorem gh_echo_elem_inj (e : GhEchoElem Z w X Y j) : M.IsSetInjectionFromTo J j X Y := by
  obtain ⟨_,_,_,_,_,_,emb⟩ := e
  exact emb.1

theorem gh_echo_factor (b : GhEchoElem Z w B T j) (c : GhEchoElem Z w C T k)
    (fn : M.IsSetFunctionFromTo J f B C)
    (comm : ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z k → Rd_entry_d x z j) :
    GhEchoElem Z w B C f := by
  obtain ⟨u,R,v,S,mb,mt,h⟩ := b
  obtain ⟨x,P,y,Q,mc,mv,t⟩ := c
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 mt mv
  exact ⟨u,R,x,P,mb,mc,smap_factor_l J Z h t fn comm⟩

#print axioms gh_echo_range
#print axioms gh_echo_graph
#print axioms gh_echo_elem_inj
#print axioms gh_echo_factor
end UltimateL.Intro.RankMarker
