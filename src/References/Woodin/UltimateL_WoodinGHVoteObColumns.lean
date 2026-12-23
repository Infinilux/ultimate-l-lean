import UltimateL_WoodinGHVoteObProjection

/-! A fixed parameter for the original column presentations suffices
for all continuous substitutions. It is paired once with the closed
graph of the substitution and the tuple of real parameters. -/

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

include real ad dc in
set_option maxHeartbeats 2500000 in
theorem gh_ob_slice {d : M.Domain} (th : Theta J R θ)
    (map : Map (M := M) w R f) (guard : ∀ x y, Fn0_d w w x → Fn0_d w w y →
      (GhClosedPair (M := M) w B x y ↔ Rd_entry_d x y f)) (ob : Ob_d a B)
    (col : ∀ A, GhChartColumn (M := M) R G d A → GhObPresented Z w R θ a A)
    (sl : GhWordSlice (M := M) R G f d Y) : GhObPresented Z w R θ a Y := by
  obtainₛ A,read := ⟪y ∈ R | ∃ C, rd_entry0_sat_l(y,C,G) ∧ d ∈ C⟫
  obtain ⟨P,pt,I,F,idx,of',pres,law⟩ := col A read
  obtain ⟨_,_,_,_,_,st,neg,on',_,_,_,_,_,first⟩ := gh_ob_flip Z real ad dc th pt idx pres of'
  obtain ⟨q,T,_,_,_,qt,pos,ot,_,_,_,_,sup,second⟩ := gh_ob_flip Z real ad dc th st idx neg on'
  have test y (yf : Fn0_d w w y) : GhAccept (M := M) w q T y ↔ M.mem y A :=
    (second y yf).1.trans ((not_congr (first y yf).1).trans (Classical.not_not.trans
      (((law y).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K yf)))).symm)))
  obtain ⟨_,_,rt,out,oo,miss⟩ := gh_ob_negative Z real ad dc th qt idx pos sup ot ob
  obtain ⟨p,W,_,_,_,lt,pr,ow,_,_,_,_,_,flip⟩ := gh_ob_flip Z real ad dc th rt idx out oo
  refine ⟨p,lt,I,W,idx,ow,pr,?_⟩
  intro x
  refine (sl x).trans (and_congr_right fun xr => ?_)
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  refine Iff.trans ?_ (((flip x xf).1.trans ((not_congr (miss x xf)).trans Classical.not_not)).symm)
  constructor
  · rintro ⟨y,C,xy,yc,dc'⟩
    have yr := (fn0_function_l K map.1).output_mem_of_pairMember xy
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    exact ⟨y,yf,(guard x y xf yf).mpr xy,(test y yf).mpr ((read y).mpr ⟨yr,C,yc,dc'⟩)⟩
  rintro ⟨y,yf,hit,yes⟩
  obtain ⟨_,C,yc,dc'⟩ := (read y).mp ((test y yf).mp yes)
  exact ⟨y,C,(guard x y xf yf).mp hit,yc,dc'⟩

def GhDefinableColumns (w R θ G a D : M.Domain) : Prop :=
  ∀ d, M.mem d D → ∀ A, GhChartColumn (M := M) R G d A →
    ∃ b, KPair_d M b a d ∧ GhObPresented Z w R θ b A

include real ad dc in
set_option maxHeartbeats 2800000 in
theorem gh_slice_choice_of_columns (th : Theta J R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)
    (minimum : ∀ T, Fseq_space_d J w w T → GhDegreeMinimum Z R T)
    (u : Maximal_d (ℳ := M) X U) (map : Map (M := M) w R f)
    (du : M.mem D U) (cols : GhDefinableColumns Z w R θ G a D)
    (qs : List GhRealQuery) : GhSliceChoice Z U R G f qs := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨B,guard⟩ := gh_map_pair Z real idx map
  rintro k p hp v vr ⟨L,lu,hit⟩
  obtain ⟨c,code⟩ := gh_query_code Z real v vr
  obtain ⟨r,ab⟩ := J.total a B
  obtain ⟨s,rc⟩ := J.total r c
  obtain ⟨C,cu,cl,cd⟩ := u.1.2.2.2 L D lu du
  obtain ⟨W,read⟩ := gh_slice_relation Z C R G f p v
  have choice : GhPartialSelector Z U C R W := by
    apply gh_select_local Z cu (fun _ h => h) (a := s)
    intro d dc'
    obtain ⟨Y,sl⟩ := gh_word_slice Z R G f d
    obtain ⟨t,pair⟩ := J.total s d
    obtain ⟨os,od⟩ := ob_pair_components_l Z t (ob_parameter_l Z t) pair
    obtain ⟨or',oc⟩ := ob_pair_components_l Z t os rc
    obtain ⟨oa,ob⟩ := ob_pair_components_l Z t or' ab
    have col : ∀ E, GhChartColumn (M := M) R G d E → GhObPresented Z w R θ t E := by
      intro E e
      obtain ⟨b,pb,P,pt,H,F,idx',of',pr,law⟩ := cols d (cd d dc') E e
      exact ⟨P,pt,H,F,idx',ob_trans_l Z (ob_pair_l Z t oa od pb) of',pr,law⟩
    have pres := gh_ob_slice Z real ad dc th map guard ob col sl
    obtain ⟨y,yr,yes,oy⟩ := gh_ob_query_hit Z real ad dc th sub seed all minimum pres p
      code oc (hit d Y (cl d dc') sl)
    refine ⟨y,yr,(read d y).mpr ⟨dc',yr,?_⟩,t,pair,oy⟩
    intro T st
    obtain rfl := gh_word_slice_unique Z sl st
    exact yes
  obtain ⟨V,h,vu,_,fn,sel⟩ := choice
  refine ⟨V,h,vu,fn,?_⟩
  intro d dv
  obtain ⟨y,dy,yr,wit⟩ := sel d dv
  exact ⟨y,dy,yr,((read d y).mp wit).2.2⟩

#print axioms gh_slice_choice_of_columns
#print axioms gh_ob_slice
end UltimateL.Intro.RankMarker
