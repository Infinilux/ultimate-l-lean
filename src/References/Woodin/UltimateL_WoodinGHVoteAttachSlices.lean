import UltimateL_WoodinGHVoteTagMap

/-! Any family of pointwise presented sets can occur as the slices
of a continuous map into a pointwise chart. Another tag retains
the old surjection onto all subsets of the word space. -/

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

variable {d : M.Domain}
set_predicate GhContainsWord / ghContainsWord_m (G d x) in M :=
  ⟪∃ B, rd_entry0_sat_l(x,B,G) ∧ d ∈ B⟫

set_predicate GhTaggedWord / ghTaggedWord_m (w R G W a b d y) in M using Z, J, Z.1 :=
  ⟪∃ x ∈ R, (GhSplit(w,y,a,x) ∧ rd_entry0_sat_l(d,x,W)) ∨
    (GhSplit(w,y,b,x) ∧ GhContainsWord(G,d,x))⟫

include real in
theorem gh_word_column_pointclass (chart : GhPointwiseChart Z w R θ P D G) (dd : M.mem d D) :
    GhPointclass Z w R θ (fun x => GhContainsWord (M := M) G d x) := by
  obtainₛ Y,read := ⟪x ∈ R | GhContainsWord(G,d,x)⟫
  refine ⟨Y,chart.2.2.2 d dd Y read,?_⟩
  exact fun x xf => (read x).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K xf)))

include real ad dc in
theorem gh_tagged_word_pointclass (th : Theta J R θ) (a b : M.Domain)
    (orig : GhPointclass Z w R θ (fun x => GhContainsWord (M := M) G d x))
    (extra : GhPointclass Z w R θ (fun x => Rd_entry_d d x W)) :
    GhPointclass Z w R θ (fun y => GhTaggedWord Z w R G W a b d y) := by
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  have top := gh_pc_true Z real ad dc th orig
  have left := gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top coord.1 a)
    (gh_pc_subst Z real ad dc th coord.2.1 extra)
  have right := gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top coord.1 b)
    (gh_pc_subst Z real ad dc th coord.2.1 orig)
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th left right)
  intro y yf
  have rr := (real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 y yf))
  constructor
  · rintro (⟨eq,hit⟩|⟨eq,hit⟩)
    · exact ⟨r y,rr,.inl ⟨eq ▸ spl y yf,hit⟩⟩
    exact ⟨r y,rr,.inr ⟨eq ▸ spl y yf,hit⟩⟩
  rintro ⟨x,_,⟨sp,h⟩|⟨sp,h⟩⟩
  · obtain ⟨eq,rfl⟩ := gh_split_eq Z real.1 (spl y yf) sp
    exact .inl ⟨eq,h⟩
  obtain ⟨eq,rfl⟩ := gh_split_eq Z real.1 (spl y yf) sp
  exact .inr ⟨eq,h⟩

include real ad dc in
set_option maxHeartbeats 2300000 in
theorem gh_attach_slices (th : Theta J R θ)
    (chart : GhPointwiseChart Z w R θ P D G)
    (extra : ∀ d, M.mem d D → GhPointclass Z w R θ (fun x => Rd_entry_d d x W)) :
    ∃ H f, GhPointwiseChart Z w R θ P D H ∧ Map (M := M) w R f ∧
      ∀ x y, M.mem x R → Rd_entry_d x y f → ∀ d, M.mem d D →
        (GhContainsWord (M := M) H d y ↔ Rd_entry_d d x W) := by
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  obtainₛ C,pow := ⟪𝒫(D)⟫
  obtainₛ (point) H,hf,read := ⟪y ∈ R ↦ A ∈ C |
    ∀ d, d ∈ A ↔ d ∈ D ∧ GhTaggedWord(w,R,G,W,a,b,d,y)⟫ using J
  case value =>
    intro y _
    obtainₛ A,law := ⟪d ∈ D | GhTaggedWord(w,R,G,W,a,b,d,y)⟫ using J
    exact ⟨A,(pow A).mpr (fun d da => ((law d).mp da).1),law,
      fun T h => Z.1.eq_of_same_members A T fun d => (law d).trans (h d).symm⟩
  have bit y (yr : M.mem y R) d (dd : M.mem d D) :
      GhContainsWord (M := M) H d y ↔ GhTaggedWord Z w R G W a b d y := by
    constructor
    · rintro ⟨A,ya,da⟩
      exact ((((read y A).mp ya).2 d).mp da).2
    intro hit
    obtain ⟨A,_,ya⟩ := hf.2.2 y yr
    exact ⟨A,ya,(((read y A).mp ya).2 d).mpr ⟨dd,hit⟩⟩
  obtain ⟨f,map,tag⟩ := gh_vote_tag_map Z real tags.ar
  refine ⟨H,f,⟨chart.1,hf.1,?_,?_⟩,map,?_⟩
  · intro A sub
    obtain ⟨x,xr,xa⟩ := chart.2.2.1 A sub
    obtain ⟨y,yr,sp⟩ := gh_split_pair Z real tags.br xr
    refine ⟨y,yr,(read _ _).mpr ⟨yr,?_⟩⟩
    intro d
    refine ⟨fun da => ⟨sub d da,x,xr,.inr ⟨sp,A,xa,da⟩⟩,?_⟩
    rintro ⟨_,t,_,⟨s,_⟩|⟨s,B,tb,db⟩⟩
    · exact (tags.ab (gh_split_eq Z real.1 s sp).1).elim
    obtain rfl := (gh_split_eq Z real.1 sp s).2
    exact chart.2.1.2 _ _ _ tb xa ▸ db
  · intro d dd Y col
    obtain ⟨T,pres,law⟩ := gh_tagged_word_pointclass Z real ad dc th a b
      (gh_word_column_pointclass Z real chart dd) (extra d dd)
    have tr : M.MemberSubset T R := by
      obtain ⟨_,_,_,_,_,_,readT⟩ := pres
      exact fun x xt => ((readT x).mp xt).1
    have eq : Y = T := by
      apply Z.1.eq_of_same_members
      intro y
      refine (col y).trans ⟨?_,?_⟩
      · rintro ⟨yr,hit⟩
        exact (law y (fn0_of_function_l K ((real.2 y).mp yr))).mpr ((bit y yr d dd).mp hit)
      intro yt
      have yr := tr y yt
      exact ⟨yr,(bit y yr d dd).mpr ((law y (fn0_of_function_l K ((real.2 y).mp yr))).mp yt)⟩
    exact eq.symm ▸ pres
  intro x y xr xy d dd
  have yr := (fn0_function_l K map.1).output_mem_of_pairMember xy
  have sp := tag x y xy
  refine (bit y yr d dd).trans ⟨?_,fun h => ⟨x,xr,.inl ⟨sp,h⟩⟩⟩
  rintro ⟨t,_,⟨s,h⟩|⟨s,_⟩⟩
  · exact (gh_split_eq Z real.1 s sp).2 ▸ h
  exact (tags.ab (gh_split_eq Z real.1 sp s).1).elim

#print axioms gh_word_column_pointclass
#print axioms gh_tagged_word_pointclass
#print axioms gh_attach_slices
end UltimateL.Intro.RankMarker
