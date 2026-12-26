import UltimateL_WoodinGHMarkedMap
import UltimateL_WoodinGHAnchorPresentation

/-! For each actual old source name, its adjacency to all targets
carrying the mandatory literal-real mark is either empty or precisely
one coordinate cylinder. No pointclass for the whole old graph is
assumed. In particular the source name need not itself be marked. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g D T : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (single : ∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y)
    (inside : M.MemberSubset R T)
    (mark : ∀ y b, M.mem y R → GhCodePair w f g y f b → Rd_entry_d b y D)

def GhLiteralTargetSection (w f g D T p y : M.Domain) : Prop :=
  ∃ b, GhCodePair w f g y f b ∧
    ∃ u v, Rd_entry_d p u D ∧ Rd_entry_d b v D ∧ M.mem u v ∧ M.mem v T

include real idx single inside mark in
theorem gh_literal_target_section_read {p u y : M.Domain} (old : Rd_entry_d p u D)
    (yr : M.mem y R) :
    GhLiteralTargetSection (M:=M) w f g D T p y ↔ M.mem u y := by
  constructor
  · rintro ⟨b,yb,v,h,pv,bh,vh,_⟩
    obtain rfl := single p v u pv old
    obtain rfl := single b h y bh (mark y b yr yb)
    exact vh
  · intro uy
    obtain ⟨b,yb⟩ := gh_codePair_exists Z real.1 idx
      (fn0_of_function_l K ((real.2 y).mp yr)) idx.fst
    exact ⟨b,yb,u,y,old,mark y b yr yb,uy,inside y yr⟩

/- Any nonempty row pins the *actual* value of its old source to an
ordered pair of internal naturals. The displayed rule is biconditional:
the same two digits decide positive as well as negative membership. -/
include real idx single inside mark in
theorem gh_literal_target_section_cases (p : M.Domain) :
    (∀ y, M.mem y R → ¬ GhLiteralTargetSection (M:=M) w f g D T p y) ∨
      ∃ i k u, M.mem i w ∧ M.mem k w ∧ KPair_d M u i k ∧ Rd_entry_d p u D ∧
        ∀ y, M.mem y R →
          (GhLiteralTargetSection (M:=M) w f g D T p y ↔ Rd_entry_d i k y) := by
  by_cases hit : ∃ y, M.mem y R ∧ GhLiteralTargetSection (M:=M) w f g D T p y
  · obtain ⟨y,yr,h⟩ := hit
    have saved := h
    obtain ⟨_,_,u,_,old,_,_,_⟩ := h
    have chase := @gh_literal_target_section_read _ Z w R f g D T real idx single inside mark
    have uy := (chase old yr).mp saved
    obtain ⟨i,k,pr⟩ := ((real.2 y).mp yr).1.1 u uy
    have iky : Rd_entry_d i k y := ⟨u,pr,uy⟩
    refine .inr ⟨i,k,u,((real.2 y).mp yr).input_mem_of_pairMember iky,
      ((real.2 y).mp yr).output_mem_of_pairMember iky,pr,old,?_⟩
    intro a ar
    refine (chase old ar).trans ⟨fun ua => ⟨u,pr,ua⟩,?_⟩
    rintro ⟨v,pair,va⟩
    exact (kpair_unique_l M Z.1 pair pr) ▸ va
  exact .inl (fun y yr yes => hit ⟨y,yr,yes⟩)

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
include real idx single inside mark ad dc th in
theorem gh_literal_target_section_both_signs (p : M.Domain) :
    GhPointclass Z w R θ (GhLiteralTargetSection (M:=M) w f g D T p) ∧
      GhPointclass Z w R θ (fun y => ¬ GhLiteralTargetSection (M:=M) w f g D T p y) := by
  have top := gh_pc_unconditional_top Z real ad dc th
  suffices pos : GhPointclass Z w R θ (GhLiteralTargetSection (M:=M) w f g D T p) from
    ⟨pos,gh_pc_not Z real ad dc th pos⟩
  rcases gh_literal_target_section_cases Z real idx single inside mark p with miss|⟨i,k,_,iw,_,_,_,read⟩
  · apply gh_pc_congr Z (gh_pc_not Z real ad dc th top)
    exact fun y yf => iff_of_false (fun bad => bad trivial) (miss y ((real.2 y).mpr (fn0_function_l K yf)))
  · have digit : GhPointclass Z w R θ (fun x => Rd_entry_d i k x) := by
      obtainₛ C,cell := ⟪y ∈ R | rd_entry0_sat_l(i,k,y)⟫
      apply gh_pc_closed Z real ad dc th top (A:=C)
      · exact fun y yf => (cell y).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K yf)))
      intro y yf lim
      obtain ⟨n,nw,carry⟩ := gh_named_digit Z real (gh_real_id Z real) yf iw
      obtain ⟨v,vf,near,val⟩ := lim n nw
      exact (carry v vf near k).mpr val
    apply gh_pc_congr Z digit
    exact fun y yf => (read y ((real.2 y).mpr (fn0_function_l K yf))).symm

#print axioms gh_literal_target_section_read
#print axioms gh_literal_target_section_cases
#print axioms gh_literal_target_section_both_signs
end UltimateL.Intro.RankMarker
