import UltimateL_WoodinGHVoteEdgeMeasure

/-! A continuous injection into a tagged part of the chart. The
first coordinate is fixed and the second copies the input. -/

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

include real in
theorem gh_vote_tag_map (ar : M.mem a R) :
    ∃ f, Map (M := M) w R f ∧ ∀ x y, Rd_entry_d x y f → GhSplit Z w y a x := by
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  have left {i j r t} (ij : Rd_entry_d i j L) (h : Re_d J L r t) z :
      Rd_entry_d j z r ↔ Rd_entry_d i z t := by
    constructor
    · exact fun jz => (h.2 _ _).mpr ⟨j,ij,jz⟩
    intro iz
    obtain ⟨k,ik,kz⟩ := (h.2 i z).mp iz
    exact clock.turns.left.1.1.2 _ _ _ ik ij ▸ kz
  have right {i j r t} (ij : Rd_entry_d i j H) (h : Re_d J H r t) z :
      Rd_entry_d j z r ↔ Rd_entry_d i z t := by
    constructor
    · exact fun jz => (h.2 _ _).mpr ⟨j,ij,jz⟩
    intro iz
    obtain ⟨k,ik,kz⟩ := (h.2 i z).mp iz
    exact clock.turns.right.1.1.2 _ _ _ ik ij ▸ kz
  obtainₛ (point) f,ff,read := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ Re_d(L,y,a) ∧ Re_d(H,y,x)⟫ using J
  case total =>
    intro x xr
    obtain ⟨y,yf,l,r⟩ := clock.turns.join ((real.2 a).mp ar) ((real.2 x).mp xr)
    exact ⟨y,(real.2 y).mpr yf,l,r⟩
  case unique =>
    rintro x _ y v ⟨yr,l,r⟩ ⟨vr,l',r'⟩
    have yf := (real.2 y).mp yr
    apply (fn0_of_function_l K yf).ext_l Z.1 (fn0_of_function_l K ((real.2 v).mp vr))
    intro j jw
    obtain ⟨z,_,jz⟩ := yf.2.2 j jw
    refine ⟨z,jz,?_⟩
    obtain ⟨i,_,ij|ij⟩ := clock.turns.cover j jw
    · exact (left ij l' z).mpr ((left ij l z).mp jz)
    exact (right ij r' z).mpr ((right ij r z).mp jz)
  refine ⟨f,⟨fn0_of_function_l K ff,?_⟩,?_⟩
  · intro x _ y _ xy j jw
    obtain ⟨_,_,l,r⟩ := (read x y).mp xy
    refine ⟨j,jw,?_⟩
    intro u _ v _ uv near z jz
    obtain ⟨_,_,l',r'⟩ := (read u v).mp uv
    obtain ⟨i,_,ij|ij⟩ := clock.turns.cover j jw
    · exact (left ij l' z).mpr ((left ij l z).mp jz)
    exact (right ij r' z).mpr (near i (clock.turns.lowH _ _ ij) z ((right ij r z).mp jz))
  intro x y xy
  exact ⟨L,H,⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,
    ((read x y).mp xy).2.2⟩

#print axioms gh_vote_tag_map
end UltimateL.Intro.RankMarker
