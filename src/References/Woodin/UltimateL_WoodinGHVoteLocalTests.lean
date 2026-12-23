import UltimateL_WoodinGHVoteBranch

/-! An ordinary test separating either side on an arbitrary
candidate domain suffices. Only one word in each large set is
needed. Then use the pointwise columns for the final slice. -/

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

/-- A test can isolate a nonempty part of either the answers or
the nonanswers relative to L. The list H need not be a basis. -/
def GhLocalTests (w X U R G f : M.Domain) : GhQueryCondition M :=
  fun p v => ∃ H, ∀ B L, M.mem B U → M.MemberSubset L R →
    (∀ d, M.mem d B → ∀ Y, GhWordSlice (M := M) R G f d Y →
      (∃ y, M.mem y L ∧ Rt_truth_d Y R p (Fin.cases y v)) ∧
      ∃ y, M.mem y L ∧ ¬ Rt_truth_d Y R p (Fin.cases y v)) →
    ∃ d Y i, M.mem d X ∧ M.mem d B ∧ GhWordSlice (M := M) R G f d Y ∧ M.mem i w ∧
      (∃ y, M.mem y L ∧ Rd_entry_d i y H) ∧
      ((∀ y, M.mem y L → Rd_entry_d i y H → Rt_truth_d Y R p (Fin.cases y v)) ∨
       (∀ y, M.mem y L → Rd_entry_d i y H → ¬ Rt_truth_d Y R p (Fin.cases y v)))

include Z in
theorem gh_unmixed_of_local_tests {k} (p : Rt_form_m (k+1)) (v : Fin k → M.Domain)
    (tests : GhLocalTests (M := M) w X U R G f p v) :
    GhUnmixedQuery (M := M) w X U R G f p v := by
  obtain ⟨H,law⟩ := tests
  rintro ⟨W,A,read,au,_,bad⟩
  obtain ⟨L,B,bu,_,_,_,lr,z,zl,mix⟩ := bad H H A au (fun _ h => h)
  have neg d Y y (dx : M.mem d X) (sl : GhWordSlice (M := M) R G f d Y)
      (yl : M.mem y L) (no : ¬ Rd_entry_d d y W) : ¬ Rt_truth_d Y R p (Fin.cases y v) := by
    intro yes
    refine no ((read d y).mpr ⟨dx,lr y yl,?_⟩)
    intro T st
    exact gh_word_slice_unique Z sl st ▸ yes
  obtain ⟨d,Y,i,dx,db,sl,iw,hit,side⟩ := law B L bu lr (by
    intro d db Y sl
    obtain ⟨⟨y,dy⟩,inside,dz,_⟩ := mix d db
    obtain ⟨dx,_,h⟩ := (read d y).mp dy
    exact ⟨⟨y,inside y dy,h Y sl⟩,z,zl,neg d Y z dx sl zl dz⟩)
  obtain ⟨⟨y,yl,iy,dy⟩,t,tl,it,dt⟩ := (mix d db).2.2.2 i iw hit
  rcases side with pos|no
  · exact neg d Y t dx sl tl dt (pos t tl it)
  exact no y yl iy (((read d y).mp dy).2.2 Y sl)

def GhPointwiseChart (w R θ P D G : M.Domain) : Prop :=
  Fseq_space_d J w P D ∧ M.IsSetFunction J G ∧
    (∀ A, M.MemberSubset A D → ∃ y, M.mem y R ∧ Rd_entry_d y A G) ∧
    (∀ d, M.mem d D → ∀ Y, GhChartColumn (M := M) R G d Y → GhPresented Z w R θ Y)

def GhActualVote (w R P G E X U f : M.Domain) : Prop :=
  (∃ n, M.mem n w ∧ Rq_words_d n P X) ∧ Maximal_d (ℳ := M) X U ∧
    FilterZF.Cc_d w X U ∧ Od_d U ∧ Map (M := M) w R f ∧
    ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
      (M.mem x E ↔ GhVote (M := M) G y U)

include real ad dc in
theorem gh_pointwise_vote_exists (th : Theta J R θ) (pt : M.mem P θ)
    (no : ¬ GhMeasureCover Z w R P) (chart : GhPointwiseChart Z w R θ P D G)
    (er : M.MemberSubset E R) : ∃ X U f, GhActualVote (M := M) w R P G E X U f := by
  obtain ⟨sp,fn,onto,_⟩ := chart
  obtain ⟨n,U,f,nw,⟨X,xs,u,cc⟩,od,map,red⟩ :=
    gh_od_vote_reduction Z real ad dc fn onto sp th pt no er
  exact ⟨X,U,f,⟨n,nw,xs⟩,u,cc,od,map,red⟩

include real ad dc in
theorem gh_solution_of_local_tests (th : Theta J R θ)
    (chart : GhPointwiseChart Z w R θ P D G)
    (vote : GhActualVote (M := M) w R P G E X U f)
    {k} (p : Rt_form_m k) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (yes : Rt_truth_d E R p v)
    (ready : GhVoteReady (M := M) E R (GhLocalTests w X U R G f) p v) :
    ∃ Y, GhPresented Z w R θ Y ∧ Rt_truth_d Y R p v := by
  obtain ⟨sp,_,_,cols⟩ := chart
  obtain ⟨⟨n,nw,xs⟩,u,cc,_,map,red⟩ := vote
  have ok : GhVoteReady (M := M) E R (GhBranchCheck w X E U R G f) p v :=
    gh_ready_of_false_queries (b := GhBranchCheck w X E U R G f)
      (fun q t _ check _ => gh_unmixed_of_local_tests Z q t check)
      p v ready
  obtain ⟨_,Y,_,_,pres,sol⟩ :=
    gh_solution_of_one_vote Z real ad dc th sp nw xs u cc map red cols p v vr yes ok
  exact ⟨Y,pres,sol⟩

#print axioms gh_unmixed_of_local_tests
#print axioms gh_pointwise_vote_exists
#print axioms gh_solution_of_local_tests
end UltimateL.Intro.RankMarker
