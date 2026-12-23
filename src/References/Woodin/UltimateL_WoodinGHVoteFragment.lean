import UltimateL_WoodinGHVoteOscillation

/-! One relatively constant cylinder on one slice in each large
family suffices for a query. The word may depend on the closed
set. This criterion requires neither a sequence of choices nor
any definability of presentations. -/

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

def GhFragmentedQuery (I X U R G f : M.Domain) : GhQueryCondition M :=
  fun p v => ∀ B C, M.mem B U → GhClosedPart (M := M) R I C →
    ∃ d Y, M.mem d B ∧ GhWordSlice (M := M) R G f d Y ∧ M.mem d X ∧
      ¬ GhSplitOn (M := M) I C (fun y => Rt_truth_d Y R p (Fin.cases y v))

include real in
theorem gh_unmixed_of_fragment (idx : Fseq_space_d J w w I)
    {k} (p : Rt_form_m (k+1)) (v : Fin k → M.Domain)
    (good : GhFragmentedQuery (M := M) I X U R G f p v) :
    GhUnmixedQuery (M := M) w X U R G f p v := by
  obtain ⟨H,tests⟩ := gh_cylinder_tests Z real.1 idx R
  rintro ⟨W,A,read,au,_,bad⟩
  obtain ⟨L,B,bu,_,_,_,mix⟩ := bad H H A au (fun _ h => h)
  obtain ⟨C,cl,split⟩ := gh_mixed_closed_part Z tests mix
  obtain ⟨d,Y,db,sl,dx,no⟩ := good B C bu cl
  apply no
  intro s si hit
  obtain ⟨⟨x,xc,sx,dx'⟩,y,yc,sy,dy⟩ := split d db s si hit
  refine ⟨⟨x,xc,sx,((read d x).mp dx').2.2 Y sl⟩,y,yc,sy,?_⟩
  intro yes
  refine dy ((read d y).mpr ⟨dx,cl.1 y yc,?_⟩)
  intro T st
  exact gh_word_slice_unique Z sl st ▸ yes

include real ad dc in
theorem gh_solution_of_fragments (th : Theta J R θ) (idx : Fseq_space_d J w w I)
    (chart : GhPointwiseChart Z w R θ P D G)
    (vote : GhActualVote (M := M) w R P G E X U f)
    {k} (p : Rt_form_m k) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (yes : Rt_truth_d E R p v)
    (ready : GhVoteReady (M := M) E R (GhFragmentedQuery I X U R G f) p v) :
    ∃ Y, GhPresented Z w R θ Y ∧ Rt_truth_d Y R p v := by
  obtain ⟨sp,_,_,cols⟩ := chart
  obtain ⟨⟨n,nw,xs⟩,u,cc,_,map,red⟩ := vote
  have ok : GhVoteReady (M := M) E R (GhBranchCheck w X E U R G f) p v :=
    gh_ready_of_false_queries (b := GhBranchCheck w X E U R G f)
      (fun q t _ check _ => gh_unmixed_of_fragment Z real idx q t check) p v ready
  obtain ⟨_,Y,_,_,pres,sol⟩ :=
    gh_solution_of_one_vote Z real ad dc th sp nw xs u cc map red cols p v vr yes ok
  exact ⟨Y,pres,sol⟩

/-- One and the same upper solution works for all the pointwise
charts in the obstruction. The non-cover alternative has actual
votes and each of them fails the branch test. -/
def GhFragmentBarrier : Prop :=
  ∃ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I E : M.Domain) (v : Fin 3 → M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R ∧ AD_d J₀ ∧ Dc_d J₀ w ∧ Theta J₀ R θ ∧
    M.MemberSubset A R ∧ Seed (M := M) A R S ∧ (∀ y, La_d S y) ∧
    Fseq_space_d J₀ w w I ∧ GhDegreeMinimum Z R I ∧
    (∀ i, M.mem (v i) R ∧ Od_d (v i)) ∧ M.MemberSubset E R ∧
    Rt_truth_d E R (ghTraceReal decode decode_closed) v ∧
    (∀ (φ : Formula 1 2) (cl : φ.FreeClosed) Y, Rt_truth_d Y R (ghTraceReal φ cl) v →
      ¬ GhPresented Z w R θ Y) ∧
    ∀ P D G, M.mem P θ → GhPointwiseChart Z w R θ P D G → ¬ GhMeasureCover Z w R P →
      (∃ X U f, GhActualVote (M := M) w R P G E X U f) ∧
      ∀ X U f, GhActualVote (M := M) w R P G E X U f →
        ¬ GhVoteReady (M := M) E R (GhFragmentedQuery I X U R G f)
          (ghTraceReal decode decode_closed) v

set_option maxHeartbeats 1700000 in
theorem gh_fragment_barrier (bad : GhVoteBarrier) : GhFragmentBarrier := by
  obtain ⟨M,Z,w,R,θ,real,ad,dc,th,⟨A,S,I,sub,seed,all,idx,mn⟩,⟨v,vr,⟨E,er,yes⟩,miss⟩,_⟩ := bad
  refine ⟨M,Z,w,R,θ,A,S,I,E,v,real,ad,dc,th,sub,seed,all,idx,mn,vr,er,yes,miss,?_⟩
  intro P D G pt chart no
  refine ⟨gh_pointwise_vote_exists Z real ad dc th pt no chart er,?_⟩
  intro X U f vote ready
  obtain ⟨Y,pres,sol⟩ := gh_solution_of_fragments Z real ad dc th idx chart vote
    (ghTraceReal decode decode_closed) v (fun i => (vr i).1) yes ready
  exact miss decode decode_closed Y sol pres

theorem gh_separation_of_no_fragment_barrier (no : ¬ GhFragmentBarrier) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_vote_barrier (fun bad => no (gh_fragment_barrier bad))

#print axioms gh_unmixed_of_fragment
#print axioms gh_solution_of_fragments
#print axioms gh_fragment_barrier
#print axioms gh_separation_of_no_fragment_barrier
end UltimateL.Intro.RankMarker
