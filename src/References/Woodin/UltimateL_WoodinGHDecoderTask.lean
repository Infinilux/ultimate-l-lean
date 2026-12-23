import UltimateL_WoodinGHVoteFragment
import UltimateL_WoodinGHVoteChartedBoundary

/-! A single outstanding input for the decoder route to the
strict inclusion used in §§3.8–3.9. The three named propositions
below are goals or sufficient inputs, not assumed axioms.
The two routes to a witness are alternatives. -/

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

/-- The direct local goal. The new solution need not equal E.
Even the formula of the decoder may be changed. -/
def GhDecoderWitness (w R θ : M.Domain) (v : Fin 3 → M.Domain) : Prop :=
  ∃ (φ : Formula 1 2) (cl : φ.FreeClosed) (Y : M.Domain),
    Rt_truth_d Y R (ghTraceReal φ cl) v ∧ GhPresented Z w R θ Y

/-- The slice route. Only one chart and one actual vote are needed. -/
def GhDecoderVote (w R θ I E : M.Domain) (v : Fin 3 → M.Domain) : Prop :=
  ∃ P D G X U f, M.mem P θ ∧ GhPointwiseChart Z w R θ P D G ∧
    GhActualVote (M := M) w R P G E X U f ∧
    GhVoteReady (M := M) E R (GhFragmentedQuery I X U R G f)
      (ghTraceReal decode decode_closed) v

/-- The covered route. A measure cover alone does not supply a
projection tree. The projected solution may differ from E. -/
def GhDecoderTree (w R θ : M.Domain) (v : Fin 3 → M.Domain) : Prop :=
  ∃ P Y, M.mem P θ ∧ GhMeasureCover Z w R P ∧ M.MemberSubset Y R ∧
    GhOrdinaryProjection Z w P Y ∧ Rt_truth_d Y R (ghTraceReal decode decode_closed) v

include real ad dc in
theorem gh_decoder_of_vote_or_tree (th : Theta J R θ) (idx : Fseq_space_d J w w I)
    (v : Fin 3 → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (yes : Rt_truth_d E R (ghTraceReal decode decode_closed) v)
    (route : GhDecoderVote Z w R θ I E v ∨ GhDecoderTree Z w R θ v) :
    GhDecoderWitness Z w R θ v := by
  rcases route with ⟨_,_,_,_,_,_,_,chart,vote,ready⟩|⟨P,Y,pt,cov,yr,proj,sol⟩
  · obtain ⟨Y,pres,sol⟩ := gh_solution_of_fragments Z real ad dc th idx chart vote
      (ghTraceReal decode decode_closed) v vr yes ready
    exact ⟨decode,decode_closed,Y,sol,pres⟩
  obtain ⟨_,_,_,pair,space,tree,test⟩ := proj
  exact ⟨decode,decode_closed,Y,sol,gh_wilson_tree Z dc real ad th pt pair space cov yr tree test⟩

/-- Open sufficient statement. A proof may bypass both specific
constructions above by giving the local witness directly. -/
def GhDecoderTask : Prop :=
  ∀ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I E : M.Domain)
    (v : Fin 3 → M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R → AD_d J₀ → Dc_d J₀ w → Theta J₀ R θ →
    M.MemberSubset A R → Seed (M := M) A R S → (∀ y, La_d S y) →
    Fseq_space_d J₀ w w I → GhDegreeMinimum Z R I →
    (∀ i, M.mem (v i) R ∧ Od_d (v i)) → M.MemberSubset E R →
    Rt_truth_d E R (ghTraceReal decode decode_closed) v →
      GhDecoderWitness Z w R θ v

theorem gh_separation_of_decoder_task (task : GhDecoderTask) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_vote_barrier
  rintro ⟨M,Z,w,R,θ,hr,had,hd,th,⟨A,S,I,sub,seed,all,idx,mn⟩,
    ⟨v,vr,⟨E,er,yes⟩,miss⟩,_⟩
  obtain ⟨φ,cl,Y,pass,pres⟩ :=
    task M Z w R θ A S I E v hr had hd th sub seed all idx mn vr er yes
  exact miss φ cl Y pass pres

#print axioms gh_decoder_of_vote_or_tree
#print axioms gh_separation_of_decoder_task
end UltimateL.Intro.RankMarker
