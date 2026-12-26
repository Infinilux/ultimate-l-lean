import UltimateL_WoodinGHVoteEdgeColumns

/-! Above a fixed bound, the existence of a pointwise chart yields
another pointwise chart where a particular actual vote fails even
the query asking whether the input set is nonempty. This concerns
arbitrary votes, not the existence of a good vote for a decoder. -/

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

variable {I κ o m : M.Domain}

include real ad dc in
set_option maxHeartbeats 2200000 in
theorem gh_edge_empty_vote (th : Theta J R θ) (pt : M.mem P θ)
    (chart : GhPointwiseChart Z w R θ P D G)
    (edge : GhEdgeMeasure (M := M) w P n X U o m)
    (empty : ∀ x, ¬ M.mem x E) :
    ∃ H f, GhPointwiseChart Z w R θ P D H ∧ GhActualVote (M := M) w R P H E X U f ∧
      GhSliceLarge (M := M) U R H f (fun Y => ∃ x, M.mem x R ∧ M.mem x Y) := by
  obtain ⟨F,inj⟩ := gh_letters_into_words Z real.1 chart.1
  obtainₛ V,un := ⟪D ∪ R⟫
  obtainₛ W,_rel,read := ⟪d,x ∈ V | d ∈ X ∧ GhEdgeBit(o,m,F,G,d,x)⟫ using J
  have rows d (dd : M.mem d D) : GhPointclass Z w R θ (fun x => Rd_entry_d d x W) := by
    apply gh_pc_congr Z (gh_edge_columns Z real ad dc chart edge inj th dd)
    intro x xf
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    exact ⟨fun h => (read _ _).mpr ⟨(un d).mpr (.inl dd),(un x).mpr (.inr xr),h⟩,
      fun h => ((read _ _).mp h).2.2⟩
  obtain ⟨H,f,new,map,law⟩ := gh_attach_slices Z real ad dc th chart rows
  obtain ⟨A,au,active⟩ := gh_edge_inhabited Z chart edge inj
  have ⟨nw,xs,u,cc,_⟩ := edge
  have xd := gh_words_inside Z chart.1 nw xs
  refine ⟨H,f,new,⟨⟨n,nw,xs⟩,u,cc,gh_kunen_words Z real th pt nw xs ad dc u cc,map,?_⟩,
    A,au,?_⟩
  · intro x xr y _ xy
    apply iff_of_false (empty x)
    rintro ⟨B,bu,hit⟩
    apply gh_edge_no_common Z edge
      G x inj.1.1 bu
    intro d db
    have dd := xd d (u.1.1 B bu d db)
    exact ((read d x).mp ((law x y xr xy d dd).mp (hit d db))).2.2.2
  intro d Y da sl
  obtain ⟨x,xr,h⟩ := active d da
  obtain ⟨y,_,xy⟩ := map.1.2.1 x xr
  have dx := u.1.1 A au d da
  have dd := xd d dx
  obtain ⟨B,yb,db⟩ := (law x y xr xy d dd).mpr ((read _ _).mpr
    ⟨(un d).mpr (.inl dd),(un x).mpr (.inr xr),dx,h⟩)
  exact ⟨x,xr,(sl x).mpr ⟨xr,y,B,xy,yb,db⟩⟩

include real ad dc in
set_option maxHeartbeats 2000000 in
theorem gh_pointwise_vote_obstruction (th : Theta J R θ)
    (idx : Fseq_space_d J w w I) :
    ∃ κ, M.mem κ θ ∧ ∀ P D G, M.mem P θ → M.MemberSubset κ P →
      GhPointwiseChart Z w R θ P D G →
      ∃ E H X U f, (∀ x, ¬ M.mem x E) ∧ GhPointwiseChart Z w R θ P D H ∧
        GhActualVote (M := M) w R P H E X U f ∧
        GhSliceLarge (M := M) U R H f (fun Y => ∃ x, M.mem x R ∧ M.mem x Y) ∧
        ¬ GhVoteReady (M := M) E R (GhFragmentedQuery I X U R H f)
          (.neg (.existsR (.holds 0))) Fin.elim0 := by
  obtain ⟨p,pt⟩ := th.2.1.1
  obtain ⟨q,_,_,wq,qt,_⟩ := gh_reflecting_ranks Z real th pt p
  obtain ⟨κ,wk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th w (th.1.transitive q qt w wq)
  refine ⟨κ,kt,?_⟩
  intro P D G small le chart
  obtain ⟨n,X,U,o,m,edge⟩ := gh_edge_measure Z real.1 wk reg weak le
  obtain ⟨E,empty,_⟩ := real.1.1.1
  obtain ⟨H,f,new,vote,large⟩ := gh_edge_empty_vote Z real ad dc th small chart edge empty
  refine ⟨E,H,X,U,f,empty,new,vote,large,?_⟩
  intro ready
  have ok : GhVoteReady (M := M) E R (GhFixedAnswer U R H f)
      (.neg (.existsR (.holds 0))) Fin.elim0 :=
    gh_ready_of_false_queries (fun p t _ check => gh_fixed_of_unmixed Z real dc
      edge.2.2.1 edge.2.2.2.1 p t (gh_unmixed_of_fragment Z real idx p t check)) _ _ ready
  obtain ⟨_,u,_,_,map,red⟩ := vote
  have neg := (gh_vote_of_ready Z u map red _ _ (fun i => i.elim0) ok).mp
    (fun ⟨x,_,h⟩ => empty x h)
  obtain ⟨_,_,_,_,no,yes⟩ := gh_slice_witness Z u ((gh_slice_and u).mpr ⟨neg,large⟩)
  exact no yes

#print axioms gh_edge_empty_vote
#print axioms gh_pointwise_vote_obstruction
end UltimateL.Intro.RankMarker
