import UltimateL_WoodinGHConeExit
import UltimateL_WoodinGHShortCutFamily
import UltimateL_WoodinGHAlternativeOriginalGraph

/-! If a seed contains even one omitted real set, it captures all κ-tree
graphs (not just the graph used to find the omission). Consequently in the
remaining branch *all* real sets of *every* presented seed have presentations.
There one need not build a separate presentation of a replacement graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ κ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)

include real ad dc th ko earlier fail in
set_option maxHeartbeats 1700000 in
theorem gh_unpresented_seed_captures_exit {A S : M.Domain} (ar : M.MemberSubset A R)
    (t : Seed (M:=M) A R S) (miss : ¬ GhPresented Z w R θ A) :
    ∃ G, La_d S G ∧ M.IsSetFunctionFromTo J G R κ ∧ M.IsSetSurjectiveOnto J G R κ := by
  obtain ⟨_,_,⟨η,F,ord,le,fn,onto,each⟩,_,_⟩ := gh_exit_package Z real ad dc th ko earlier fail
  obtain ⟨_,ne,lim⟩ := gh_exit_limit Z real ad dc th ko earlier fail
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  apply gh_cone_seed_norm Z real idx t ko ne
  intro i ik
  obtain ⟨o,ok,io⟩ := lim i ik
  obtain ⟨Y,yp,cut⟩ := each o ok
  have yr : M.MemberSubset Y R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := yp
    exact fun p pb => ((law p).mp pb).1
  have strict := gh_wadge_strict_of_not_reverse Z real idx (unary_wadge_semilinearity_of_ad Z real ad)
    yr ar (fun r => miss (gh_presented_down Z real ad dc th idx yp r))
  exact ⟨η,F,o,Y,ord,fn,onto,le _ ok,io,
    (gh_signed_iff_either_reduces Z real idx yr).mpr (.inl strict.1),cut⟩

def GhPresentedSeedClosed (w R θ : M.Domain) : Prop :=
  ∀ B S, GhPresented Z w R θ B → Seed (M:=M) B R S →
    ∀ A, M.MemberSubset A R → La_d S A → GhPresented Z w R θ A

include real ad dc th ko earlier fail in
set_option maxHeartbeats 1600000 in
theorem gh_exit_roots_or_seed_closed :
    GhAllTreeOriginalRoots Z w R θ κ ∨ GhPresentedSeedClosed Z w R θ := by
  by_cases h : GhAllTreeOriginalRoots Z w R θ κ
  · exact .inl h
  refine .inr (fun B S pres t A ar named => ?_)
  apply Classical.byContradiction
  intro miss
  have br : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun p pb => ((law p).mp pb).1
  obtain ⟨V,v⟩ := seed_exists Z A R
  obtain ⟨G,name,norm,onto⟩ := gh_unpresented_seed_captures_exit Z real ad dc th ko earlier fail ar v miss
  obtain ⟨card,_⟩ := gh_exit_package Z real ad dc th ko earlier fail
  refine h ⟨B,S,pres,br,t,?_⟩
  intro Q N T E x f g prod fs tree er proj xr key φ cl pass
  exact gh_actual_tree_below_seed_norm_original_root Z real ad dc th br t xr key er
    card (gh_real_seed_monotone_param Z t named v name) norm onto prod fs tree proj φ cl pass

include real dc th in
theorem gh_decoder_of_named_root_in_closed_seed {B S x f g : M.Domain}
    (all : GhPresentedSeedClosed Z w R θ) (pres : GhPresented Z w R θ B)
    (t : Seed (M:=M) B R S) (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (root : GhNamedOriginalRoot Z R θ S x φ) :
    ∃ E, M.MemberSubset E R ∧ La_d S E ∧ GhPresented Z w R θ E ∧
      Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) := by
  have br : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun p pb => ((law p).mp pb).1
  obtain ⟨E,er,es,ok⟩ := (gh_named_original_root_iff_alternative_graph Z real dc th br t xr idx φ cl).mp root
  exact ⟨E,er,es,all B S pres t E er es,ok⟩

#print axioms gh_unpresented_seed_captures_exit
#print axioms gh_exit_roots_or_seed_closed
#print axioms gh_decoder_of_named_root_in_closed_seed
end UltimateL.Intro.RankMarker
