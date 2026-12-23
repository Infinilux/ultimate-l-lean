import UltimateL_WoodinGHVoteChain

/-! Downward preservation for the no-chain component. In a union vote
every slice which is a partial union is a subset of the centre. Neither
a choice of counterexample chains nor an ultrafilter argument is
needed for such a slice. This does not assert the union decomposition. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R E Y P Q f g U G h : M.Domain}

theorem gh_no_chain_of_subgraph (no : GhNoRealChain (M := M) w f g R P)
    (sub : ∀ a b, M.mem a R → M.mem b R → Rd_entry_d a b Q → Rd_entry_d a b P) :
    GhNoRealChain (M := M) w f g R Q :=
  fun c cr desc => no c cr (fun i j a b iw jw ar br suc ia jb =>
    sub b a br ar (desc i j a b iw jw ar br suc ia jb))

theorem gh_no_chain_of_subcolumn (ys : M.MemberSubset Y E)
    (pe : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ z, GhCodePair w f g a b z ∧ M.mem z E)
    (qy : ∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
      ∃ z, GhCodePair w f g a b z ∧ M.mem z Y)
    (no : GhNoRealChain (M := M) w f g R P) : GhNoRealChain (M := M) w f g R Q :=
  gh_no_chain_of_subgraph no fun a b ar br ab => by
    obtain ⟨_,_,z,pair,zy⟩ := (qy a b).mp ab
    exact (pe a b).mpr ⟨ar,br,z,pair,ys z zy⟩

theorem gh_real_no_chain_of_subcolumn (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (er : M.MemberSubset E R) (ys : M.MemberSubset Y E)
    (no : Rt_truth_d E R gh_real_no_chain_t (fun i => [f,g].get i)) :
    Rt_truth_d Y R gh_real_no_chain_t (fun i => [f,g].get i) := by
  obtain ⟨P,_,pe⟩ := hc_name_edges Z (R := R) (ω := w) (f := f) (g := g) (E := E)
  obtain ⟨Q,_,qy⟩ := hc_name_edges Z (R := R) (ω := w) (f := f) (g := g) (E := Y)
  refine (gh_real_no_chain_truth Z real idx (fun z zy => er z (ys z zy)) qy).mpr ?_
  exact gh_no_chain_of_subcolumn ys pe qy ((gh_real_no_chain_truth Z real idx er pe).mp no)

theorem gh_vote_no_chain_of_subcolumns (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (er : M.MemberSubset E R) (no : Rt_truth_d E R gh_real_no_chain_t (fun i => [f,g].get i))
    (sub : GhSliceLarge (M := M) U R G h (fun Y => M.MemberSubset Y E)) :
    GhSliceLarge (M := M) U R G h (fun Y => Rt_truth_d Y R gh_real_no_chain_t
        (fun i => [f,g].get i)) :=
  gh_slice_mono sub fun _ ys => gh_real_no_chain_of_subcolumn Z real idx er ys no

#print axioms gh_no_chain_of_subgraph
#print axioms gh_no_chain_of_subcolumn
#print axioms gh_real_no_chain_of_subcolumn
#print axioms gh_vote_no_chain_of_subcolumns
end UltimateL.Intro.RankMarker
