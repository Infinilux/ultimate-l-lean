import UltimateL_WoodinGHConeSeedNorm

/-! A genuine obstruction for root failure. Unless one presented seed
simultaneously handles every κ-tree-coded decoder, *every* presented B is
strictly below *all sufficiently long cuts* (even cuts of other norms).
This is not a claim that the second alternative is impossible. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhAllTreeOriginalRoots (w R θ κ : M.Domain) : Prop :=
  ∃ B S, GhPresented Z w R θ B ∧ M.MemberSubset B R ∧ Seed (M:=M) B R S ∧
    ∀ {Q N T E x f g}, M.IsCartesianProduct J Q w κ → Fseq_space_d J w Q N →
    Tree_d (M:=M) N T → M.MemberSubset E R →
    (∀ y, M.mem y R → (Tp_projection_d J w w Q N T y ↔ M.mem y E)) →
    M.mem x R → Kc_index_d J w f g → ∀ (φ : Formula 1 2) (cl : φ.FreeClosed),
    Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) → GhNamedOriginalRoot Z R θ S x φ

def GhLongerCutStrict (w R B i : M.Domain) : Prop :=
  ∀ η F o Y, M.IsOrdinal η → M.IsSetFunctionFromTo J F R η → M.IsSetSurjectiveOnto J F R η →
    M.mem o η → M.mem i o → M.MemberSubset Y R →
    (∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
      (M.mem p Y ↔ GhCutLess (M:=M) η F o x y)) → WadgeStrict (D:=M) w R B Y

set_option maxHeartbeats 1800000 in
theorem gh_exit_root_or_strict_cuts {w R θ κ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ) :
    GhAllTreeOriginalRoots Z w R θ κ ∨
      M.IsWeaklyInaccessibleCardinal J w κ ∧ GhLocalNorm Z w R θ κ ∧
      ∀ B, GhPresented Z w R θ B → ∃ i, M.mem i κ ∧ GhLongerCutStrict Z w R B i := by
  by_cases h : GhAllTreeOriginalRoots Z w R θ κ
  · exact .inl h
  have inac := (gh_exit_inaccessible_or_all_original_roots Z real ad dc th ko earlier fail).resolve_right h
  obtain ⟨card,_,loc,_,_⟩ := gh_exit_package Z real ad dc th ko earlier fail
  refine .inr ⟨inac,loc,?_⟩
  intro B pres
  have br : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun p pb => ((law p).mp pb).1
  obtain ⟨S,t⟩ := seed_exists Z B R
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  apply Classical.byContradiction
  intro no
  apply h
  have ne : ∃ i, M.mem i κ := ⟨w,gh_exit_uncountable Z real ad dc th ko fail⟩
  obtain ⟨G,name,norm,onto⟩ := gh_cone_seed_norm Z real idx t ko ne (by
    intro i ik
    apply Classical.byContradiction
    intro absent
    refine no ⟨i,ik,fun η F o Y ord fn cover oi lt yr cut => ?_⟩
    exact gh_wadge_strict_of_not_reverse Z real idx (unary_wadge_semilinearity_of_ad Z real ad)
      br yr (fun red => absent ⟨η,F,o,Y,ord,fn,cover,oi,lt,red,cut⟩))
  refine ⟨B,S,pres,br,t,?_⟩
  intro Q N T E x f g prod fs tree er proj xr key φ cl pass
  exact gh_actual_tree_below_seed_norm_original_root Z real ad dc th br t xr key er
    card name norm onto prod fs tree proj φ cl pass

#print axioms gh_exit_root_or_strict_cuts
end UltimateL.Intro.RankMarker
