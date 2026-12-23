import UltimateL_WoodinGHPrincipalPoint

/-! If a single ordinary κ-tree solution exists and the point still
fails at all presented seeds, then the exact cut at this point is
the first omitted signed degree, not a higher degree. Throughout the
cone outside the cut the internal surjection onto κ exists. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhSeedNormAt (R S κ : M.Domain) : Prop :=
  ∃ H, La_d S H ∧ M.IsSetFunctionFromTo J H R κ ∧ M.IsSetSurjectiveOnto J H R κ

set_option maxHeartbeats 1500000 in
theorem gh_exit_classifier {w R θ κ x A U I f g E : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (principal : GhPrincipalPoint Z R θ I x A U)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)
    (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (er : M.MemberSubset E R) (tree : GhOrdinaryProjection Z w κ E)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))
    (miss : ¬ GhPresented Z w R θ A) :
    GhPresentedSeedClosed Z w R θ ∧ M.IsWeaklyInaccessibleCardinal J w κ ∧
      ∀ B S, M.MemberSubset B R → Seed (M:=M) B R S →
      (GhPresented Z w R θ B ↔ WadgeStrict (D:=M) w R B A) ∧
      (¬ GhPresented Z w R θ B ↔ GhSeedNormAt Z R S κ) ∧
      (GhSeedNormAt Z R S κ ↔ GhNamedOriginalRoot Z R θ S x φ) ∧
      (GhNamedOriginalRoot Z R θ S x φ ↔ La_d S A) ∧
      (La_d S A ↔ ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M:=relativeModel Z S) y) := by
  obtain ⟨Q,N,T,prod,fs,tree,proj⟩ := tree
  have test y (yr : M.mem y R) := proj y (fn0_of_function_l K ((real.2 y).mp yr))
  have no : ¬ GhAllTreeOriginalRoots Z w R θ κ := by
    rintro ⟨B,S,p,br,s,all⟩
    exact miss ((gh_principal_presented_iff_good_seed Z real ad dc th finite principal).mpr
      ⟨B,S,p,br,s,φ,cl,all prod fs tree er test xr idx φ cl yes⟩)
  have closed := (gh_exit_roots_or_seed_closed Z real ad dc th ko earlier fail).resolve_left no
  have inac := (gh_exit_root_or_strict_cuts Z real ad dc th ko earlier fail).resolve_left no
  obtain ⟨card,_⟩ := gh_exit_package Z real ad dc th ko earlier fail
  refine ⟨closed,inac.1,fun B S br s => ?_⟩
  obtain ⟨_,signed,names,od⟩ := principal.2.2.2 B S br s
  have toNorm := fun (b : ¬ GhPresented Z w R θ B) =>
    gh_unpresented_seed_captures_exit Z real ad dc th ko earlier fail br s b
  have toRoot : GhSeedNormAt Z R S κ → GhNamedOriginalRoot Z R θ S x φ := by
    rintro ⟨G,name,norm,onto⟩
    exact gh_actual_tree_below_seed_norm_original_root Z real ad dc th br s xr idx er
      card name norm onto prod fs tree test φ cl yes
  have toA := fun (r : GhNamedOriginalRoot Z R θ S x φ) => names.mpr ⟨φ,cl,r⟩
  have toMiss := fun (a : La_d S A) (p : GhPresented Z w R θ B) =>
    miss (gh_presented_down Z real ad dc th finite p (signed.mpr a))
  refine ⟨⟨fun p => gh_wadge_strict_of_not_reverse Z real finite (unary_wadge_semilinearity_of_ad Z real ad)
    br principal.1 (fun r => toMiss (signed.mp r) p),?_⟩,
    ⟨toNorm,fun h => toMiss (toA (toRoot h))⟩,
    ⟨toRoot,fun h => toNorm (toMiss (toA h))⟩,
    ⟨toA,fun h => toRoot (toNorm (toMiss h))⟩,od⟩
  intro strict
  exact Classical.byContradiction fun b =>
    gh_not_reverse_of_wadge_strict Z real finite principal.1 strict (signed.mpr (toA (toRoot (toNorm b))))

#print axioms gh_exit_classifier
end UltimateL.Intro.RankMarker
