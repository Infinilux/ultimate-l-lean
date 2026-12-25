import UltimateL_Woodin44SourceRowLabels
import UltimateL_WoodinRankProfileRealized

/-! Once the original negative sections are ranked, the complete
row-compressed ordinary tree is built with the actual collapse
ordinal, not a postulated bound or a reindexing of a target tree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal Pmax
open UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Concrete native provenance of the candidate alphabet: a table of
all negative-section ranks, its table of source-node evaluation rows,
the genuine real coordinates of the source words, and exactly the
ordinal collapse of the realized row orders. The ordinal values of
the section ranks are not coordinates of the new tree. -/
def GhActualProfileWidth (w Q T R B j α : M.Domain) : Prop :=
  ∃ Y V P Rows Tbl S Col, Cm_d R B Y ∧ M.IsSetFunctionFromTo J P Y V ∧
    (∀ y G, Rd_entry_d y G P ↔ M.mem y Y ∧ SectionHeight Z w Q T y G) ∧
    M.IsSetFunctionFromTo J Tbl T Rows ∧
    (∀ h L, Rd_entry_d h L Tbl ↔ M.mem h T ∧ ProfileRow Z Y P h L) ∧
    M.IsSetFunctionFromTo J Col T S ∧
    (∀ h s, Rd_entry_d h s Col ↔ M.mem h T ∧ RealPrefix Z w Q h s) ∧
    ActualRowOrdinal Z T j Col Tbl α

theorem gh_actual_profile_tree_from_rankability {w κ Q H T R B j γ : M.Domain}
    (real : Baire_d J w R)
    (oldPair : M.IsCartesianProduct J Q w κ) (space : Fseq_space_d J w Q H)
    (tree : Tree_d H T) (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B))
    (ord : M.IsOrdinal γ) (code : M.IsSetInjectionFromTo J j H γ)
    (rankable : ∀ y, M.mem y R → ¬ M.mem y B →
      ∃ C β H', Mh_section_d w Q T y C ∧ Cg_rank_d w Q C β H') :
    ∃ α Q' H' T', M.IsOrdinal α ∧ GhActualProfileWidth Z w Q T R B j α ∧
      M.IsCartesianProduct J Q' w α ∧ Fseq_space_d J w Q' H' ∧ Tree_d H' T' ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q' H' T' x ↔ M.mem x B) := by
  obtain ⟨Y,neg⟩ := cm_exists_l K R B
  obtain ⟨V,P,pf,ht⟩ := section_height_table Z real.1 space tree (Y:=Y)
    (fun y hy => rankable y ((neg y).mp hy).1 ((neg y).mp hy).2)
  have height y G (yG : Rd_entry_d y G P) := ((ht y G).mp yG).2
  obtain ⟨Rows,Tbl,tbl,_,rt⟩ := source_node_profiles Z pf height
  obtain ⟨S,Col,α,Lab,col,ct,oa,wid,lab,_,same⟩ :=
    label_real_prefix_rows Z oldPair space tree.1 ord code tbl
  obtain ⟨C,η,F,ff,law⟩ := gh_rank_profile_source_tables Z real neg space tree col
    (fun p s pt pr => (ct p s).mpr ⟨pt,pr⟩) lab tbl pf height
    (fun p r d => ((rt p r).mp d).2)
    (fun p q s a u v ps qs pa qa pu qv => (same p q a a u v s ps qs pa qa pu qv).mp rfl)
  obtain ⟨Q',H',T',p,f,t,e⟩ := gh_rank_profile_tree_from_source Z real oldPair space
    (fun x xr xb => (old x (fn0_of_function_l K ((real.2 x).mp xr))).mpr xb) lab ff law
  exact ⟨α,Q',H',T',oa,⟨Y,V,P,Rows,Tbl,S,Col,neg,pf,ht,tbl,rt,col,ct,wid⟩,p,f,t,e⟩

#print axioms gh_actual_profile_tree_from_rankability
end UltimateL.Intro.RankMarker
