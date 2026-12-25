import UltimateL_WoodinHCChartMatrixTree
import UltimateL_WoodinSteelTagConstruction
import UltimateL_SteelForcingLift
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

/-! The internal tree for the conjunction of the projections in a tail.
The input is an actual sequence of row codes, not an external family indexed
by standard naturals. No definability or choice of those codes is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The finite initial rows are repetitions of row k. -/
set_predicate GhTailFamily / ghTailFamily_m (w X D k L) in M using J, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(L,w,X) ∧ ∀ i y,
    rd_entry0_sat_l(i,y,L) ↔ i ∈ w ∧
      ((i ∈ k ∧ rd_entry0_sat_l(k,y,D)) ∨ (¬ i ∈ k ∧ rd_entry0_sat_l(i,y,D)))⟫

theorem gh_tail_family {w X D k : M.Domain}
    (df : M.IsSetFunctionFromTo J D w X) (kw : M.mem k w) :
    ∃ L, GhTailFamily Z w X D k L := by
  obtainₛ (point) L,lf,rd := ⟪i ∈ w ↦ y ∈ X |
    (i ∈ k ∧ rd_entry0_sat_l(k,y,D)) ∨ (¬ i ∈ k ∧ rd_entry0_sat_l(i,y,D))⟫ using J
  case value =>
    intro i iw
    by_cases h : M.mem i k
    · obtain ⟨y,yX,ky⟩ := df.2.2 k kw
      refine ⟨y,yX,Or.inl ⟨h,ky⟩,?_⟩
      rintro z (⟨_,kz⟩ | ⟨no,_⟩)
      · exact df.1.2 k y z ky kz
      · exact (no h).elim
    · obtain ⟨y,yX,iy⟩ := df.2.2 i iw
      refine ⟨y,yX,Or.inr ⟨h,iy⟩,?_⟩
      rintro z (⟨yes,_⟩ | ⟨_,iz⟩)
      · exact (h yes).elim
      · exact df.1.2 i y z iy iz
  exact ⟨L,lf,rd⟩

theorem gh_tail_family_unique {w X D k L L' : M.Domain}
    (a : GhTailFamily Z w X D k L) (b : GhTailFamily Z w X D k L') : L = L' := by
  exact a.1.1.1.eq_of_pairMember_iff Z.1 b.1.1.1 fun i y =>
    (a.2 i y).trans (b.2 i y).symm

set_predicate GhTailMatrix / ghTailMatrix_m (w Q X D f g G k S) in M using Z :=
  ⟪∃ L, GhTailFamily(w,X,D,k,L) ∧ GhChartMatrixSet(w,Q,L,f,g,G,S)⟫

theorem gh_tail_matrix {w Q X D f g G k : M.Domain}
    (df : M.IsSetFunctionFromTo J D w X) (kw : M.mem k w) :
    ∃ S, Tree_d (M:=M) G S ∧ GhTailMatrix Z w Q X D f g G k S ∧
      ∀ S', GhTailMatrix Z w Q X D f g G k S' → S = S' := by
  obtain ⟨L,lf⟩ := gh_tail_family Z df kw
  obtain ⟨S,tree,read⟩ := gh_chart_matrix_tree (w:=w) (G:=G) (D:=L) (f:=f) (g:=g) (Q:=Q) Z
  refine ⟨S,tree,⟨L,lf,read⟩,?_⟩
  rintro S' ⟨L',lf',read'⟩
  obtain rfl := gh_tail_family_unique Z lf lf'
  exact Z.1.eq_of_same_members S S' fun q => (read q).trans (read' q).symm

theorem gh_tail_matrix_projection {w η Q A F G X D f g k S c : M.Domain}
    (hw : M.IsOmega w) (oη : M.IsOrdinal η) (idx : Kc_index_d J w f g)
    (pQ : M.IsCartesianProduct J Q w η) (prod : M.IsCartesianProduct J A w Q)
    (fs : Fseq_space_d J w Q F) (gs : Fseq_space_d J w A G)
    (df : M.IsSetFunctionFromTo J D w X)
    (sm : GhTailMatrix Z w Q X D f g G k S) (cf : Fn0_d w w c) :
    Tp_projection_d J w w A G S c ↔
      ∀ i y, Rd_entry_d i y D → ¬ M.mem i k → Tp_projection_d J w w Q F y c := by
  obtain ⟨L,lf,read⟩ := sm
  constructor
  · intro hit i y iy late
    have iw := df.input_mem_of_pairMember iy
    exact gh_chart_matrix_projection_sound Z hw idx pQ prod fs gs read hit
      i y iw ((lf.2 i y).mpr ⟨iw,Or.inr ⟨late,iy⟩⟩)
  · intro hits
    apply gh_chart_matrix_projection_complete Z hw oη idx pQ prod fs gs read lf.1 cf
    intro i y iy
    rcases ((lf.2 i y).mp iy).2 with ⟨_,ky⟩ | ⟨late,iy'⟩
    · exact hits k y ky (KP.mem_irrefl_d K k)
    · exact hits i y iy' late

theorem gh_tail_matrix_range {w Q X D f g G : M.Domain}
    (hw : M.IsOmega w) (df : M.IsSetFunctionFromTo J D w X) :
    ∃ old, M.CardinalLessOrEqual J old w ∧ (∀ S, M.mem S old → Tree_d (M:=M) G S) ∧
      (∀ S, M.mem S old ↔ ∃ k, M.mem k w ∧ GhTailMatrix Z w Q X D f g G k S) := by
  obtainₛ P,pow := ⟪𝒫(G)⟫
  obtainₛ (point) H,hf,rd := ⟪k ∈ w ↦ S ∈ P | GhTailMatrix(w,Q,X,D,f,g,G,k,S)⟫ using J
  case value =>
    intro k kw
    obtain ⟨S,st,sm,uniq⟩ := gh_tail_matrix (Q:=Q) (f:=f) (g:=g) (G:=G) Z df kw
    exact ⟨S,(pow S).mpr st.1,sm,uniq⟩
  obtainₛ old,om := ⟪S ∈ P | ∃ k ∈ w, rd_entry0_sat_l(k,S,H)⟫
  have rng (S) : M.mem S old ↔ ∃ k, M.mem k w ∧ GhTailMatrix Z w Q X D f g G k S := by
    constructor
    · intro so
      obtain ⟨_,k,kw,kS⟩ := (om S).mp so
      exact ⟨k,kw,((rd k S).mp kS).2⟩
    · rintro ⟨k,kw,sm⟩
      have kS := (rd k S).mpr ⟨kw,sm⟩
      exact (om S).mpr ⟨hf.output_mem_of_pairMember kS,k,kw,kS⟩
  have hf' : M.IsSetFunctionFromTo J H w old := by
    refine ⟨hf.1,hf.2.1,?_⟩
    intro k kw
    obtain ⟨S,_,kS⟩ := hf.2.2 k kw
    exact ⟨S,(rng S).mpr ⟨k,(rd k S).mp kS⟩,kS⟩
  have sur : M.IsSetSurjectiveOnto J H w old := fun S so => ((om S).mp so).2
  obtain ⟨e,inj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J
    (hw.isOrdinal K) hf' sur
  refine ⟨old,⟨e,inj⟩,?_,rng⟩
  intro S so
  obtain ⟨k,kw,sm⟩ := (rng S).mp so
  obtain ⟨T,tr,_,uniq⟩ := gh_tail_matrix (Q:=Q) (f:=f) (g:=g) (G:=G) Z df kw
  exact uniq S sm ▸ tr

#print axioms gh_tail_matrix_projection
#print axioms gh_tail_matrix_range
end UltimateL.Intro.RankMarker
