import UltimateL_WoodinSTKunenMartin
import UltimateL_WoodinSTCodeFamily

/-! Woodin's comparison of disjoint nonempty cells (Larson 6.4,
10.2): it is sufficient to rank their union. The cells are not
required to cover all reals. No complement of their union and
no distinguished real from each cell is needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R Q H D B X Y f α n m h s t a b c i j L P d e : M.Domain}


variable {κ p E δ θ W I₀ : M.Domain}

set_predicate GhSTPartialNorm / ghSTPartialNorm_m (w R D α f E) in M using Z, Z.1, J :=
  ⟪D ⊆ R ∧ Formula.satisfies_isFunctionFromTo_iff(f,D,α) ∧
    (∀ i ∈ α, ∃ x ∈ D, rd_entry0_sat_l(x,i,f)) ∧
    ∀ t ∈ R, ∀ x ∈ R, ∀ y ∈ R, GhSplit(w,t,y,x) →
      (t ∈ E ↔ GhRankLt(α,f,y,x))⟫

theorem gh_st_kunen_martin_on (real : Baire_d J w R) (dc : Dc_d J w)
    (ord : M.IsOrdinal α) (norm : GhSTPartialNorm Z w R D α f E)
    (inf : M.IsInfiniteCardinal J w κ) (size : M.CardinalLessOrEqual J p κ)
    (tree : GhOrdinaryProjection Z w p E) : M.CardinalLessOrEqual J α κ := by
  obtain ⟨Q,H,T,pair,space,_,proj⟩ := tree
  obtain ⟨sub,rank,onto,test⟩ := norm
  obtain ⟨B,X,Y,edges⟩ := gh_km_edges_on Z real sub rank onto pair space (T:=T)
    (fun t tr x xr y yr split =>
      (proj t (fn0_of_function_l K ((real.2 t).mp tr))).trans (test t tr x xr y yr split))
  exact gh_km_cardinal Z edges dc ord space inf (ZF.infinite_product_l J Z real.1 inf inf.2 size pair)

theorem gh_st_attained_on (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (sup : GhSTWidthSup Z w R θ δ)
    (norm : GhSTPartialNorm Z w R D δ f E) (er : M.MemberSubset E R)
    (tree : GhOrdinaryProjection Z w δ E) : GhSTWidth Z w R δ := by
  have wd := gh_st_width_above_omega Z real ad dc th sup
  refine ⟨sup.card.1,E,er,tree,?_⟩
  intro i hid smallTree
  obtain ⟨κ,kd,inf,small,_⟩ := ZF.common_cardinal_l J Z sup.card.1 wd hid wd
  have bound := gh_st_kunen_martin_on Z real dc sup.card.1 norm inf small smallTree
  exact sup.card.2 κ kd (ZF.equinumerous_of_cardinalLessOrEqual Z J
    (ZF.exists_inclusionInjection Z J (sup.card.1.transitive.memberSubset kd)) bound)

set_predicate GhSTCells / ghSTCells_m (R δ W) in M :=
  ⟪(∀ i ∈ δ, ∃ x ∈ R, rd_entry0_sat_l(i,x,W)) ∧
    ∀ x ∈ R, ∀ i ∈ δ, ∀ j ∈ δ,
      rd_entry0_sat_l(i,x,W) → rd_entry0_sat_l(j,x,W) → Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

set_predicate GhSTCellOrder / ghSTCellOrder_m (w R δ W E) in M using Z, Z.1, J :=
  ⟪E ⊆ R ∧ ∀ t ∈ R, ∀ x ∈ R, ∀ y ∈ R, GhSplit(w,t,x,y) →
    (t ∈ E ↔ ∃ i ∈ δ, ∃ j ∈ δ, i ∈ j ∧ rd_entry0_sat_l(i,x,W) ∧ rd_entry0_sat_l(j,y,W))⟫

theorem gh_st_cell_order (real : Baire_d J w R) (δ W : M.Domain) :
    ∃ E, GhSTCellOrder Z w R δ W E := by
  obtainₛ E,cut := ⟪t ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,t,x,y) ∧
    ∃ i ∈ δ, ∃ j ∈ δ, i ∈ j ∧ rd_entry0_sat_l(i,x,W) ∧ rd_entry0_sat_l(j,y,W)⟫
  refine ⟨E,fun t te => ((cut t).mp te).1,?_⟩
  intro t tr x xr y yr split
  refine ⟨?_,fun hit => (cut t).mpr ⟨tr,x,xr,y,yr,split,hit⟩⟩
  intro te
  obtain ⟨_,_,_,_,_,other,hit⟩ := (cut t).mp te
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 split other
  exact hit

theorem gh_st_cell_norm (cells : GhSTCells (M:=M) R δ W)
    (cmp : GhSTCellOrder Z w R δ W E) :
    ∃ D f, GhSTPartialNorm Z w R D δ f E := by
  obtainₛ D,cut := ⟪x ∈ R | ∃ i ∈ δ, rd_entry0_sat_l(i,x,W)⟫
  obtainₛ (point) f,ff,law := ⟪x ∈ D ↦ i ∈ δ | i ∈ δ ∧ rd_entry0_sat_l(i,x,W)⟫ using J
  case unique =>
    rintro x xd i j ⟨hi,ix⟩ ⟨hj,jx⟩
    exact cells.2 x ((cut x).mp xd).1 i hi j hj ix jx
  have get x (xr : M.mem x R) i (hi : M.mem i δ) (ix : Rd_entry_d i x W) :
      Rd_entry_d x i f :=
    (law x i).mpr ⟨(cut x).mpr ⟨xr,i,hi,ix⟩,hi,ix⟩
  refine ⟨D,f,fun x xd => ((cut x).mp xd).1,ff,?_,?_⟩
  · intro i hi
    obtain ⟨x,xr,ix⟩ := cells.1 i hi
    exact ⟨x,(cut x).mpr ⟨xr,i,hi,ix⟩,get x xr i hi ix⟩
  intro t tr y yr x xr split
  rw [cmp.2 t tr x xr y yr split]
  constructor
  · rintro ⟨i,hi,j,hj,ij,ix,jy⟩
    exact ⟨i,hi,get x xr i hi ix,j,hj,get y yr j hj jy,ij⟩
  rintro ⟨i,hi,xi,j,hj,yj,ij⟩
  exact ⟨i,hi,j,hj,ij,((law x i).mp xi).2.2,((law y j).mp yj).2.2⟩

theorem gh_st_attained_of_cell_codes (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (det : GhOrdinalDeterminacy Z w R θ)
    (sup : GhSTWidthSup Z w R θ δ) (cells : GhSTCells (M:=M) R δ W)
    (cmp : GhSTCellOrder Z w R δ W E) (family : GhSTCodeFamily Z w R θ δ I₀ E) :
    GhSTWidth Z w R δ := by
  obtain ⟨D,f,norm⟩ := gh_st_cell_norm Z cells cmp
  have wd := gh_st_width_above_omega Z real ad dc th sup
  have inf : M.IsInfiniteCardinal J w δ :=
    ⟨sup.card,ZF.exists_inclusionInjection Z J (sup.card.1.transitive.memberSubset wd)⟩
  exact gh_st_attained_on Z real ad dc th sup norm cmp.1
    (gh_st_family_projection Z real dc det inf sup.small family)

#print axioms gh_st_kunen_martin_on
#print axioms gh_st_attained_on
#print axioms gh_st_cell_order
#print axioms gh_st_cell_norm
#print axioms gh_st_attained_of_cell_codes
end UltimateL.Intro.RankMarker
