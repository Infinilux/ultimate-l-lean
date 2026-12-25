import UltimateL_WoodinSTPairProduct

/-! One product for each cell, and a second product for each
ordered pair of cells. All choices in these two products are
single-valued in the model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R S C D δ ρ γ H L F Q c d z l r i j p q s u a b β : M.Domain}
variable {X E N B e η : M.Domain}
variable {μ P V W t e' : M.Domain}

set_predicate GhSTCellBuild / ghSTCellBuild_m (w δ S C D z l r c P V i e) in M using Z, Z.1, J :=
  ⟪∃ α d, rd_entry0_sat_l(i,α,P) ∧ rd_entry0_sat_l(i,d,V) ∧ GhSTPairBuild(w,δ,S,C,D,c,d,z,l,r,α,i,e)⟫

set_predicate GhSTRectBuild / ghSTRectBuild_m (w δ S C D z l r c P V t e) in M using Z, Z.1, J :=
  ⟪∃ i j a b, kpair0_sat_l(t,i,j) ∧ GhSTCellBuild(w,δ,S,C,D,z,l,r,c,P,V,i,a) ∧
    GhSTCellBuild(w,δ,S,C,D,z,l,r,c,P,V,j,b) ∧ GhSTPairBuild(w,δ,S,C,D,a,b,z,l,r,z,z,e)⟫

theorem gh_st_cell_build_unique (od : M.IsOrdinal δ)
    (tb : GhSTCellTable Z R δ S μ c P V)
    (h : GhSTCellBuild Z w δ S C D z l r c P V i e)
    (g : GhSTCellBuild Z w δ S C D z l r c P V i e') : e=e' := by
  obtain ⟨α,d,ia,id',p⟩ := h
  obtain ⟨β,b,ib,ib',q⟩ := g
  obtain rfl := tb.index.1.2 _ _ _ ia ib
  obtain rfl := tb.bodies.2 _ _ _ id' ib'
  exact gh_st_pair_build_unique Z od p q

theorem gh_st_rect_build_unique (od : M.IsOrdinal δ)
    (tb : GhSTCellTable Z R δ S μ c P V)
    (h : GhSTRectBuild Z w δ S C D z l r c P V t e)
    (g : GhSTRectBuild Z w δ S C D z l r c P V t e') : e=e' := by
  obtain ⟨_,_,_,_,pr,a,b,p⟩ := h
  obtain ⟨_,_,_,_,pr',a',b',p'⟩ := g
  obtain ⟨rfl,rfl⟩ := J.injective pr pr'
  obtain rfl := gh_st_cell_build_unique Z od tb a a'
  obtain rfl := gh_st_cell_build_unique Z od tb b b'
  exact gh_st_pair_build_unique Z od p p'

theorem gh_st_cell_build (real : Baire_d J w R) (fs : Fseq_space_d J w w S)
    (inf : M.IsInfiniteCardinal J w δ) (wd : M.mem w δ) (kit : GhSTPairKit Z w R S C D z l r)
    (tb : GhSTCellTable Z R δ S μ c P V)
    (law : ∀ i x, Rd_entry_d i x W ↔ M.mem i δ ∧ M.mem x R ∧ GhSTTaggedSpot Z w R c P V x i)
    (hi : M.mem i δ) :
    ∃ e, GhSTCellBuild Z w δ S C D z l r c P V i e ∧
      (∃ β, M.mem β δ ∧ M.mem z β ∧ GhSTSmallRow Z δ S β e) ∧
      ∀ x, M.mem x R → (GhSTSpot Z e x z ↔ Rd_entry_d i x W) := by
  obtain ⟨α,am,ia⟩ := tb.index.2.2 i hi
  obtain ⟨d,id',⟨κ,kd,ik,body⟩,_⟩ := tb.present i hi
  obtain ⟨e,build⟩ := gh_st_pair_build_exists Z C D α i real.1 inf wd kit.zw kit.lw kit.root tb.tag body
  obtain ⟨_,row,eq⟩ := gh_st_pair_build_sound Z real fs inf.1.1 kit tb.tag (inf.1.1.mem tb.tagWidth)
    am body (inf.1.1.mem kd) ik build
  refine ⟨e,⟨α,d,ia,id',build⟩,row,?_⟩
  intro x xr
  refine (eq x xr).trans ⟨fun hit => (law _ _).mpr ⟨hi,xr,α,d,ia,id',hit⟩,?_⟩
  intro h
  obtain ⟨_,_,β,b,ib,ib',hit⟩ := (law i x).mp h
  obtain rfl := tb.index.1.2 _ _ _ ia ib
  obtain rfl := tb.bodies.2 _ _ _ id' ib'
  exact hit

set_predicate GhSTRect / ghSTRect_m (w R W i j x) in M using Z, Z.1, J :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhSplit(w,x,a,b) ∧ rd_entry0_sat_l(i,a,W) ∧ rd_entry0_sat_l(j,b,W)⟫

theorem gh_st_rect_build (real : Baire_d J w R) (fs : Fseq_space_d J w w S)
    (inf : M.IsInfiniteCardinal J w δ) (wd : M.mem w δ) (kit : GhSTPairKit Z w R S C D z l r)
    (tb : GhSTCellTable Z R δ S μ c P V)
    (law : ∀ i x, Rd_entry_d i x W ↔ M.mem i δ ∧ M.mem x R ∧ GhSTTaggedSpot Z w R c P V x i)
    (hi : M.mem i δ) (hj : M.mem j δ) (pr : KPair_d M t i j) :
    ∃ e, GhSTRectBuild Z w δ S C D z l r c P V t e ∧ GhSTNativeRow Z w δ S z e ∧
      ∀ x, M.mem x R → (GhSTSpot Z e x z ↔ GhSTRect Z w R W i j x) := by
  obtain ⟨a,ca,⟨α,ad,za,sa⟩,ea⟩ := gh_st_cell_build Z real fs inf wd kit tb law hi
  obtain ⟨b,cb,⟨β,bd,zb,sb⟩,eb⟩ := gh_st_cell_build Z real fs inf wd kit tb law hj
  obtain ⟨e,build⟩ := gh_st_pair_build_exists Z C D z z real.1 inf wd kit.zw kit.lw kit.root sa sb
  obtain ⟨row,_,eq⟩ := gh_st_pair_build_sound Z real fs inf.1.1 kit sa (inf.1.1.mem ad)
    za sb (inf.1.1.mem bd) zb build
  refine ⟨e,⟨i,j,a,b,pr,ca,cb,build⟩,row,?_⟩
  intro x xr
  rw [eq x xr]
  constructor
  · rintro ⟨y,yr,v,vr,sp,h,k⟩
    exact ⟨y,yr,v,vr,sp,(ea y yr).mp h,(eb v vr).mp k⟩
  rintro ⟨y,yr,v,vr,sp,h,k⟩
  exact ⟨y,yr,v,vr,sp,(ea y yr).mpr h,(eb v vr).mpr k⟩

#print axioms gh_st_cell_build
#print axioms gh_st_rect_build
#print axioms gh_st_rect_build_unique
end UltimateL.Intro.RankMarker
