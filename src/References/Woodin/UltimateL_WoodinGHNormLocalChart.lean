import UltimateL_WoodinGHNormEvaluation
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G N κ η p q x y : M.Domain}

/- Translate the constants into *one* local stage. The real relation
of constants is fixed; no uniform choice of any intermediate charts. -/
include real ad dc th in
set_option maxHeartbeats 1500000 in
theorem gh_rank_translation
    (union : GhUnionClosed Z w R θ B)
    (fib : ∀ i, M.mem i B → GhPointclass Z w R θ (fun p => Rd_entry_d p i N))
    (chart : GhNativeAt Z w R θ f g U H)
    (stage : ∀ i X, M.mem i B → Relative.Ja_value_d S i X → M.mem X U) :
    GhBinaryTest Z w R θ (fun p q => ∃ i, M.mem i B ∧ Rd_entry_d p i N ∧
      ∃ X, Relative.Ja_value_d S i X ∧ Rd_entry_d q X H) := by
  intro u v un vn
  obtain ⟨L,_,lr⟩ := un.1
  obtain ⟨Q,_,qr⟩ := vn.1
  obtainₛ C,c := ⟪B ∪ R⟫
  obtainₛ W,_wr,read := ⟪i,x ∈ C | ∃ p q Y, rd_entry0_sat_l(x,p,L) ∧ rd_entry0_sat_l(x,q,Q) ∧
    rd_entry0_sat_l(p,i,N) ∧ Relative.ja_value_sat_l(S,i,Y) ∧ rd_entry0_sat_l(q,Y,H)⟫ using J
  have link i (ib : M.mem i B) x (xf : Fn0_d w w x) : Rd_entry_d i x W ↔
      Rd_entry_d (u x) i N ∧ ∃ Y, Relative.Ja_value_d S i Y ∧ Rd_entry_d (v x) Y H := by
    refine (read i x).trans ?_
    constructor
    · rintro ⟨_,_,p,q,Y,xp,xq,pi,iy,qy⟩
      obtain rfl := (lr x xf p).mp xp
      obtain rfl := (qr x xf q).mp xq
      exact ⟨pi,Y,iy,qy⟩
    · rintro ⟨pi,Y,iy,qy⟩
      exact ⟨(c _).mpr (.inl ib),(c _).mpr (.inr ((real.2 _).mpr (fn0_function_l K xf))),u x,v x,Y,
        (lr x xf _).mpr rfl,(qr x xf _).mpr rfl,pi,iy,qy⟩
  have each i (ib : M.mem i B) : GhPointclass Z w R θ (fun x => Rd_entry_d i x W) := by
    obtain ⟨X,lev⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l Z) i
    have p := gh_pc_subst Z real ad dc th un (fib _ ib)
    have q := gh_pc_subst Z real ad dc th vn (gh_chart_value_pc Z real ad dc th chart (stage i X ib lev))
    apply gh_pc_congr Z (gh_pc_and Z real ad dc th p q)
    intro x xf
    refine (and_congr_right fun _ => ?_).trans (link i ib x xf).symm
    exact ⟨fun vx => ⟨X,lev,vx⟩,fun ⟨Y,iy,vy⟩ => Relative.ja_value_unique_l S (ZF.models_kpi_l Z) iy lev ▸ vy⟩
  apply gh_pc_congr Z (gh_pc_union Z real union each)
  intro x xf
  exact exists_congr fun i => and_congr_right fun ib => link i ib x xf

include real ad dc th idx in
set_option maxHeartbeats 1500000 in
theorem gh_rank_labels_match
    (union : GhUnionClosed Z w R θ B)
    (fib : ∀ i, M.mem i B → GhPointclass Z w R θ (fun p => Rd_entry_d p i N))
    (chart : GhNativeAt Z w R θ f g U H) (base : GhStageLift Z w R θ f g F H)
    (stage : ∀ i X, M.mem i B → Relative.Ja_value_d S i X → M.mem X U)
    (labels : GhRankLabels (M:=M) w R z f g S F N B L) :
    GhBinaryTest Z w R θ (GhChartMatch (M:=M) L H) := by
  let lit := GhChartMatch (M:=M) F H
  let ord p q := ∃ i, M.mem i B ∧ Rd_entry_d p i N ∧ ∃ X, Relative.Ja_value_d S i X ∧ Rd_entry_d q X H
  have p₀ : GhBinaryTest Z w R θ (GhFlatTagged (M:=M) w R z f g 0 lit) := by
    apply gh_flat_tag_pc Z real ad dc th idx
    intro u v un vn; exact gh_stage_chart_match Z real ad dc th chart base un vn
  have p₁ : GhBinaryTest Z w R θ (GhFlatTagged (M:=M) w R z f g 1 ord) := by
    apply gh_flat_tag_pc Z real ad dc th idx
    intro u v un vn; exact gh_rank_translation Z real ad dc th union fib chart stage un vn
  intro p q pn qn
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th (p₀ pn qn) (p₁ pn qn))
  intro x xf
  have pr := (real.2 _).mpr (fn0_function_l K (pn.2.2 x xf))
  constructor
  · rintro (⟨i,iw,t,tr,r,n,y,ty,qy⟩|⟨i,iw,t,tr,r,n,j,jb,tj,y,jy,qy⟩)
    · exact ⟨y,(labels _ _).mpr ⟨pr,i,iw,t,tr,r,.inl ⟨n,ty⟩⟩,qy⟩
    · exact ⟨y,(labels _ _).mpr ⟨pr,i,iw,t,tr,r,.inr ⟨n,j,jb,tj,jy⟩⟩,qy⟩
  · rintro ⟨y,py,qy⟩
    obtain ⟨_,i,iw,t,tr,r,⟨n,ty⟩|⟨n,j,jb,tj,jy⟩⟩ := (labels _ _).mp py
    · exact .inl ⟨i,iw,t,tr,r,n,y,ty,qy⟩
    · exact .inr ⟨i,iw,t,tr,r,n,j,jb,tj,y,jy,qy⟩

include real ad dc th idx in
set_option maxHeartbeats 1500000 in
theorem gh_rank_bounded_comparison
    (ez : ∀ v, ¬ M.mem v z)
    (union : GhUnionClosed Z w R θ B)
    (fib : ∀ i, M.mem i B → GhPointclass Z w R θ (fun p => Rd_entry_d p i N))
    (chart : GhNativeAt Z w R θ f g U H) (base : GhStageLift Z w R θ f g F H)
    (stage : ∀ i X, M.mem i B → Relative.Ja_value_d S i X → M.mem X U)
    (fu : ∀ t x, Rd_entry_d t x F → M.mem x U) (rc : Rd_closed_d U)
    (uc : M.MemberSubset U C)
    (labels : GhRankLabels (M:=M) w R z f g S F N B L) :
    GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g C L z C) := by
  obtain ⟨D,table⟩ := gh_flat_table_exists Z w R z f g C L z C
  have lu t x (tx : Rd_entry_d t x L) : M.mem x U := by
    obtain ⟨_,_,_,_,_,_,⟨_,hx⟩|⟨_,j,jb,_,jx⟩⟩ := (labels _ _).mp tx
    · exact fu _ _ hx
    · exact stage _ _ jb jx
  have sub := gh_flat_local_range Z table rc lu (fun i _ iz => (ez i iz).elim)
  have matchpc : GhBinaryTest Z w R θ (GhChartMatch (M:=M) L H) := by
    intro a b na nb; exact gh_rank_labels_match Z real ad dc th idx union fib chart base stage labels na nb
  have none : GhBinaryTest Z w R θ (fun p q => ∃ X, GhJensenLeaf (M:=M) w z f g C z p X ∧ Rd_entry_d q X H) := by
    intro a b _ _
    apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_unconditional_top Z real ad dc th))
    intro x _
    exact ⟨fun h => (h trivial).elim,fun ⟨_,⟨i,iz,_⟩,_⟩ => (ez _ iz).elim⟩
  intro a b na nb
  exact gh_flat_comparison_pc Z real ad dc th table chart sub
    (fun p q => gh_flat_local_match_of_match Z real ad dc th idx ez table chart uc @matchpc @none sub p q) na nb

#print axioms gh_rank_labels_match
#print axioms gh_rank_bounded_comparison
end UltimateL.Intro.RankMarker
