import UltimateL_WoodinGHOmegaOneJensen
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

/- A single real coding of all earlier Jensen constants is furnished
by the *individual* cuts of a local norm, not by a presentation of
the full norm. The normalized labels have no default ordinal. -/

include real ad dc th in
theorem gh_local_norm_name_fibers
    (norm : GhLocalNorm Z w R θ κ) :
    ∃ N, (∀ p i j, Rd_entry_d p i N → Rd_entry_d p j N → i=j) ∧
      (∀ i, M.mem i κ → ∃ p, M.mem p R ∧ Rd_entry_d p i N) ∧
      ∀ i, M.mem i κ → GhPointclass Z w R θ (fun p => Rd_entry_d p i N) := by
  obtain ⟨η,N,ord,sub,fn,onto,cuts⟩ := norm
  refine ⟨N,fn.1.2,fun i ik => onto i (sub i ik),?_⟩
  intro i ik
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨Y,pres,test⟩ := cuts i ik
  have lt : GhBinaryTest Z w R θ (GhCutLess (M:=M) η N i) := by
    apply gh_pc_binary Z real ad dc th co
    refine ⟨Y,pres,fun p pf => ?_⟩
    exact test p ((real.2 p).mpr (fn0_function_l K pf))
      _ ((real.2 _).mpr (fn0_function_l K (co.1.2.2 p pf)))
      _ ((real.2 _).mpr (fn0_function_l K (co.2.1.2.2 p pf))) (spl p pf)
  exact gh_pc_cut_fiber Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th)
    ord fn onto @lt (sub i ik) (gh_real_id Z real)

set_predicate GhRankLabel / ghRankLabel_m (w R z f g S F N B p x) in M :=
  ⟪p ∈ R ∧ ∃ i ∈ w, ∃ t ∈ R, GhOmegaRoute(w,R,f,g,z,i,p,t) ∧
    ((num0_sat_l[0] (i) ∧ rd_entry0_sat_l(t,x,F)) ∨
     (num0_sat_l[1] (i) ∧ ∃ j ∈ B, rd_entry0_sat_l(t,j,N) ∧ Relative.ja_value_sat_l(S,j,x)))⟫

set_predicate GhRankLabels / ghRankLabels_m (w R z f g S F N B L) in M :=
  ⟪∀ p x, rd_entry0_sat_l(p,x,L) ↔ GhRankLabel(w,R,z,f,g,S,F,N,B,p,x)⟫

include Z in
theorem gh_rank_label_table (w z f g N : M.Domain)
    (stage : ∀ i X, M.mem i B → Relative.Ja_value_d S i X → M.mem X C)
    (fn : M.IsSetFunctionFromTo J F R S) (sc : M.MemberSubset S C) :
    ∃ L, GhRankLabels (M:=M) w R z f g S F N B L := by
  obtainₛ W,un := ⟪R ∪ C⟫
  obtainₛ L,_rel,law := ⟪p,x ∈ W | GhRankLabel(w,R,z,f,g,S,F,N,B,p,x)⟫ using J
  refine ⟨L,fun p x => (law p x).trans ⟨fun e => e.2.2,fun v => ⟨(un _).mpr (.inl v.1),?_,v⟩⟩⟩
  apply (un _).mpr
  right
  rcases v with ⟨_,_,_,_,_,_,⟨_,tx⟩|⟨_,j,jb,_,jx⟩⟩
  · exact sc x (fn.output_mem_of_pairMember tx)
  · exact stage _ _ jb jx

include real idx in
theorem gh_rank_label_single (fn : M.IsSetFunctionFromTo J F R S)
    (single : ∀ p i j, Rd_entry_d p i N → Rd_entry_d p j N → i=j)
    (labels : GhRankLabels (M:=M) w R z f g S F N B L) :
    ∀ p x y, Rd_entry_d p x L → Rd_entry_d p y L → x=y := by
  intro p x y px py
  obtain ⟨_,i,_,u,ur,pu,h⟩ := (labels _ _).mp px
  obtain ⟨_,j,_,v,vr,pv,k⟩ := (labels _ _).mp py
  obtain ⟨rfl,rfl⟩ := gh_omega_route_unique Z real idx ur vr pu pv
  rcases h with ⟨t0,ux⟩|⟨t1,a,_,ua,ax⟩ <;> rcases k with ⟨s0,uy⟩|⟨s1,b,_,ub,by'⟩
  · exact fn.1.2 u x y ux uy
  · have bad := num_injective_l K t0 s1; omega
  · have bad := num_injective_l K t1 s0; omega
  · obtain rfl := single _ _ _ ua ub
    exact Relative.ja_value_unique_l S (ZF.models_kpi_l Z) ax by'

theorem gh_rank_label_sub {B' L' : M.Domain} (sub : M.MemberSubset B B')
    (lo : GhRankLabels (M:=M) w R z f g S F N B L)
    (hi : GhRankLabels (M:=M) w R z f g S F N B' L') :
    GhFlatSub (M:=M) L L' := by
  intro p x px
  obtain ⟨pr,i,iw,t,tr,r,h⟩ := (lo _ _).mp px
  exact (hi _ _).mpr ⟨pr,i,iw,t,tr,r,h.imp_right
    (fun ⟨one,j,jb,tj,jx⟩ => ⟨one,j,sub _ jb,tj,jx⟩)⟩

#print axioms gh_local_norm_name_fibers
#print axioms gh_rank_label_table
#print axioms gh_rank_label_single
end UltimateL.Intro.RankMarker
