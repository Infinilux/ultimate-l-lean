import UltimateL_WoodinGHOrdinalNameFibers
/-! A single internal set of names for all the earlier true Jensen stages.
Restricting to any initial ordinal b and translating into an independently
chosen full chart uses only the b-union of the actual fibers, never a
selection of b many witnesses. -/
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

variable {B H U h : M.Domain}

include real ad dc th in
theorem gh_binary_fixed_right {t : M.Domain → M.Domain → Prop}
    (pc : GhBinaryTest Z w R θ t) (hr : M.mem h R) :
    GhPointclass Z w R θ (fun p => t p h) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  exact gh_pc_pin_real Z real ad dc th co hr t (pc co.1 co.2.1)

include real ad dc th in
theorem gh_chart_value_pc {x : M.Domain} (chart : GhNativeAt Z w R θ f g U H)
    (xu : M.mem x U) :
    GhPointclass Z w R θ (fun p => Rd_entry_d p x H) := by
  obtain ⟨E,Q,pres,wc,rd,edge,_⟩ := gh_nativeAt_parts Z chart
  have pc : GhBinaryTest Z w R θ (fun p q => Rd_entry_d p q Q) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have eq : GhBinaryTest Z w R θ (GhAdjEq (M:=M) R (fun p q => Rd_entry_d p q Q)) :=
    @gh_adj_eq_pointclass _ Z w R θ real ad dc th _ @pc
  obtain ⟨q,qr,qx⟩ := wc.onto x xu
  apply gh_pc_congr Z (gh_binary_fixed_right Z real ad dc th (t:=GhAdjEq (M:=M) R (fun p q => Rd_entry_d p q Q)) @eq qr)
  intro p pf
  obtain ⟨y,_,py⟩ := wc.function.2.1 p ((real.2 _).mpr (fn0_function_l K pf))
  exact (gh_adj_eq_value Z wc edge py qx).trans
    ⟨fun e => e ▸ py,fun px => (fn0_function_l K wc.function).1.2 p _ _ py px⟩

set_predicate GhChartMatch / ghChartMatch_m (D H p q) in M :=
  ⟪∃ x, rd_entry0_sat_l(p,x,D) ∧ rd_entry0_sat_l(q,x,H)⟫

include real ad dc th in
theorem gh_stage_chart_match {L : M.Domain}
    (chart : GhNativeAt Z w R θ f g U H) (lift : GhStageLift Z w R θ f g L H) :
    GhBinaryTest Z w R θ (GhChartMatch (M:=M) L H) := by
  obtain ⟨E,Q,pres,wc,rd,edge,_⟩ := gh_nativeAt_parts Z chart
  obtain ⟨D,dp,dr,dl⟩ := lift
  have pc : GhBinaryTest Z w R θ (fun p q => Rd_entry_d p q Q) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have eq : GhBinaryTest Z w R θ (GhAdjEq (M:=M) R (fun p q => Rd_entry_d p q Q)) :=
    @gh_adj_eq_pointclass _ Z w R θ real ad dc th _ @pc
  have lp : GhBinaryTest Z w R θ (GhLiftCell (M:=M) w f g D) :=
    @gh_presented_lift_cell_pc _ Z w R θ f g real ad dc th D dp
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro a b an bn
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body := fun x t =>
    GhLiftCell (M:=M) w f g D (a x) t ∧ GhAdjEq (M:=M) R (fun p q => Rd_entry_d p q Q) t (b x))
    (gh_pc_and Z real ad dc th (lp (gh_real_comp Z real an co.1) co.2.1)
      (eq co.2.1 (gh_real_comp Z real bn co.1))))
  intro x xf
  have ar := (real.2 _).mpr (fn0_function_l K (an.2.2 _ xf))
  constructor
  · rintro ⟨t,tr,at',same⟩
    obtain ⟨y,_,ty⟩ := wc.function.2.1 t tr
    obtain ⟨u,_,bu⟩ := wc.function.2.1 _ ((real.2 _).mpr (fn0_function_l K (bn.2.2 _ xf)))
    obtain rfl := (gh_adj_eq_value Z wc edge ty bu).mp same
    exact ⟨_,(dl _ ar _ tr at' _).mpr ty,bu⟩
  · rintro ⟨y,ay,by'⟩
    obtain ⟨t,tr,at'⟩ := dr _ ar
    exact ⟨t,tr,at',(gh_adj_eq_value Z wc edge ((dl _ ar _ tr at' _).mp ay) by').mpr rfl⟩

set_predicate GhJensenLeaf / ghJensenLeaf_m (w z f g S B p X) in M :=
  ⟪∃ i ∈ B, GhHcLeaf(w,z,f,g,p,i) ∧ Relative.ja_value_sat_l(S,i,X)⟫

include real ad dc th idx in
set_option maxHeartbeats 1800000 in
theorem gh_jensen_leaf_chart {Ω : M.Domain} (ez : ∀ y, ¬ M.mem y z) (zw : M.mem z w)
    (hΩ : M.IsHartogsNumber J Ω w) (sub : M.MemberSubset B Ω)
    (union : GhUnionClosed Z w R θ B)
    (chart : GhNativeAt Z w R θ f g U H)
    (stage : ∀ i X, M.mem i B → Relative.Ja_value_d S i X → M.mem X U) :
    GhBinaryTest Z w R θ (fun p q => ∃ X, GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H) := by
  intro u v un vn
  obtain ⟨L,_,lr⟩ := un.1
  obtain ⟨Q,_,qr⟩ := vn.1
  obtainₛ C,c := ⟪B ∪ R⟫
  obtainₛ W,_wr,read := ⟪i,x ∈ C | ∃ p q Y, rd_entry0_sat_l(x,p,L) ∧ rd_entry0_sat_l(x,q,Q) ∧
    GhHcLeaf(w,z,f,g,p,i) ∧ Relative.ja_value_sat_l(S,i,Y) ∧ rd_entry0_sat_l(q,Y,H)⟫ using J
  have link i (ib : M.mem i B) x (xf : Fn0_d w w x) : Rd_entry_d i x W ↔
      GhHcLeaf (M:=M) w z f g (u x) i ∧ ∃ Y, Relative.Ja_value_d S i Y ∧ Rd_entry_d (v x) Y H := by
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
    have p := gh_pc_subst Z real ad dc th un (gh_hc_ordinal_fiber Z real ad dc th idx ez zw hΩ (sub _ ib))
    have q := gh_pc_subst Z real ad dc th vn (gh_chart_value_pc Z real ad dc th chart (stage i X ib lev))
    apply gh_pc_congr Z (gh_pc_and Z real ad dc th p q)
    intro x xf
    refine (and_congr_right fun _ => ?_).trans (link i ib x xf).symm
    exact ⟨fun vx => ⟨X,lev,vx⟩,fun ⟨Y,iy,vy⟩ => Relative.ja_value_unique_l S (ZF.models_kpi_l Z) iy lev ▸ vy⟩
  apply gh_pc_congr Z (gh_pc_union Z real union each)
  intro x xf
  constructor
  · rintro ⟨i,ib,ix⟩
    obtain ⟨pi,Y,iy,qy⟩ := (link i ib x xf).mp ix
    exact ⟨Y,⟨i,ib,pi,iy⟩,qy⟩
  · rintro ⟨Y,⟨i,ib,pi,iy⟩,qy⟩
    exact ⟨i,ib,(link i ib x xf).mpr ⟨pi,Y,iy,qy⟩⟩

#print axioms gh_stage_chart_match
#print axioms gh_jensen_leaf_chart
end UltimateL.Intro.RankMarker
