import UBDerivedPureCheckedMem
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpPureNodeAt / vp_pure_node_at_m (w F X U P L b p0 τ t v C) in M using Z,Z.1,J :=
  ⟪MathiasTree(w,F,X,U,t,C)∧∃ p∈P,∃a,kpair0_sat_l(p,t,C)∧rd_entry0_sat_l(p,p0,L)∧
    Check_d(b,v,a)∧Mem_force_d(P,L,P,p,a,τ)⟫
set_predicate VpPureNodeTree / vp_pure_node_tree_m (w F X U P L b p0 τ t W T) in M using Z,Z.1,J :=
  ⟪∀v,v∈T↔v∈W∧∃C,VpPureNodeAt(w,F,X,U,P,L,b,p0,τ,t,v,C)⟫

include Z in
theorem vp_pure_node_family (w F X U P L b p0 τ W:M.Domain):
    ∃D H,M.IsSetFunctionFromTo J H F D∧
      ∀t T,Rd_entry_d t T H→VpPureNodeTree Z w F X U P L b p0 τ t W T:=by
  obtainₛ D,pow:=⟪𝒫(W)⟫
  obtainₛ (point) H,hf,hr:=⟪t∈F ↦ T∈D | VpPureNodeTree(w,F,X,U,P,L,b,p0,τ,t,W,T)⟫ using J
  case value =>
    intro t tf
    obtainₛ T,tr:=⟪v∈W | ∃C,VpPureNodeAt(w,F,X,U,P,L,b,p0,τ,t,v,C)⟫ using J
    exact ⟨T,(pow T).mpr (fun v vt=>((tr v).mp vt).1),tr,fun S sr=>Z.1.eq_of_same_members T S fun v=>(tr v).trans (sr v).symm⟩
  exact ⟨D,H,hf,fun t T ht=>((hr t T).mp ht).2⟩

include Z in
theorem vp_pure_nodes_tree {w F X U P L b p0 τ t W T:M.Domain}
    (cnt:∃d:Nat→M.Domain,Function.Surjective d)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (p0p:M.mem p0 P)(nt:Name_d M P τ)
    (law:VpPureNodeTree Z w F X U P L b p0 τ t W T)
    (valid:∀ G,(gen:Generic_d M P L P G)→G p0→
      ∀(e:FullMap M (extension_l M Z P L P G)),(∀c,Gval_d M P L P G c (e.map c))→
      ∀T',Qval_d M P L P G τ T'→Tree_d (e.map W) T'):
    Tree_d W T:=by
  refine ⟨fun v vt=>((law v).mp vt).1,?_⟩
  intro v vt u uw uv
  obtain ⟨vw,C,ct,p,pp,a,pair,below,ck,force⟩:=(law v).mp vt
  obtain ⟨a',ck',_,_⟩:=zf_check_l M Z bp u
  have fu:=vp_checked_mem_force Z cnt O bp top pp ck' nt (by
    intro G gen pg e ground T' tv
    have bg:=gen.upward p b pg bp (top p pp)
    have p0g:=gen.upward p p0 pg p0p below
    exact (valid G gen p0g e ground T' tv).2 (e.map v)
      (vp_checked_mem_truth Z O gen bg pg e ground ck tv force) (e.map u)
      (e.mem.mpr uw) ((image_subset_iff_l e.map e.inj e.full).mpr uv))
  exact (law u).mpr ⟨uw,C,ct,p,pp,a',pair,below,ck',fu⟩

#print axioms vp_pure_node_family
#print axioms vp_pure_nodes_tree
end UltimateL.HODSeat.RelativeDegree.Vopenka
