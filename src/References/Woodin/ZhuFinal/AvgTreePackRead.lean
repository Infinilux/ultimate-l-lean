import AvgTreeFamily
import UBDerivedIndexedTagUnion

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

set_predicate AvgFields / avgFields_m (G i δ B FB T) in M using J :=
  ⟪∃p h j,rd_entry0_sat_l(i,p,G)∧kpair0_sat_l(h,FB,T)∧
      kpair0_sat_l(j,B,h)∧kpair0_sat_l(p,δ,j)⟫

theorem avg_fields_unique {G I P i δ B FB T ξ V G' S:M.Domain}
    (gf:M.IsSetFunctionFromTo J G I P)
    (a:AvgFields G i δ B FB T)(b:AvgFields G i ξ V G' S):
    δ=ξ∧B=V∧FB=G'∧T=S:=by
  obtain ⟨p,h,j,ip,hp,jp,pp⟩:=a
  obtain ⟨q,k,l,iq,kp,lp,qp⟩:=b
  obtain rfl:=gf.1.2 i q p iq ip
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pp qp
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M jp lp
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M hp kp
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- An actual set of packed tree fields indexed by an actual set.
    Bounds all the row ordinals by one ordinal and retains exactly the
    literal trees, without a family of externally chosen representatives. -/
theorem avg_fields_bound {G I P:M.Domain}
    (gf:M.IsSetFunctionFromTo J G I P)
    (full:∀i,M.mem i I→∃δ B FB T,AvgFields G i δ B FB T)
    (ord:∀i δ B FB T,AvgFields G i δ B FB T→M.IsOrdinal δ):
    ∃Γ,M.IsOrdinal Γ ∧ ∀i δ B FB T,AvgFields G i δ B FB T→M.MemberSubset δ Γ:=by
  obtainₛ S,sr,H,hf,hr:=⟪i∈I ↦ δ| ∃B FB T,AvgFields(G,i,δ,B,FB,T)⟫ using J
  case unique=>
    intro i _ δ ξ a b
    obtain ⟨B,FB,T,a⟩:=a
    obtain ⟨V,G',S,b⟩:=b
    exact (avg_fields_unique Z gf a b).1
  obtain ⟨Γ,oΓ,bd⟩:=KPi.ordinal_bound_l (ZF.models_kpi_l Z) S
  refine ⟨Γ,oΓ,?_⟩
  intro i δ B FB T a v vd
  have ii:M.mem i I:=by obtain ⟨p,h,j,ip,_⟩:=a;exact gf.input_mem_of_pairMember ip
  have ds:=hf.output_mem_of_pairMember ((hr i δ).mpr ⟨ii,B,FB,T,a⟩)
  exact bd δ ds v vd ((ord i δ B FB T a).mem vd)

#print axioms avg_fields_unique
#print axioms avg_fields_bound
end UltimateL.RouteCol.AvgTree
