import ColumnDirectPacketOb
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

set_predicate VpPacketCarrier / vp_packet_carrier_m (cf x V d Y) in M using Z.1,K :=
  ⟪∃S,rd_entry0_sat_l(d,S,cf)∧BoundFactorCarrier(S,x,V,Y)⟫

include Z in
theorem vp_direct_packet_carriers {w x cf D A V a:M.Domain}
    (hw:M.IsOmega w) (xf:Fn0_d w w x) (pair:KPair_d M a cf x)
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (ord:∀d S,Rd_entry_d d S cf→∀i,M.mem i S→M.IsOrdinal i)
    (vt:M.TransitiveSet V):
    ∃B F X,M.IsSetFunctionFromTo J F D B∧RelSectionSet D F V X∧
      (∀d Y,Rd_entry_d d Y F→VpPacketCarrier cf x V d Y)∧
      (∀d Y,Rd_entry_d d Y F→M.MemberSubset Y V)∧
      (∀d Y,Rd_entry_d d Y F→M.TransitiveSet Y)∧
      (∀d Y y,Rd_entry_d d Y F→M.mem y Y→∃p,KPair_d M p a d∧Ob_d p y) := by
  obtain ⟨B,pw⟩:=ZF.exists_powerSet Z V
  obtainₛ (point) F,ff,fr:=⟪d ∈ D ↦ Y ∈ B | VpPacketCarrier(cf,x,V,d,Y)⟫ using J
  case value =>
    intro d dd
    obtain ⟨S,_,ds⟩:=cfFn.2.2 d dd
    obtainₛ Y,yr:=⟪y∈V | ∃p T,pair0_sat_l(p,S,x)∧tc_sat_l(p,T)∧la_sat_l(T,y)⟫ using J
    refine ⟨Y,(pw Y).mpr (fun y yy=>((yr y).mp yy).1),⟨S,ds,yr⟩,?_⟩
    rintro Y' ⟨S',ds',yr'⟩
    have eq:=cfFn.1.2 d S S' ds ds'
    exact Z.1.eq_of_same_members Y Y' (fun y=>(yr y).trans ((eq.symm ▸ yr') y).symm)
  obtain ⟨X,xr⟩:=relative_sections_exist Z D F V
  have cr d Y (dy:Rd_entry_d d Y F):VpPacketCarrier cf x V d Y:=((fr d Y).mp dy).2
  refine ⟨B,F,X,ff,xr,cr,?_,?_,?_⟩
  · intro d Y dy y yy
    obtain ⟨S,ds,yr⟩:=cr d Y dy
    exact ((yr y).mp yy).1
  · intro d Y dy y yy z zy
    obtain ⟨S,ds,yr⟩:=cr d Y dy
    obtain ⟨yv,p,T,pp,tc,alive⟩:=(yr y).mp yy
    exact (yr z).mpr ⟨vt y yv z zy,p,T,pp,tc,la_transitive_l T (ZF.models_kpi_l Z) tc.1 alive zy⟩
  · intro d Y y dy yy
    obtain ⟨S,ds,yr⟩:=cr d Y dy
    obtain ⟨_,p,T,pp,tc,alive⟩:=(yr y).mp yy
    exact vp_direct_packet_factor_ob Z hw xf pair cfFn ds (ord d S ds) ⟨p,pp,tc⟩ alive

#print axioms vp_direct_packet_carriers
end UltimateL.RouteCol

