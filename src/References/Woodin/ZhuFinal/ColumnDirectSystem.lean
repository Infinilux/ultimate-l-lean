import ColumnDirectJensen
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

include Z in
theorem vp_direct_system_exists {w x cf D A V a o U:M.Domain}
    (hw:M.IsOmega w) (xf:Fn0_d w w x) (pair:KPair_d M a cf x)
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (ord:∀d S,Rd_entry_d d S cf→∀i,M.mem i S→M.IsOrdinal i)
    (dc:Dc_d J w) (ultra:Maximal_d (ℳ:=M) D U) (cc:FilterZF.Cc_d w D U)
    (vt:M.TransitiveSet V) (ov:M.mem o V) (oe:∀z,¬M.mem z o):
    ∃C F X Q h B,VpDirectSystem Z D U V F X a o C Q h B∧
      (∀d Y,Rd_entry_d d Y F→VpPacketCarrier cf x V d Y) := by
  obtain ⟨C,F,X,ff,secs,car,cover,trans,od⟩:=vp_direct_packet_carriers Z hw xf pair cfFn ord vt
  have zero d Y (dy:Rd_entry_d d Y F):M.mem o Y:=by
    obtain ⟨S,ds,yr⟩:=car d Y dy
    obtain ⟨T,seed⟩:=seed_exists Z S x
    obtain ⟨p,pp,tc⟩:=seed
    exact (yr o).mpr ⟨ov,p,T,pp,tc,la_ordinal_l T (ZF.models_kpi_l Z) tc.1 (Structure.IsOrdinal.of_no_members oe)⟩
  obtain ⟨Q,L,B,h,quo,iso,read⟩:=vp_direct_factor_collapse Z hw dc ultra cc ff secs cover trans od
  exact ⟨C,F,X,Q,h,B,⟨ultra,ff,secs,cover,od,trans,zero,read⟩,car⟩

include Z in
theorem vp_direct_carrier_member {cf x V d Y S T A D u:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A) (ds:Rd_entry_d d S cf)
    (seed:Seed (M:=M) S x T) (car:VpPacketCarrier cf x V d Y):
    M.mem u Y↔M.mem u V∧La_d T u := by
  obtain ⟨S',ds',yr⟩:=car
  have eq:=cfFn.1.2 d S' S ds' ds
  subst S'
  refine (yr u).trans ⟨?_,?_⟩
  · rintro ⟨uv,p,T',pp,tc',la⟩
    have ts:Seed (M:=M) S x T':=⟨p,pp,tc'⟩
    exact ⟨uv,(ts.unique Z seed) ▸ la⟩
  · rintro ⟨uv,la⟩
    obtain ⟨p,pp,tc⟩:=seed
    exact ⟨uv,p,T,pp,tc,la⟩

include Z in
theorem vp_direct_carrier_subset {cf x V V' d Y Y' A D:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A) (sub:M.MemberSubset V V')
    (one:VpPacketCarrier cf x V d Y) (two:VpPacketCarrier cf x V' d Y'):
    M.MemberSubset Y Y' := by
  obtain ⟨S,ds,yr⟩:=one
  obtain ⟨T,seed⟩:=seed_exists Z S x
  intro u uy
  obtain ⟨uv,la⟩:=(vp_direct_carrier_member Z cfFn ds seed ⟨S,ds,yr⟩).mp uy
  exact (vp_direct_carrier_member Z cfFn ds seed two).mpr ⟨sub u uv,la⟩

#print axioms vp_direct_system_exists
#print axioms vp_direct_carrier_member
#print axioms vp_direct_carrier_subset
end UltimateL.RouteCol

