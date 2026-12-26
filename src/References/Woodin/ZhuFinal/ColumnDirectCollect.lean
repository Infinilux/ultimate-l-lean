import ColumnDirectBinaryTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

set_predicate VpPacketLocal / vp_packet_local_m (cf x d y) in M using Z.1,K :=
  ⟪∃S p T,rd_entry0_sat_l(d,S,cf)∧pair0_sat_l(p,S,x)∧tc_sat_l(p,T)∧la_sat_l(T,y)⟫

include Z in
theorem vp_direct_local_read {cf x D A d S T y:M.Domain}
    (cfFn:M.IsSetFunctionFromTo J cf D A) (ds:Rd_entry_d d S cf)
    (seed:Seed (M:=M) S x T):
    VpPacketLocal cf x d y↔La_d T y := by
  constructor
  · rintro ⟨S',p,T',ds',pp,tc,la⟩
    have eq:=cfFn.1.2 d S' S ds' ds
    subst S'
    have ts:Seed (M:=M) S x T':=⟨p,pp,tc⟩
    exact (ts.unique Z seed) ▸ la
  · intro la
    obtain ⟨p,pp,tc⟩:=seed
    exact ⟨S,p,T,ds,pp,tc,la⟩

include Z in
theorem vp_direct_collect_section {w x cf D A a:M.Domain}
    (hw:M.IsOmega w) (xf:Fn0_d w w x) (pair:KPair_d M a cf x)
    (cfFn:M.IsSetFunctionFromTo J cf D A)
    (ord:∀d S,Rd_entry_d d S cf→∀i,M.mem i S→M.IsOrdinal i)
    {n:Nat} (ψ:BinarySchema n) (ρ:Env M n)
    (supply:∀d,M.mem d D→∃y,ψ.denote ρ d y)
    (local':∀d y,M.mem d D→ψ.denote ρ d y→VpPacketLocal cf x d y):
    ∃V g,M.IsSetFunctionFromTo J g D V∧
      (∀d y,Rd_entry_d d y g→ψ.denote ρ d y)∧
      ∀d y,Rd_entry_d d y g→VpPacketLocal cf x d y := by
  obtain ⟨V,vr⟩:=ZF.collection_exists_d Z ψ ρ D supply
  obtain ⟨L,lr⟩:=vp_direct_binary_table Z ψ ρ D V
  obtain ⟨g,gf,gr⟩:=degree_od_uniformize Z (S:=a) (D:=D) (P:=L) (Y:=V) (fun d dd=>by
    obtain ⟨y,yv,dy⟩:=vr d dd
    have loc:=local' d y dd dy
    obtain ⟨S,p,T,ds,pp,tc,la⟩:=loc
    exact ⟨y,yv,(lr d y).mpr ⟨dd,yv,dy⟩,vp_direct_packet_factor_ob Z hw xf pair cfFn ds (ord d S ds) ⟨p,pp,tc⟩ la⟩)
  exact ⟨V,g,gf,fun d y dy=>((lr d y).mp (gr d y dy)).2.2,
    fun d y dy=>local' d y (gf.input_mem_of_pairMember dy) ((lr d y).mp (gr d y dy)).2.2⟩

#print axioms vp_direct_local_read
#print axioms vp_direct_collect_section
end UltimateL.RouteCol

