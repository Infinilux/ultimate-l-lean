import UBDerivedBoundedProbeSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (CZ:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CZ
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpProbePacket / vp_probe_packet_m (p κ P Q μ Y F T S) in M :=
  ⟪∃ a b c d e f,kpair0_sat_l(a,T,S)∧kpair0_sat_l(b,F,a)∧kpair0_sat_l(c,Y,b)∧
     kpair0_sat_l(d,μ,c)∧kpair0_sat_l(e,Q,d)∧kpair0_sat_l(f,P,e)∧kpair0_sat_l(p,κ,f)⟫
attribute [local simp] Formula.isUncountableCardinal
set_predicate VpBoundedProbe / vp_bounded_probe_m (w R B lam α p) in M using CZ,Z,Z.1,J :=
  ⟪∃ κ P Q μ Y F T S,VpProbePacket(p,κ,P,Q,μ,Y,F,T,S)∧α∈κ∧κ∈lam∧
    Formula.satisfies_isUncountableCardinal_iff(w,κ)∧fseq_space_sat_l(w,κ,P)∧co_subset_sat_l(P,Q)∧
    μ∈lam∧groundPair_sat_l(w,R,B,μ,Y,F,T,S)∧qComplements_sat_l(P,Q,w,Y,F,T,S)⟫

include CZ in
theorem vp_probe_packet_exists (κ P Q μ Y F T S:M.Domain):∃p,VpProbePacket (M:=M) p κ P Q μ Y F T S:=by
  obtain ⟨a,pa⟩:=J.total T S
  obtain ⟨b,pb⟩:=J.total F a
  obtain ⟨c,pc⟩:=J.total Y b
  obtain ⟨d,pd⟩:=J.total μ c
  obtain ⟨e,pe⟩:=J.total Q d
  obtain ⟨f,pf⟩:=J.total P e
  obtain ⟨p,pp⟩:=J.total κ f
  exact ⟨p,a,b,c,d,e,f,pa,pb,pc,pd,pe,pf,pp⟩

include CZ in
theorem vp_fixed_bounded_probe_table (count:∃ d:Nat→M.Domain,Function.Surjective d)
    {w R B Ω Y F T S lam:M.Domain}
    (old:GroundPair Z w R B Ω Y F T S) (inf:M.IsInfiniteCardinal J w lam)
    (cof:∀ α,M.mem α lam→∃ κ,M.mem κ lam∧M.mem α κ∧M.mem w κ∧
      M.IsRegularCardinal J κ∧M.IsStrongLimitCardinal J κ)
    (comp:∀ Q L,M.CardinalLess J Q lam→Cond_order_d M Q L Q→QComplements Q L w Y F T S) :
    ∃ D H,M.IsSetFunctionFromTo J H lam D∧∀ α p,Rd_entry_d α p H→VpBoundedProbe CZ w R B lam α p := by
  let φ:BinarySchema 4:=⟨closedₛ vp_bounded_probe_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ:Env M 4:=⟨fun i=>[w,R,B,lam].get i,fun _=>w⟩
  have read α p:φ.denote ρ α p↔VpBoundedProbe CZ w R B lam α p:=by
    simp only [φ,schema_eval,Definitional.ClosedFormula.erase_of_open]
    exact vp_bounded_probe_sat_l CZ (((ρ.push α).push p)) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
  have total α (αl:M.mem α lam):∃ p,φ.denote ρ α p:=by
    obtain ⟨κ,ακ,κl,card,P,Q,space,O,order,μ,Y',F',T',S',μl,om,pair,comp'⟩:=
      vp_fixed_bounded_probe_source CZ count old inf cof comp α αl
    obtain ⟨p,pp⟩:=vp_probe_packet_exists CZ κ P Q μ Y' F' T' S'
    exact ⟨p,(read α p).mpr ⟨κ,P,Q,μ,Y',F',T',S',pp,ακ,κl,card,space,order,μl,pair,comp'⟩⟩
  obtain ⟨D,cover⟩:=ZF.collection_exists_d Z φ ρ lam total
  obtain ⟨H,hf,hr⟩:=ZFC.uniformize_formula_l J CZ φ ρ cover
  exact ⟨D,H,hf,fun α p ap=>(read α p).mp (hr α p ap)⟩

#print axioms vp_probe_packet_exists
#print axioms vp_fixed_bounded_probe_table
end UltimateL.HODSeat.RelativeDegree.Vopenka
