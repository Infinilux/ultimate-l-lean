import UBDerivedIndexedTagLift
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M:Structure.{0}} (CZ:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CZ
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 4000000

omit CZ in
theorem vp_probe_packet_signed_unique {p κ Q L μ Y F T S κ' Q' L' μ' Y' F' T' S':M.Domain}
    (h:VpProbePacket (M:=M) p κ Q L μ Y F T S)
    (h':VpProbePacket (M:=M) p κ' Q' L' μ' Y' F' T' S'):T=T'∧S=S':=by
  obtain ⟨a,b,c,d,e,f,pa,pb,pc,pd,pe,pf,pp⟩:=h
  obtain ⟨a',b',c',d',e',f',pa',pb',pc',pd',pe',pf',pp'⟩:=h'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pp pp'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pf pf'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pe pe'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pd pd'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pc pc'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pb pb'
  exact kpair_injective_l M pa pa'

set_predicate VpProbePos / vp_probe_pos_m (H α T) in M using Z.1 :=
  ⟪∃p κ Q L μ Y F S,rd_entry0_sat_l(α,p,H)∧VpProbePacket(p,κ,Q,L,μ,Y,F,T,S)⟫
set_predicate VpProbeNeg / vp_probe_neg_m (H α S) in M using Z.1 :=
  ⟪∃p κ Q L μ Y F T,rd_entry0_sat_l(α,p,H)∧VpProbePacket(p,κ,Q,L,μ,Y,F,T,S)⟫

include CZ in
theorem vp_probe_signed_tables {w R B lam H D:M.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)(tab:M.IsSetFunctionFromTo I H lam D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe CZ w R B lam α p):
    ∃Y F V HT HS,M.IsCartesianProduct I Y w lam∧Fseq_space_d I w Y F∧
      M.IsSetFunctionFromTo I HT lam V∧M.IsSetFunctionFromTo I HS lam V∧
      (∀α T,Rd_entry_d α T HT↔M.mem α lam∧VpProbePos (M:=M) H α T)∧
      (∀α S,Rd_entry_d α S HS↔M.mem α lam∧VpProbeNeg (M:=M) H α S)∧
      (∀α T,Rd_entry_d α T HT→Tree_d F T)∧(∀α S,Rd_entry_d α S HS→Tree_d F S):=by
  obtain ⟨Y,yp⟩:=ZF.exists_cartesianProduct Z I w lam
  obtain ⟨F,fs⟩:=ZF.fseq_space_exists_l I Z hw Y
  obtainₛ V,pow:=⟪𝒫(F)⟫
  have full α (αl:M.mem α lam):∃T S,VpProbePos (M:=M) H α T∧VpProbeNeg (M:=M) H α S∧Tree_d F T∧Tree_d F S:=by
    obtain ⟨p,pD,ap⟩:=tab.2.2 α αl
    obtain ⟨κ,Q,L,μ,Y₀,F₀,T,S,pack,ακ,κl,card,space,order,μl,pair,comp⟩:=read α p ap
    obtain ⟨tp,_⟩:=widen_tree_alphabet Z hw (ol.transitive.memberSubset μl) pair.2.1 yp pair.2.2.1 fs pair.2.2.2.1
    obtain ⟨ts,_⟩:=widen_tree_alphabet Z hw (ol.transitive.memberSubset μl) pair.2.1 yp pair.2.2.1 fs pair.2.2.2.2.1
    exact ⟨T,S,⟨p,κ,Q,L,μ,Y₀,F₀,S,ap,pack⟩,⟨p,κ,Q,L,μ,Y₀,F₀,T,ap,pack⟩,tp,ts⟩
  have pu {α T T'} (aT:VpProbePos (M:=M) H α T)(aT':VpProbePos (M:=M) H α T'):T=T':=by
    obtain ⟨p,κ,Q,L,μ,Y,F,S,ap,pack⟩:=aT
    obtain ⟨p',κ',Q',L',μ',Y',F',S',ap',pack'⟩:=aT'
    obtain rfl:=tab.1.2 _ _ _ ap ap'
    exact (vp_probe_packet_signed_unique pack pack').1
  have nu {α S S'} (aS:VpProbeNeg (M:=M) H α S)(aS':VpProbeNeg (M:=M) H α S'):S=S':=by
    obtain ⟨p,κ,Q,L,μ,Y,F,T,ap,pack⟩:=aS
    obtain ⟨p',κ',Q',L',μ',Y',F',T',ap',pack'⟩:=aS'
    obtain rfl:=tab.1.2 _ _ _ ap ap'
    exact (vp_probe_packet_signed_unique pack pack').2
  obtainₛ (point) HT,tf,tr:=⟪α∈lam ↦ T∈V | VpProbePos(H,α,T)⟫ using I
  case total =>
    intro α αl
    obtain ⟨T,S,pt,ns,tt,ts⟩:=full α αl
    exact ⟨T,pt⟩
  case bound =>
    intro α T αl pt
    obtain ⟨T',S,pt',ns,tt,ts⟩:=full α αl
    exact (pow T).mpr ((pu pt pt').symm ▸ tt.1)
  obtainₛ (point) HS,sf,sr:=⟪α∈lam ↦ S∈V | VpProbeNeg(H,α,S)⟫ using I
  case total =>
    intro α αl
    obtain ⟨T,S,pt,ns,tt,ts⟩:=full α αl
    exact ⟨S,ns⟩
  case bound =>
    intro α S αl ns
    obtain ⟨T,S',pt,ns',tt,ts⟩:=full α αl
    exact (pow S).mpr ((nu ns ns').symm ▸ ts.1)
  refine ⟨Y,F,V,HT,HS,yp,fs,tf,sf,tr,sr,?_,?_⟩
  · intro α T aT
    obtain ⟨T',S,pt,ns,tt,ts⟩:=full α (tf.input_mem_of_pairMember aT)
    exact (pu ((tr α T).mp aT).2 pt).symm ▸ tt
  · intro α S aS
    obtain ⟨T,S',pt,ns,tt,ts⟩:=full α (sf.input_mem_of_pairMember aS)
    exact (nu ((sr α S).mp aS).2 ns).symm ▸ ts
#print axioms vp_probe_packet_signed_unique
#print axioms vp_probe_signed_tables
end UltimateL.HODSeat.RelativeDegree.Vopenka
