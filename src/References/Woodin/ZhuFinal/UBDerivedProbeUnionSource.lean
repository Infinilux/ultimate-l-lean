import UBDerivedIndexUnionRead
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
set_option maxHeartbeats 4500000

structure VpProbeUnionData (w R B lam H X G A Γ Y F d HT HS Tp Tn:M.Domain):Prop where
  letters:M.IsCartesianProduct I X w lam
  small:Fseq_space_d I w X G
  tags:M.IsCartesianProduct I Γ lam lam
  alphabet:M.IsCartesianProduct I Y w Γ
  words:Fseq_space_d I w Y F
  drop:Tv_drop_d I Y X d
  posTable:M.IsSetFunctionFromTo I HT lam A
  negTable:M.IsSetFunctionFromTo I HS lam A
  posRead:∀α T,Rd_entry_d α T HT↔M.mem α lam∧VpProbePos (M:=M) H α T
  negRead:∀α S,Rd_entry_d α S HS↔M.mem α lam∧VpProbeNeg (M:=M) H α S
  posRows:∀α T,Rd_entry_d α T HT→Tree_d G T
  negRows:∀α S,Rd_entry_d α S HS→Tree_d G S
  posTree:Tree_d F Tp
  negTree:Tree_d F Tn
  posNodes:VpIndexUnionRead Z d F HT Tp
  negNodes:VpIndexUnionRead Z d F HS Tn
  positive:∀x,Fn0_d w w x→Tp_projection_d I w w Y F Tp x→M.mem x B
  negative:∀x,Fn0_d w w x→Tp_projection_d I w w Y F Tn x→¬M.mem x B

include CZ in
theorem vp_probe_union_source {w R B lam H D:M.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)(tab:M.IsSetFunctionFromTo I H lam D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe CZ w R B lam α p):
    ∃X G A Γ Y F d HT HS Tp Tn,VpProbeUnionData CZ w R B lam H X G A Γ Y F d HT HS Tp Tn:=by
  obtain ⟨X,G,A,HT,HS,letters,small,tf,sf,tr,sr,tt,ss⟩:=vp_probe_signed_tables CZ hw ol tab read
  obtain ⟨Γ,tags⟩:=ZF.exists_cartesianProduct Z I lam lam
  obtain ⟨Y,alphabet⟩:=ZF.exists_cartesianProduct Z I w Γ
  obtain ⟨F,words⟩:=ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨d,drop⟩:=tv_drop_l I Z tags alphabet letters
  obtain ⟨Tp,pt,pn,pp⟩:=vp_indexed_tree_union Z hw tf tags alphabet letters words small drop tt
  obtain ⟨Tn,nt,nn,np⟩:=vp_indexed_tree_union Z hw sf tags alphabet letters words small drop ss
  refine ⟨X,G,A,Γ,Y,F,d,HT,HS,Tp,Tn,⟨letters,small,tags,alphabet,words,drop,tf,sf,tr,sr,tt,ss,pt,nt,
    vp_index_union_read Z pn,vp_index_union_read Z nn,?_,?_⟩⟩
  · intro x xr xp
    obtain ⟨α,T,aT,tx⟩:=(pp x).mp xp
    obtain ⟨p,κ,Q,L,μ,Y₀,F₀,S,ap,pack⟩:=((tr α T).mp aT).2
    obtain ⟨κ',Q',L',μ',Y',F',T',S',pack',ακ,κl,card,space,order,μl,pair,comp⟩:=read α p ap
    obtain ⟨rfl,_⟩:=vp_probe_packet_signed_unique pack' pack
    obtain ⟨_,wid⟩:=widen_tree_alphabet Z hw (ol.transitive.memberSubset μl) pair.2.1 letters pair.2.2.1 small pair.2.2.2.1
    exact (pair.2.2.2.2.2 x xr).1.mp ((wid x).mp tx)
  · intro x xr xn
    obtain ⟨α,S,aS,sx⟩:=(np x).mp xn
    obtain ⟨p,κ,Q,L,μ,Y₀,F₀,T,ap,pack⟩:=((sr α S).mp aS).2
    obtain ⟨κ',Q',L',μ',Y',F',T',S',pack',ακ,κl,card,space,order,μl,pair,comp⟩:=read α p ap
    obtain ⟨_,rfl⟩:=vp_probe_packet_signed_unique pack' pack
    obtain ⟨_,wid⟩:=widen_tree_alphabet Z hw (ol.transitive.memberSubset μl) pair.2.1 letters pair.2.2.1 small pair.2.2.2.2.1
    exact (pair.2.2.2.2.2 x xr).2.mp ((wid x).mp sx)

#print axioms vp_probe_union_source
end UltimateL.HODSeat.RelativeDegree.Vopenka
