import ColumnPrunedRegularForest
import ColumnPrunedPacketBound
import ColumnPrunedCellPacket

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5500000

/-- The actual finite bit packet used for one chosen initial segment.
It includes a genuine copy of a closed forest and the literal copied
root enumeration; the marked z is the final cell test. -/
structure PrunedPrefixCode (w U G C L Q lam d z h:M.Domain) where
  μ : M.Domain
  S : M.Domain
  f : M.Domain
  A : M.Domain
  E : M.Domain
  N : M.Domain
  T : M.Domain
  j : M.Domain
  O : M.Domain
  ce : M.Domain
  cl : M.Domain
  cj : M.Domain
  zs : M.Domain
  co : M.Domain
  H : M.Domain
  n : M.Domain
  bnd : M.Domain
  P : M.Domain
  ml : M.mem μ lam
  copy : SmallBooleanCopy Z μ U G C L Q S f A E N T
  roots : ∀i q,Rd_entry_d i q h→M.mem q S
  compose : ∀i t,Rd_entry_d i t j↔∃q,Rd_entry_d i q h∧Rd_entry_d q t f
  packet : RankPacket Z w μ A E N T j d z O ce cl cj zs co H n P
  on : M.IsOrdinal n
  ob : M.IsOrdinal bnd
  bd : ∀i X,Rd_entry_d i X H→M.MemberSubset X bnd
  seq : Wt_seq_d J (fun i:Fin 9=>[μ,A,N,ce,cl,cj,d,zs,co].get i) H
  bound : M.MemberSubset P μ

/-- Construct the actual packet for a prefix of fewer than λ roots.
All unbounded choice is confined to the genuine ZFC code model. -/
theorem pruned_prefix_code_exists (AC:M.Models ZFC)
    {w U G C L Q lam cap d z h:M.Domain}
    (hw:M.IsOmega w) (wlam:M.mem w lam) (reg:M.IsRegularCardinal J lam)
    (capCard:M.IsLimitCardinal J cap) (lamcap:M.MemberSubset lam cap)
    (dlam:M.mem d lam) (zd:M.mem z d)
    (hf:M.IsSetFunctionFromTo J h d U)
    (small:∀i q,Rd_entry_d i q h→∃S,PrunedSmallForest Z U G lam q S)
    (words:Fseq_space_d J w w Q) (labs:∀p t,Rd_entry_d p t L→M.mem t Q):
    Nonempty (PrunedPrefixCode Z w U G C L Q cap d z h) :=by
  obtain ⟨X,xr⟩:=ZF.exists_range_of_setFunction Z J hf.1 hf.2.1
  have hX:M.IsSetFunctionFromTo J h d X:=⟨hf.1,hf.2.1,fun i id=>by
    obtain ⟨q,_,iq⟩:=hf.2.2 i id
    exact ⟨q,(xr q).mpr ⟨i,iq⟩,iq⟩⟩
  have hs:M.IsSetSurjectiveOnto J h d X:=by
    intro q qX
    obtain ⟨i,iq⟩:=(xr q).mp qX
    exact ⟨i,hf.input_mem_of_pairMember iq,iq⟩
  obtain ⟨id,ij,_⟩:=ZF.exists_identityBijection Z J d
  obtain ⟨S,sc,xs,γ,glam,size⟩:=pruned_small_forest_union Z AC hw wlam reg dlam
    (ZF.ordinal_image_bound_l J Z (reg.isCardinal.1.mem dlam) ⟨id,ij⟩ hX hs)
    (fun q qX=>by obtain ⟨i,iq⟩:=(xr q).mp qX; exact small i q iq)
  have roots i q (iq:Rd_entry_d i q h):M.mem q S:=xs q ((xr q).mpr ⟨i,iq⟩)
  have dc:=lamcap d dlam
  have gc:=lamcap γ glam
  have wc:=lamcap w wlam
  obtain ⟨m,hm⟩:=Structure.IsOrdinalMaximum.exists_of_mem Z.1 capCard.1.1 dc gc
  have mc:=hm.mem dc gc
  obtain ⟨m',hm'⟩:=Structure.IsOrdinalMaximum.exists_of_mem Z.1 capCard.1.1 mc wc
  obtain ⟨μ,mlam,card,mμ⟩:=capCard.2 m' (hm'.mem mc wc)
  have μord:=card.1
  have mm':M.mem m μ:=hm'.left_mem_or_eq.elim
    (fun h=>μord.transitive m' mμ _ h) (fun h=>h.symm ▸ mμ)
  have dmem:M.mem d μ:=hm.left_mem_or_eq.elim
    (fun h=>μord.transitive m mm' _ h) (fun h=>h.symm ▸ mm')
  have gmem:M.mem γ μ:=hm.right_mem_or_eq.elim
    (fun h=>μord.transitive m mm' _ h) (fun h=>h.symm ▸ mm')
  have wmem:M.mem w μ:=hm'.right_mem_or_eq.elim
    (fun h=>μord.transitive m' mμ _ h) (fun h=>h.symm ▸ mμ)
  have dm:=μord.transitive.memberSubset dmem
  have wμ:=μord.transitive.memberSubset wmem
  have inf:M.IsInfiniteCardinal J w μ:=⟨card,ZF.exists_inclusionInjection Z J wμ⟩
  obtain ⟨g,gi⟩:=size
  obtain ⟨k',ki⟩:=ZF.exists_inclusionInjection Z J (μord.transitive.memberSubset gmem)
  obtain ⟨f,fi⟩:=ZF.exists_compositionInjection Z J gi ki
  obtain ⟨A,E,N,T,copy⟩:=small_boolean_copy_exists Z (N:=C) sc.1 sc.2 fi labs
  have hn:M.IsSetFunctionFromTo J h d S:=⟨hf.1,hf.2.1,fun i ii=>by
    obtain ⟨q,_,iq⟩:=hf.2.2 i ii
    exact ⟨q,roots i q iq,iq⟩⟩
  obtain ⟨j,jf,jr⟩:=ZF.exists_compositionFunction Z J hn fi.1
  have compose i t:Rd_entry_d i t j↔∃q,Rd_entry_d i q h∧Rd_entry_d q t f:=
    (jr i t).trans ⟨And.right,fun ⟨q,iq,qt⟩=>⟨hf.input_mem_of_pairMember iq,q,iq,qt⟩⟩
  have aμ:M.MemberSubset A μ:=fun a aa=>((copy.carrier a).mp aa).1
  have nμ:M.MemberSubset N μ:=fun a aa=>aμ a ((copy.neg a).mp aa).1
  have et:PairTyped (M:=M) μ E:=by
    intro p pe
    obtain ⟨u,v,uv⟩:=copy.edgeRel p pe
    obtain ⟨ua,va,_⟩:=(copy.edge u v).mp ⟨p,uv,pe⟩
    exact ⟨u,aμ u ua,v,aμ v va,uv⟩
  have lt:LabelTyped (M:=M) w μ T:=by
    intro p pt
    obtain ⟨u,t,ut⟩:=copy.labelRel p pt
    obtain ⟨ua,tq,_⟩:=(copy.label u t).mp ⟨p,ut,pt⟩
    obtain ⟨n,nw,tf⟩:=(words t).mp tq
    exact ⟨u,aμ u ua,t,ut,n,nw,fn0_of_function_l K tf⟩
  have jt:PairTyped (M:=M) μ j:=by
    intro p pp
    obtain ⟨i,t,it⟩:=jf.1.1 p pp
    exact ⟨i,dm i (jf.input_mem_of_pairMember ⟨p,it,pp⟩),t,jf.output_mem_of_pairMember ⟨p,it,pp⟩,it⟩
  obtain ⟨O,Oe⟩:=KP.exists_empty K
  have ot:ResponseTyped (M:=M) w O:=fun x xo=>(Oe x xo).elim
  have od:=reg.isCardinal.1.mem dlam
  obtain ⟨P,H,n,bnd,ce,cl,cj,zs,co,_,on,ob,bd,seq,pk⟩:=
    rank_packet_exists Z hw inf.1.1 aμ nμ et lt jt ot od (od.mem zd)
  exact ⟨⟨μ,S,f,A,E,N,T,j,O,ce,cl,cj,zs,co,H,n,bnd,P,mlam,copy,roots,compose,pk,on,ob,bd,seq,
    pruned_rank_packet_cardinal_bound Z hw inf wμ aμ nμ dm zd seq pk⟩⟩

#print axioms pruned_prefix_code_exists
end UltimateL.RouteCol
