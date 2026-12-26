import PresentedCountableOrder
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate IndexedNormValue / indexedNormValue_m (S N i x a) in M using J :=
  ⟪∃ η k F Y,rd_entry0_sat_l(i,η,S) ∧ rd_entry0_sat_l(i,k,N) ∧
    kpair0_sat_l(k,F,Y) ∧ rd_entry0_sat_l(x,a,F)⟫

structure IndexedNormRow (w R θ S N i η F Y:M.Domain):Prop where
  index:Rd_entry_d i η S
  packet:∃ p,Rd_entry_d i p N∧J.Codes p F Y
  fn:M.IsSetFunctionFromTo J F R η
  onto:M.IsSetSurjectiveOnto J F R η
  pres:GhPresented Z w R θ Y
  test:∀ t,M.mem t R→∀ x,M.mem x R→∀ y,M.mem y R→GhSplit Z w t x y→(M.mem t Y↔GhRankLt (M:=M) η F x y)

theorem indexed_norm_row {w R θ κ S N i:M.Domain}
    (_sf:M.IsSetFunctionFromTo J S w κ) (ns:CountableNorms Z w R θ S N)
    (iw:M.mem i w): ∃ η F Y,IndexedNormRow Z w R θ S N i η F Y := by
  obtain ⟨p,ip⟩:=(ns.domain i).mp iw
  obtain ⟨η,F,Y,ia,pk,ff,fo,yp,yr⟩:=ns.read i p ip
  exact ⟨η,F,Y,ia,⟨p,ip,pk⟩,ff,fo,yp,yr⟩

theorem indexed_value_read {w R θ κ S N i η F Y x a:M.Domain}
    (_sf:M.IsSetFunctionFromTo J S w κ) (ns:CountableNorms Z w R θ S N)
    (row:IndexedNormRow Z w R θ S N i η F Y):
    IndexedNormValue (M:=M) S N i x a↔Rd_entry_d x a F := by
  obtain ⟨p,ip,pcode⟩:=row.packet
  constructor
  · rintro ⟨ξ,k,G,H,ie,ik,kcode,xa⟩
    obtain rfl:=ns.fn.2 i p k ip ik
    obtain ⟨rfl,rfl⟩:=J.injective pcode kcode
    exact xa
  · intro xa
    exact ⟨η,p,F,Y,row.index,ip,pcode,xa⟩

set_predicate SumNormValue / sumNormValue_m (w z S N p b) in M using Z, Z.1, J :=
  ⟪∃ u v i a,GhSplit(w,p,u,v)∧rd_entry0_sat_l(z,i,u)∧
    IndexedNormValue(S,N,i,v,a)∧kpair0_sat_l(b,a,i)⟫

theorem sum_value_map {w R θ κ S N B E z:M.Domain}
    (real:Baire_d J w R) (sf:M.IsSetFunctionFromTo J S w κ)
    (ns:CountableNorms Z w R θ S N) (sum:NormSum Z w κ S B E)
    (zw:M.mem z w) :
    ∃ G,M.IsSetFunctionFromTo J G R B∧M.IsSetSurjectiveOnto J G R B∧
      (∀ p b,Rd_entry_d p b G↔M.mem p R∧SumNormValue Z w z S N p b) := by
  obtain ⟨l,r,co,spl⟩:=gh_coordinates_split Z real
  obtainₛ (point) G,gf,read:=⟪p∈R ↦ b∈B | SumNormValue(w,z,S,N,p,b)⟫ using J
  case value =>
    intro p pr
    have pf:=fn0_of_function_l K ((real.2 p).mp pr)
    have lf:=co.1.2.2 p pf
    have rf:=co.2.1.2.2 p pf
    obtain ⟨i,iw,zi⟩:=lf.2.1 z zw
    obtain ⟨η,F,Y,row⟩:=indexed_norm_row Z sf ns iw
    obtain ⟨a,ae,xa⟩:=row.fn.2.2 (r p) ((real.2 _).mpr (fn0_function_l K rf))
    obtain ⟨b,bcode⟩:=J.total a i
    refine ⟨b,(sum.carrier b).mpr ⟨i,a,η,iw,row.index,ae,bcode⟩,
      ⟨l p,r p,i,a,spl p pf,zi,(indexed_value_read Z sf ns row).mpr xa,bcode⟩,?_⟩
    intro c
    rintro ⟨u,v,j,d,hs,zj,vd,ccode⟩
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl p pf) hs
    obtain rfl:=(fn0_function_l K lf).1.2 z i j zi zj
    obtain rfl:=row.fn.1.2 _ _ _ xa ((indexed_value_read Z sf ns row).mp vd)
    exact J.unique bcode ccode
  refine ⟨G,gf,?_,read⟩
  intro b bb
  obtain ⟨i,a,η,iw,ie,ae,bcode⟩:=(sum.carrier b).mp bb
  obtain ⟨ξ,F,Y,row⟩:=indexed_norm_row Z sf ns iw
  obtain rfl:=sf.1.2 _ _ _ ie row.index
  obtain ⟨v,vr,va⟩:=row.onto a ae
  obtain ⟨u,uf,ul⟩:=fn0_constant_l K (A:=w) iw
  have ur:=(real.2 u).mpr (fn0_function_l K uf)
  obtain ⟨p,pr,hs⟩:=gh_split_pair Z real ur vr
  exact ⟨p,pr,(read p b).mpr ⟨pr,u,v,i,a,hs,(ul z i).mpr ⟨zw,rfl⟩,
    (indexed_value_read Z sf ns row).mpr va,bcode⟩⟩

#print axioms indexed_norm_row
#print axioms indexed_value_read
#print axioms sum_value_map
end UltimateL.RouteUniform
