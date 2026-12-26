import ColumnPrunedCardinalPair
import UBOrdinalFiniteTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2700000

set_predicate VpPairPacket / vpPairPacket_m (C S T) in M using I :=
  ⟪∃ z o,(∀u,u∉z)∧Formula.satisfies_isSuccessor_iff(o,z)∧
    (∀a∈S,KP.ord0_sat_l(a))∧(∀a∈T,KP.ord0_sat_l(a))∧
    ∀ c,c∈C↔((∃a∈S,oc_pair_sat_l(z,a,c))∨(∃a∈T,oc_pair_sat_l(o,a,c)))⟫

include Z in
theorem vp_pair_packet_unique {C C' S T:M.Domain}
    (p:VpPairPacket Z C S T) (q:VpPairPacket Z C' S T):C=C' := by
  obtain ⟨z,o,ze,os,_,_,p⟩:=p
  obtain ⟨z',o',ze',os',_,_,q⟩:=q
  obtain rfl:=Z.1.eq_of_same_members z z' fun a=>iff_of_false (ze a) (ze' a)
  obtain rfl:=os.eq Z.1 os'
  exact Z.1.eq_of_same_members _ _ fun c=>(p c).trans (q c).symm

include Z in
theorem vp_pair_packet_rows {C S T S' T':M.Domain}
    (p:VpPairPacket Z C S T) (q:VpPairPacket Z C S' T'):S=S'∧T=T' := by
  obtain ⟨z,o,ze,os,so,to,p⟩:=p
  obtain ⟨z',o',ze',os',so',to',q⟩:=q
  obtain rfl:=Z.1.eq_of_same_members z z' fun a=>iff_of_false (ze a) (ze' a)
  obtain rfl:=os.eq Z.1 os'
  have oz:M.IsOrdinal z:=Structure.IsOrdinal.of_no_members ze
  have oo:=KP.successor_isOrdinal K oz os
  have zno:z≠o:=fun e=>ze z (e.symm ▸ os.predecessor_mem)
  have sno:o≠z:=Ne.symm zno
  refine ⟨Z.1.eq_of_same_members _ _ (fun a=>⟨?_,?_⟩),Z.1.eq_of_same_members _ _ (fun a=>⟨?_,?_⟩)⟩
  · intro aa
    obtain ⟨c,cc⟩:=oc_pair_exists_l I Z oz (so a aa)
    rcases (q c).mp ((p c).mpr (.inl ⟨a,aa,cc⟩)) with ⟨b,bb,bc⟩|⟨b,bb,bc⟩
    · exact (oc_pair_injective_l I Z cc bc).2.symm ▸ bb
    · exact (zno (oc_pair_injective_l I Z cc bc).1).elim
  · intro aa
    obtain ⟨c,cc⟩:=oc_pair_exists_l I Z oz (so' a aa)
    rcases (p c).mp ((q c).mpr (.inl ⟨a,aa,cc⟩)) with ⟨b,bb,bc⟩|⟨b,bb,bc⟩
    · exact (oc_pair_injective_l I Z cc bc).2.symm ▸ bb
    · exact (zno (oc_pair_injective_l I Z cc bc).1).elim
  · intro aa
    obtain ⟨c,cc⟩:=oc_pair_exists_l I Z oo (to a aa)
    rcases (q c).mp ((p c).mpr (.inr ⟨a,aa,cc⟩)) with ⟨b,bb,bc⟩|⟨b,bb,bc⟩
    · exact (sno (oc_pair_injective_l I Z cc bc).1).elim
    · exact (oc_pair_injective_l I Z cc bc).2.symm ▸ bb
  · intro aa
    obtain ⟨c,cc⟩:=oc_pair_exists_l I Z oo (to' a aa)
    rcases (p c).mp ((q c).mpr (.inr ⟨a,aa,cc⟩)) with ⟨b,bb,bc⟩|⟨b,bb,bc⟩
    · exact (sno (oc_pair_injective_l I Z cc bc).1).elim
    · exact (oc_pair_injective_l I Z cc bc).2.symm ▸ bb

include Z in
theorem vp_pair_packet_bounded {w μ S T:M.Domain}
    (hw:M.IsOmega w) (inf:M.IsInfiniteCardinal I w μ) (wμ:M.MemberSubset w μ)
    (ss:M.MemberSubset S μ) (ts:M.MemberSubset T μ):
    ∃ C,M.MemberSubset C μ∧VpPairPacket Z C S T := by
  obtain ⟨z,ze,zw⟩:=hw.1.1
  obtain ⟨o,os,ow⟩:=hw.1.2 z zw
  obtainₛ C,cr:=⟪c∈μ | (∃a∈S,oc_pair_sat_l(z,a,c))∨(∃a∈T,oc_pair_sat_l(o,a,c))⟫ using I
  refine ⟨C,fun c cc=>((cr c).mp cc).1,z,o,ze,os,
    fun a ha=>inf.1.1.mem (ss a ha),fun a ha=>inf.1.1.mem (ts a ha),fun c=>(cr c).trans ⟨And.right,?_⟩⟩
  intro h
  refine ⟨?_,h⟩
  rcases h with ⟨a,aa,ac⟩|⟨a,aa,ac⟩
  · exact pruned_cardinal_pair_closed Z hw inf (wμ z zw) (ss a aa) ac
  · exact pruned_cardinal_pair_closed Z hw inf (wμ o ow) (ts a aa) ac

include Z in
theorem vp_pair_packet_family {w δ X FS FT P Q:M.Domain}
    (hw:M.IsOmega w) (lim:M.IsLimitCardinal I δ) (wd:M.mem w δ)
    (fs:M.IsSetFunctionFromTo I FS X P) (ft:M.IsSetFunctionFromTo I FT X Q)
    (smallS:∀i S,Rd_entry_d i S FS→∃a,M.mem a δ∧M.MemberSubset S a)
    (smallT:∀i T,Rd_entry_d i T FT→∃a,M.mem a δ∧M.MemberSubset T a):
    ∃ H V,M.IsSetFunctionFromTo I H X V∧
      (∀i C,Rd_entry_d i C H→∃ν,M.mem ν δ∧M.MemberSubset C ν)∧
      ∀i S T C,Rd_entry_d i S FS→Rd_entry_d i T FT→Rd_entry_d i C H→VpPairPacket Z C S T := by
  obtainₛ V,pow:=⟪𝒫(δ)⟫
  have existsCode i (iX:M.mem i X):∃C S T ν,Rd_entry_d i S FS∧Rd_entry_d i T FT∧M.mem ν δ∧
      M.MemberSubset C ν∧VpPairPacket Z C S T := by
    obtain ⟨S,_,is⟩:=fs.2.2 i iX
    obtain ⟨T,_,it⟩:=ft.2.2 i iX
    obtain ⟨a,ad,sa⟩:=smallS i S is
    obtain ⟨b,bd,tb⟩:=smallT i T it
    obtain ⟨m,hm⟩:=Structure.IsOrdinalMaximum.exists_of_mem Z.1 lim.1.1 ad bd
    have md:=hm.mem ad bd
    obtain ⟨n,hn⟩:=Structure.IsOrdinalMaximum.exists_of_mem Z.1 lim.1.1 md wd
    obtain ⟨ν,νd,nc,nν⟩:=lim.2 n (hn.mem md wd)
    have mn:=hn.left_mem_or_eq
    have wn:=hn.right_mem_or_eq
    have an: M.mem a ν ∨ a=n:=by
      have aν:=hm.left_mem_or_eq.elim
        (fun am=>mn.elim (fun mN=>nc.1.transitive n nν a ((lim.1.1.mem (hn.mem md wd)).transitive m mN a am)) (fun em=>nc.1.transitive n nν _ (em ▸ am)))
        (fun e=>e ▸ mn.elim (fun mn=>nc.1.transitive n nν _ mn) (fun em=>em.symm ▸ nν))
      exact .inl aν
    have bν:=hm.right_mem_or_eq.elim
      (fun bm=>mn.elim (fun mN=>nc.1.transitive n nν b ((lim.1.1.mem (hn.mem md wd)).transitive m mN b bm)) (fun em=>nc.1.transitive n nν _ (em ▸ bm)))
      (fun e=>e ▸ mn.elim (fun mn=>nc.1.transitive n nν _ mn) (fun em=>em.symm ▸ nν))
    have aν:=an.elim id (fun e=>e.symm ▸ nν)
    have wν:=wn.elim (fun wn=>nc.1.transitive n nν _ wn) (fun e=>e.symm ▸ nν)
    have inf:M.IsInfiniteCardinal I w ν:=⟨nc,ZF.exists_inclusionInjection Z I (nc.1.transitive.memberSubset wν)⟩
    obtain ⟨C,cν,pc⟩:=vp_pair_packet_bounded Z hw inf (nc.1.transitive.memberSubset wν)
      (fun x xS=>nc.1.transitive a aν x (sa x xS)) (fun x xT=>nc.1.transitive b bν x (tb x xT))
    exact ⟨C,S,T,ν,is,it,νd,cν,pc⟩
  obtainₛ (point) H,hf,hr:=⟪i∈X ↦ C∈V | ∃S T,rd_entry0_sat_l(i,S,FS)∧rd_entry0_sat_l(i,T,FT)∧VpPairPacket(C,S,T)⟫ using I
  case value =>
    intro i ix
    obtain ⟨C,S,T,ν,is,it,νd,cν,pc⟩:=existsCode i ix
    refine ⟨C,(pow C).mpr (fun a ac=>lim.1.1.transitive ν νd a (cν a ac)),⟨S,T,is,it,pc⟩,?_⟩
    rintro C' ⟨S',T',is',it',pc'⟩
    obtain rfl:=fs.1.2 _ _ _ is is'
    obtain rfl:=ft.1.2 _ _ _ it it'
    exact vp_pair_packet_unique Z pc pc'
  refine ⟨H,V,hf,?_,?_⟩
  · intro i C ic
    obtain ⟨C',S,T,ν,is,it,νd,cν,pc⟩:=existsCode i (hf.input_mem_of_pairMember ic)
    obtain ⟨_,S',T',is',it',pc'⟩:=(hr i C).mp ic
    obtain rfl:=fs.1.2 _ _ _ is is'
    obtain rfl:=ft.1.2 _ _ _ it it'
    exact ⟨ν,νd, (vp_pair_packet_unique Z pc pc') ▸ cν⟩
  · intro i S T C is it ic
    obtain ⟨_,S',T',is',it',pc'⟩:=(hr i C).mp ic
    obtain rfl:=fs.1.2 _ _ _ is is'
    obtain rfl:=ft.1.2 _ _ _ it it'
    exact pc'

#print axioms vp_pair_packet_unique
#print axioms vp_pair_packet_rows
#print axioms vp_pair_packet_bounded
#print axioms vp_pair_packet_family
end UltimateL.RouteCol
