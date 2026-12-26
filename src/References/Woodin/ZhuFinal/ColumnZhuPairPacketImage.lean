import ColumnZhuPairPacket
import UBBooleanSplitImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 3000000

include Z W in
theorem vp_pair_packet_image (e:FullMap N M) {C S T:N.Domain}
    (p:VpPairPacket W C S T):VpPairPacket Z (e.map C) (e.map S) (e.map T) := by
  obtain ⟨z,o,ze,os,so,to,p⟩:=p
  have ze':∀u,¬M.mem u (e.map z):=fun u h=>by
    obtain ⟨v,vz,_⟩:=(e.full z u).mp h
    exact ze v vz
  have ord (A:N.Domain) (ao:∀a,N.mem a A→N.IsOrdinal a):∀a,M.mem a (e.map A)→M.IsOrdinal a:=by
    intro a aa
    obtain ⟨u,ua,rfl⟩:=(e.full A a).mp aa
    exact (KP.kp_ord_image_l k K e.map e.inj e.full).mp (ao u ua)
  refine ⟨e.map z,e.map o,ze',image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 os,ord S so,ord T to,fun c=>⟨?_,?_⟩⟩
  · intro cc
    obtain ⟨b,bc,rfl⟩:=(e.full C c).mp cc
    rcases (p b).mp bc with h|h
    · obtain ⟨a,aa,ac⟩:=h
      exact .inl ⟨e.map a,e.mem.mpr aa,oc_pair_image_l W Z e.map e.inj e.full ac⟩
    · obtain ⟨a,aa,ac⟩:=h
      exact .inr ⟨e.map a,e.mem.mpr aa,oc_pair_image_l W Z e.map e.inj e.full ac⟩
  · intro h
    rcases h with ⟨a,aa,ac⟩|⟨a,aa,ac⟩
    · obtain ⟨b,bb,rfl⟩:=(e.full S a).mp aa
      obtain ⟨d,dc⟩:=oc_pair_exists_l I W (Structure.IsOrdinal.of_no_members ze) (so b bb)
      exact (oc_pair_unique_l J Z (oc_pair_image_l W Z e.map e.inj e.full dc) ac) ▸ e.mem.mpr ((p d).mpr (.inl ⟨b,bb,dc⟩))
    · obtain ⟨b,bb,rfl⟩:=(e.full T a).mp aa
      obtain ⟨d,dc⟩:=oc_pair_exists_l I W (KP.successor_isOrdinal k (Structure.IsOrdinal.of_no_members ze) os) (to b bb)
      exact (oc_pair_unique_l J Z (oc_pair_image_l W Z e.map e.inj e.full dc) ac) ▸ e.mem.mpr ((p d).mpr (.inr ⟨b,bb,dc⟩))

include Z W in
theorem vp_pair_packet_down (e:FullMap N M) (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {C:N.Domain} {S T:M.Domain} (p:VpPairPacket Z (e.map C) S T):
    ∃ S₀ T₀,e.map S₀=S∧e.map T₀=T∧VpPairPacket W C S₀ T₀ := by
  obtain ⟨z,o,ze,os,so,to,read⟩:=p
  obtain ⟨z₀,zz⟩:=KP.exists_empty k
  obtain ⟨o₀,oo⟩:=KP.exists_successor k z₀
  have zEq:e.map z₀=z:=Z.1.eq_of_same_members _ _ (fun a=>iff_of_false (fun h=>by
    obtain ⟨b,bz,_⟩:=(e.full z₀ a).mp h
    exact zz b bz) (ze a))
  have oEq:e.map o₀=o:=(zEq ▸ image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 oo).eq Z.1 os
  have oz:N.IsOrdinal z₀:=Structure.IsOrdinal.of_no_members zz
  have ooOrd:=KP.successor_isOrdinal k oz oo
  have zne:z≠o:=fun h=>ze z (h.symm ▸ os.predecessor_mem)
  obtainₛ U,ur:=⟪S∪T⟫
  obtainₛ b,bu:=⟪⋃U⟫
  have ob:M.IsOrdinal b:=Structure.IsOrdinal.of_union K bu
    (fun a au=>((ur a).mp au).elim (so a) (to a))
  obtain ⟨ν,νs⟩:=KP.exists_successor K b
  have oν:=KP.successor_isOrdinal K ob νs
  have bound (a:M.Domain) (au:M.mem a U) : M.mem a ν := by
    have oa:=((ur a).mp au).elim (so a) (to a)
    have sb:M.MemberSubset a b:=fun x xa=>(bu x).mpr ⟨a,au,xa⟩
    rcases KP.ordinal_trichotomy_l K oa ob with eq|lt|gt
    · exact eq.symm ▸ νs.predecessor_mem
    · exact (νs a).mpr (.inl lt)
    · exact (KP.mem_irrefl_d K b (sb b gt)).elim
  obtain ⟨ν₀,on,νEq⟩:=allOrd ν oν
  obtainₛ S₀,sr:=⟪a∈ν₀ | ∃c∈C,oc_pair_sat_l(z₀,a,c)⟫ using I
  obtainₛ T₀,tr:=⟪a∈ν₀ | ∃c∈C,oc_pair_sat_l(o₀,a,c)⟫ using I
  have readS:e.map S₀=S:=by
    apply Z.1.eq_of_same_members
    intro a
    constructor
    · intro aa
      obtain ⟨u,us,rfl⟩:=(e.full S₀ a).mp aa
      obtain ⟨_,c,cc,uc⟩:=(sr u).mp us
      have up:Oc_pair_d J z (e.map u) (e.map c):=zEq ▸ oc_pair_image_l W Z e.map e.inj e.full uc
      rcases (read (e.map c)).mp (e.mem.mpr cc) with ⟨v,vs,vc⟩|⟨v,vt,vc⟩
      · exact (oc_pair_injective_l J Z up vc).2.symm ▸ vs
      · exact (zne (oc_pair_injective_l J Z up vc).1).elim
    · intro aa
      obtain ⟨u,un,rfl⟩:=(e.full ν₀ a).mp (νEq.symm ▸ bound a ((ur a).mpr (.inl aa)))
      obtain ⟨c,cp⟩:=oc_pair_exists_l I W oz (on.mem un)
      exact e.mem.mpr ((sr u).mpr ⟨un,c,e.mem.mp ((read (e.map c)).mpr
        (.inl ⟨e.map u,aa,zEq ▸ oc_pair_image_l W Z e.map e.inj e.full cp⟩)),cp⟩)
  have readT:e.map T₀=T:=by
    apply Z.1.eq_of_same_members
    intro a
    constructor
    · intro aa
      obtain ⟨u,us,rfl⟩:=(e.full T₀ a).mp aa
      obtain ⟨_,c,cc,uc⟩:=(tr u).mp us
      have up:Oc_pair_d J o (e.map u) (e.map c):=oEq ▸ oc_pair_image_l W Z e.map e.inj e.full uc
      rcases (read (e.map c)).mp (e.mem.mpr cc) with ⟨v,vs,vc⟩|⟨v,vt,vc⟩
      · exact (zne (oc_pair_injective_l J Z up vc).1.symm).elim
      · exact (oc_pair_injective_l J Z up vc).2.symm ▸ vt
    · intro aa
      obtain ⟨u,un,rfl⟩:=(e.full ν₀ a).mp (νEq.symm ▸ bound a ((ur a).mpr (.inr aa)))
      obtain ⟨c,cp⟩:=oc_pair_exists_l I W ooOrd (on.mem un)
      exact e.mem.mpr ((tr u).mpr ⟨un,c,e.mem.mp ((read (e.map c)).mpr
        (.inr ⟨e.map u,aa,oEq ▸ oc_pair_image_l W Z e.map e.inj e.full cp⟩)),cp⟩)
  refine ⟨S₀,T₀,readS,readT,z₀,o₀,zz,oo,fun a aa=>on.mem ((sr a).mp aa).1,
    fun a aa=>on.mem ((tr a).mp aa).1,fun c=>⟨?_,?_⟩⟩
  · intro cc
    rcases (read (e.map c)).mp (e.mem.mpr cc) with ⟨a,aa,ac⟩|⟨a,aa,ac⟩
    · obtain ⟨u,us,rfl⟩:=(e.full S₀ a).mp (readS.symm ▸ aa)
      obtain ⟨d,dc⟩:=oc_pair_exists_l I W oz (on.mem ((sr u).mp us).1)
      have up:Oc_pair_d J z (e.map u) (e.map d):=zEq ▸ oc_pair_image_l W Z e.map e.inj e.full dc
      obtain rfl:=e.inj (oc_pair_unique_l J Z up ac)
      exact .inl ⟨u,us,dc⟩
    · obtain ⟨u,us,rfl⟩:=(e.full T₀ a).mp (readT.symm ▸ aa)
      obtain ⟨d,dc⟩:=oc_pair_exists_l I W ooOrd (on.mem ((tr u).mp us).1)
      have up:Oc_pair_d J o (e.map u) (e.map d):=oEq ▸ oc_pair_image_l W Z e.map e.inj e.full dc
      obtain rfl:=e.inj (oc_pair_unique_l J Z up ac)
      exact .inr ⟨u,us,dc⟩
  · rintro (⟨a,aa,ac⟩|⟨a,aa,ac⟩)
    · obtain ⟨_,c',cc',ac'⟩:=(sr a).mp aa
      exact (oc_pair_unique_l I W ac' ac) ▸ cc'
    · obtain ⟨_,c',cc',ac'⟩:=(tr a).mp aa
      exact (oc_pair_unique_l I W ac' ac) ▸ cc'

#print axioms vp_pair_packet_image
#print axioms vp_pair_packet_down
end UltimateL.RouteCol
