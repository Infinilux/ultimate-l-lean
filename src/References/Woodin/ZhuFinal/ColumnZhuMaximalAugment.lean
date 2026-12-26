import ColumnZhuPairPacketImage
import UBMaximalTraceCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2300000

include Z in
theorem zhu_arbitrary_ordinal_pair {w S T:M.Domain}
    (hw:M.IsOmega w) (so:∀a,M.mem a S→M.IsOrdinal a) (to':∀a,M.mem a T→M.IsOrdinal a):
    ∃C,(∀a,M.mem a C→M.IsOrdinal a)∧VpPairPacket Z C S T:=by
  obtainₛ U,ur:=⟪S∪T⟫
  obtainₛ V,vr:=⟪U∪w⟫
  obtainₛ γ,gu:=⟪⋃V⟫
  have og:M.IsOrdinal γ:=Structure.IsOrdinal.of_union K gu
    (fun a av=>((vr a).mp av).elim (fun h=>((ur a).mp h).elim (so a) (to' a)) (fun aw=>(hw.isOrdinal K).mem aw))
  obtain ⟨γ',gs⟩:=KP.exists_successor K γ
  have og':M.IsOrdinal γ':=KP.successor_isOrdinal K og gs
  have bd a (av:M.mem a V):M.mem a γ':=by
    have oa:=((vr a).mp av).elim (fun h=>((ur a).mp h).elim (so a) (to' a)) (fun aw=>(hw.isOrdinal K).mem aw)
    have sub:M.MemberSubset a γ:=fun i ia=>(gu i).mpr ⟨a,av,ia⟩
    rcases KP.ordinal_trichotomy_l K oa og with eq|lt|gt
    · exact eq.symm ▸ gs.predecessor_mem
    · exact (gs a).mpr (.inl lt)
    · exact (KP.mem_irrefl_d K γ (sub γ gt)).elim
  obtain ⟨κ,hart⟩:=ZF.exists_hartogsNumber Z J γ'
  obtain ⟨id,ii,_⟩:=ZF.exists_identityBijection Z J γ'
  have gκ:M.mem γ' κ:=(hart.2 γ' og').mpr ⟨id,ii⟩
  have sb:M.MemberSubset S κ:=fun a aS=>hart.1.transitive γ' gκ a (bd a ((vr a).mpr (.inl ((ur a).mpr (.inl aS)))))
  have tb:M.MemberSubset T κ:=fun a aT=>hart.1.transitive γ' gκ a (bd a ((vr a).mpr (.inl ((ur a).mpr (.inr aT)))))
  have wb:M.MemberSubset w κ:=fun a aw=>hart.1.transitive γ' gκ a (bd a ((vr a).mpr (.inr aw)))
  have inf:M.IsInfiniteCardinal J w κ:=⟨hart.isCardinal Z J,ZF.exists_inclusionInjection Z J wb⟩
  obtain ⟨C,sub,pack⟩:=vp_pair_packet_bounded Z hw inf wb sb tb
  exact ⟨C,fun a ac=>hart.1.mem (sub a ac),pack⟩

include Z in
theorem zhu_pair_local_components {C S T x V:M.Domain}
    (pack:VpPairPacket Z C S T) (seed:Seed (M:=M) C x V):
    La_d V S∧La_d V T:=by
  let L:=relativeModel Z V
  let W:=la_model_zf_l V Z seed.transitive
  let k:=ZF.modelsKP W
  let e:FullMap L M:=⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let C₀:L.Domain:=⟨C,seed.contains_left Z⟩
  have allOrd:∀a,M.IsOrdinal a→∃b,L.IsOrdinal b∧e.map b=a:=fun a oa=>
    ⟨⟨a,la_ordinal_l V (ZF.models_kpi_l Z) seed.transitive oa⟩,
      (KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa,rfl⟩
  have ep:VpPairPacket Z (e.map C₀) S T:=pack
  obtain ⟨S₀,T₀,se,te,_⟩:=vp_pair_packet_down Z W e allOrd ep
  exact ⟨se ▸ S₀.property,te ▸ T₀.property⟩

include Z in
/-- Adding the independent certificate's ordinal code does not
change the original maximal seed's *real* domain on a true cone.
The old regular seed itself and the new certificate are present
literally in every enlarged local constructible model. -/
theorem zhu_maximal_augment {w R z S T:M.Domain}
    (real:Baire_d J w R) (so:∀a,M.mem a S→M.IsOrdinal a) (to':∀a,M.mem a T→M.IsOrdinal a)
    (max:∀P,(∀a,M.mem a P→M.IsOrdinal a)→∃c,M.mem c R∧∀x,M.mem x R→
      RelLe (M:=M) z c x→RelativeIncl (M:=M) R P S x):
    ∃C c,(∀a,M.mem a C→M.IsOrdinal a)∧VpPairPacket Z C S T∧M.mem c R∧
      (∀x V,Seed (M:=M) C x V→La_d V S∧La_d V T)∧
      ∀x,M.mem x R→RelLe (M:=M) z c x→∀y,M.mem y R→(RelLe C y x↔RelLe S y x):=by
  obtain ⟨C,co,pack⟩:=zhu_arbitrary_ordinal_pair Z real.1 so to'
  obtain ⟨c,cr,incl⟩:=max C co
  refine ⟨C,c,co,pack,cr,fun x V seed=>zhu_pair_local_components Z pack seed,?_⟩
  intro x xr cx y yr
  refine ⟨incl x xr cx y yr,?_⟩
  intro h
  obtain ⟨U,su⟩:=seed_exists Z S x
  obtain ⟨V,tv⟩:=seed_exists Z C x
  exact (rel_le_seed Z tv).mpr (seed_mono_both Z su (zhu_pair_local_components Z pack tv).1
    (tv.contains_right Z) tv.transitive ((rel_le_seed Z su).mp h))

#print axioms zhu_arbitrary_ordinal_pair
#print axioms zhu_pair_local_components
#print axioms zhu_maximal_augment
end UltimateL.RouteCol
