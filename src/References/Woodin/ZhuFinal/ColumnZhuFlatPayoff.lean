import ColumnZhuFlatFamily
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 3500000

include Z W in
theorem zhu_flat_row_image (e:FullMap N M)
    {D U i C:N.Domain} (oD:N.IsOrdinal D) (h:ZhuFlatRow W D U i C):
    ZhuFlatRow Z (e.map D) (e.map U) (e.map i) (e.map C):=by
  refine ⟨e.mem.mpr h.1,fun a=>⟨?_,?_⟩⟩
  · intro ac
    obtain ⟨a',aC,rfl⟩:=(e.full C a).mp ac
    obtain ⟨aD,b,bu,ab⟩:=(h.2 a').mp aC
    exact ⟨e.mem.mpr aD,e.map b,e.mem.mpr bu,oc_pair_image_l W Z e.map e.inj e.full ab⟩
  · rintro ⟨aD,b,bu,ab⟩
    obtain ⟨a',ad,rfl⟩:=(e.full D a).mp aD
    obtain ⟨c,cab⟩:=oc_pair_exists_l I W (oD.mem h.1) (oD.mem ad)
    have eq:=oc_pair_unique_l J Z (oc_pair_image_l W Z e.map e.inj e.full cab) ab
    exact e.mem.mpr ((h.2 a').mpr ⟨ad,c,e.mem.mp (eq.symm ▸ bu),cab⟩)

include Z W in
theorem zhu_flat_row_down (e:FullMap N M)
    {D U i:N.Domain} {C:M.Domain} (oD:N.IsOrdinal D)
    (h:ZhuFlatRow Z (e.map D) (e.map U) (e.map i) C):
    ∃C₀,e.map C₀=C∧ZhuFlatRow W D U i C₀:=by
  have id:=e.mem.mp h.1
  obtainₛ C₀,cr:=⟪a∈D |∃b∈U,oc_pair_sat_l(i,a,b)⟫ using I
  have read:ZhuFlatRow W D U i C₀:=⟨id,cr⟩
  have im:=zhu_flat_row_image Z W e oD read
  exact ⟨C₀,Z.1.eq_of_same_members _ _ fun a=>(im.2 a).trans (h.2 a).symm,read⟩

include Z W in
theorem zhu_flat_pay_across (e:FullMap N M)
    (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {S x:N.Domain} {δ U F:M.Domain} (ord:M.IsOrdinal δ)
    (pack:VpPairPacket Z (e.map S) δ U)
    (read:∀i C,Rd_entry_d i C F↔ZhuFlatRow Z δ U i C)
    (φ:Formula 1 2) (cl:φ.FreeClosed):
    Formula.satisfies (⟨fun i=>[S,x].get i,fun _=>S⟩:Env N 2) (zhuFlatPay_m φ)↔
      ∃i C,Rd_entry_d i C F∧Formula.satisfies
        (⟨fun j=>[C,e.map x].get j,fun _=>C⟩:Env M 2) (vpPay_m φ):=by
  have transport (C:N.Domain):
      Formula.satisfies (⟨fun i=>[C,x].get i,fun _=>C⟩:Env N 2) (vpPay_m φ)↔
      Formula.satisfies (⟨fun i=>[e.map C,e.map x].get i,fun _=>e.map C⟩:Env M 2) (vpPay_m φ):=
    (vpPay_image Z W e allOrd φ cl _).trans (Formula.closed_env_l _ (vpPay_closed φ cl)
      (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  refine (zhu_flat_pay_native W φ cl S x).trans ⟨?_,?_⟩
  · rintro ⟨D,U₀,i,C,p,row,hit⟩
    obtain ⟨de,ue⟩:=vp_pair_packet_rows Z (vp_pair_packet_image Z W e p) pack
    have od:N.IsOrdinal D:=(KP.kp_ord_image_l k K e.map e.inj e.full).mpr (de.symm ▸ ord)
    have rr:=zhu_flat_row_image Z W e od row
    rw [de,ue] at rr
    exact ⟨e.map i,e.map C,(read _ _).mpr rr,(transport C).mp hit⟩
  · rintro ⟨i,C,ic,hit⟩
    obtain ⟨D,U₀,de,ue,p⟩:=vp_pair_packet_down Z W e allOrd (C:=S) pack
    have od:N.IsOrdinal D:=(KP.kp_ord_image_l k K e.map e.inj e.full).mpr (de.symm ▸ ord)
    have rr:ZhuFlatRow Z (e.map D) (e.map U₀) i C:=de.symm ▸ ue.symm ▸ (read i C).mp ic
    obtain ⟨i₀,_,rfl⟩:=(e.full D i).mp rr.1
    obtain ⟨C₀,ce,row⟩:=zhu_flat_row_down Z W e od rr
    exact ⟨D,U₀,i₀,C₀,p,row,(transport C₀).mpr (ce.symm ▸ hit)⟩

include Z in
theorem zhu_flat_payoff_exact {S x δ U F:M.Domain}
    (ord:M.IsOrdinal δ) (pack:VpPairPacket Z S δ U)
    (read:∀i C,Rd_entry_d i C F↔ZhuFlatRow Z δ U i C)
    (φ:Formula 1 2) (cl:φ.FreeClosed):
    Formula.satisfies (⟨fun i=>[S,x].get i,fun _=>S⟩:Env M 2) (vpPay_m (zhuFlatPay_m φ))↔
      ∃i C,Rd_entry_d i C F∧Formula.satisfies
        (⟨fun j=>[C,x].get j,fun _=>C⟩:Env M 2) (vpPay_m φ):=by
  obtain ⟨V,seed⟩:=seed_exists Z S x
  let L:=relativeModel Z V
  let W:=la_model_zf_l V Z seed.transitive
  let k:=ZF.modelsKP W
  let e:FullMap L M:=⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let S₀:L.Domain:=⟨S,seed.contains_left Z⟩
  let x₀:L.Domain:=⟨x,seed.contains_right Z⟩
  have allOrd:∀a,M.IsOrdinal a→∃b,L.IsOrdinal b∧e.map b=a:=fun a oa=>
    ⟨⟨a,la_ordinal_l V (ZF.models_kpi_l Z) seed.transitive oa⟩,
      (KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa,rfl⟩
  let ρ:Env M 2:=⟨fun i=>[S,x].get i,fun _=>S⟩
  let η:Env L 2:=⟨fun i=>[S₀,x₀].get i,fun _=>S₀⟩
  have p1: Formula.satisfies ρ (vpPay_m (zhuFlatPay_m φ))↔
      Formula.satisfies η (zhuFlatPay_m φ):=by
    refine (vpPay_read Z (zhuFlatPay_m φ) (zhuFlatPay_closed φ cl) ρ seed).trans ?_
    exact Formula.closed_env_l _ (zhuFlatPay_closed φ cl) (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  have ep:VpPairPacket Z (e.map S₀) δ U:=pack
  exact p1.trans (zhu_flat_pay_across Z W e allOrd (x:=x₀) ord ep read φ cl)

#print axioms zhu_flat_row_image
#print axioms zhu_flat_row_down
#print axioms zhu_flat_pay_across
#print axioms zhu_flat_payoff_exact
end UltimateL.RouteCol
