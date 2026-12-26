import ColumnZhuNpairPacket
import UBOrdinalFiniteTable
import UBOrdinalRecordDecode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
/-- A literal ordinal packet of the exact nested certificate tree and
the actual natural pairing graph. Every relative model with the
packet recovers the same node set, full finite-word space, all three
nested alphabets, and the same natural pairing graph. -/
theorem zhu_nested_cert_packet {w Λ P Q C F T NP one:M.Domain}
    (hw:M.IsOmega w) (ol:M.IsOrdinal Λ)
    (pp:M.IsCartesianProduct I P w Λ)(qp:M.IsCartesianProduct I Q w P)(cp:M.IsCartesianProduct I C w Q)
    (fs:Fseq_space_d I w C F)(tree:Tree_d F T)
    (np:Npair_d I w NP)(ow:M.mem one w):
    ∃S,(∀a,M.mem a S→M.IsOrdinal a)∧
      ∀x V,Seed (M:=M) S x V→
        La_d V w∧La_d V Λ∧La_d V P∧La_d V Q∧La_d V C∧La_d V F∧La_d V T∧La_d V NP∧La_d V one:=by
  obtain ⟨U,uo,uc⟩:=zhu_nested_tree_code Z hw ol pp qp cp fs tree.1
  obtain ⟨B,bo,bc⟩:=zhu_npair_code Z hw np
  let rows:Fin 3→M.Domain:=fun i=>[Λ,U,B].get i
  obtain ⟨S,H,n,bnd,so,nn,on,ob,hh,hf,hd,row,tab⟩:=
    ordinal_finite_table Z rows
      (Fin.cases (fun a ha=>ol.mem ha) (Fin.cases uo (Fin.cases bo (fun i=>i.elim0))))
  refine ⟨S,so,?_⟩
  intro x V seed
  let N:=relativeModel Z V
  let W:=la_model_zf_l V Z seed.transitive
  let j:=la_inner_l Z seed.transitive
  let e:FullMap N M:=⟨Subtype.val,j.inj,j.full⟩
  let J:=kp_pair_l (ZF.modelsKP W)
  let S₀:N.Domain:=⟨S,seed.contains_left Z⟩
  let w₀:N.Domain:=⟨w,la_ordinal_l V (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)⟩
  have hw₀:N.IsOmega w₀:=la_omega_l V Z seed.transitive hw
  obtain ⟨H₀,n₀,r,_,_,_,_,_,_,_,eq⟩:=
    ordinal_finite_table_decode Z W e j (C:=S₀) nn on ob hh hf hd row tab
  let Λ₀:=r 0
  let U₀:=r 1
  let B₀:=r 2
  have le:e.map Λ₀=Λ:=eq 0
  have ue:e.map U₀=U:=eq 1
  have be:e.map B₀=B:=eq 2
  have ol₀:N.IsOrdinal Λ₀:=(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (le.symm ▸ ol)
  obtain ⟨P₀,pp₀⟩:=ZF.exists_cartesianProduct W J w₀ Λ₀
  obtain ⟨Q₀,qp₀⟩:=ZF.exists_cartesianProduct W J w₀ P₀
  obtain ⟨C₀,cp₀⟩:=ZF.exists_cartesianProduct W J w₀ Q₀
  obtain ⟨F₀,fs₀⟩:=ZF.fseq_space_exists_l J W hw₀ C₀
  let id:FullMap M M:=⟨fun a=>a,fun _ _ h=>h,fun x y=>⟨fun h=>⟨y,h,rfl⟩,fun ⟨z,h,r⟩=>r ▸ h⟩⟩
  obtain ⟨T₀,te,_,ce,fe,pe,qe⟩:=zhu_nested_tree_decode Z W Z id e hw hw₀ ol ol₀
    pp qp cp pp₀ qp₀ cp₀ fs fs₀ rfl le.symm ue.symm tree uc
  obtain ⟨NP₀,ne⟩:=zhu_npair_code_decode Z W e hw₀ rfl np be bc
  have pe':P₀.val=P:=pe
  have qe':Q₀.val=Q:=qe
  have ce':C₀.val=C:=ce
  have fe':F₀.val=F:=fe
  have te':T₀.val=T:=te
  exact ⟨w₀.property,le ▸ Λ₀.property,pe' ▸ P₀.property,qe' ▸ Q₀.property,ce' ▸ C₀.property,
    fe' ▸ F₀.property,te' ▸ T₀.property,ne ▸ NP₀.property,
    la_ordinal_l V (ZF.models_kpi_l Z) seed.transitive ((hw.isOrdinal K).mem ow)⟩

#print axioms zhu_nested_cert_packet
end UltimateL.RouteCol
