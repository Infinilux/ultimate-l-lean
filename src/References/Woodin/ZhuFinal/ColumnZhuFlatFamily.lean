import ColumnZhuCompleteDecomposition
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

set_predicate ZhuFlatRow / zhuFlatRow_m (D U i C) in M using J :=
  ⟪i∈D∧∀a,a∈C↔a∈D∧∃b∈U,oc_pair_sat_l(i,a,b)⟫

include Z in
theorem zhu_flat_family {w δ F P:M.Domain}
    (hw:M.IsOmega w) (card:M.IsInfiniteCardinal J w δ)
    (wδ:M.MemberSubset w δ)
    (ff:M.IsSetFunctionFromTo J F δ P)
    (small:∀i C,Rd_entry_d i C F→M.MemberSubset C δ):
    ∃S U,M.MemberSubset S δ∧M.MemberSubset U δ∧VpPairPacket Z S δ U∧
      ∀i C,Rd_entry_d i C F↔ZhuFlatRow Z δ U i C:=by
  obtainₛ U,ur:=⟪b∈δ |∃i∈δ,∃C,rd_entry0_sat_l(i,C,F)∧∃a∈C,oc_pair_sat_l(i,a,b)⟫ using J
  have ud:M.MemberSubset U δ:=fun b bu=>((ur b).mp bu).1
  have law i C (ic:Rd_entry_d i C F):ZhuFlatRow Z δ U i C:=by
    have id:=ff.input_mem_of_pairMember ic
    refine ⟨id,fun a=>⟨?_,?_⟩⟩
    · intro ac
      have ad:=small i C ic a ac
      obtain ⟨b,ib⟩:=oc_pair_exists_l J Z (card.1.1.mem id) (card.1.1.mem ad)
      exact ⟨ad,b,(ur b).mpr ⟨pruned_cardinal_pair_closed Z hw card id ad ib,i,id,C,ic,a,ac,ib⟩,ib⟩
    · rintro ⟨ad,b,bu,ib⟩
      obtain ⟨_,j,jd,D,jD,a',aD,jb⟩:=(ur b).mp bu
      obtain ⟨rfl,rfl⟩:=oc_pair_injective_l J Z ib jb
      exact (ff.1.2 _ _ _ jD ic) ▸ aD
  have read i C:Rd_entry_d i C F↔ZhuFlatRow Z δ U i C:=by
    refine ⟨law i C,?_⟩
    intro h
    obtain ⟨D,_,iD⟩:=ff.2.2 i h.1
    have eq:C=D:=Z.1.eq_of_same_members _ _ fun a=>(h.2 a).trans ((law i D iD).2 a).symm
    exact eq.symm ▸ iD
  obtain ⟨S,sd,pack⟩:=vp_pair_packet_bounded Z hw card wδ (fun a h=>h) ud
  exact ⟨S,U,sd,ud,pack,read⟩

noncomputable def zhuFlatPay_m (φ:Formula 1 2):Formula 1 2:=
  .existsE (.existsE (.existsE (.existsE (.conj
    (vpPairPacket_m (.bound 4) (.bound 3) (.bound 2))
    (.conj (zhuFlatRow_m (.bound 3) (.bound 2) (.bound 1) .newest)
      ((vpPay_m φ).bind (fun i=>[.newest,.bound 5].get i)))))))

theorem zhuFlatPay_closed (φ:Formula 1 2) (cl:φ.FreeClosed):(zhuFlatPay_m φ).FreeClosed:=by
  exact ⟨vpPairPacket_m_freeClosed _ _ _ rfl rfl rfl,
    zhuFlatRow_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))) _).mpr (vpPay_closed φ cl)⟩

include Z in
theorem zhu_flat_pay_native (φ:Formula 1 2) (cl:φ.FreeClosed) (S x:M.Domain):
    Formula.satisfies (⟨fun i=>[S,x].get i,fun _=>S⟩:Env M 2) (zhuFlatPay_m φ)↔
    ∃D U i C,VpPairPacket Z S D U∧ZhuFlatRow Z D U i C∧
      Formula.satisfies (⟨fun j=>[C,x].get j,fun _=>C⟩:Env M 2) (vpPay_m φ):=by
  simp only [zhuFlatPay_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_bind]
  refine exists_congr fun D=>exists_congr fun U=>exists_congr fun i=>exists_congr fun C=>?_
  apply and_congr (vpPairPacket_sat_l Z K Z.1 _ _ _ _)
  apply and_congr (zhuFlatRow_sat_l Z Z.1 _ _ _ _ _)
  exact Formula.closed_env_l _ (vpPay_closed φ cl) (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))

#print axioms zhu_flat_family
#print axioms zhuFlatPay_closed
#print axioms zhu_flat_pay_native
end UltimateL.RouteCol
