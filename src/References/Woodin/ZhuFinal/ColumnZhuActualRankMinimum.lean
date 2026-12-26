import ColumnZhuRankStableSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 8500000
set_option maxRecDepth 5000

/-- Strict native rank stable minimum in a COUNTABLE actual ambient
model. The countability is used only for the genuine per-condition
generics, not for an ordinal-rank assumption. The fixed source
least trace supplies generic-real typing automatically. -/
theorem zhu_actual_rank_minimum {w m D c R:M.Domain}(hw:M.IsOmega w)(wm:M.mem w m)
    (reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(s:Smem_d I c D R)
    (NC:(smdl_structure_l I (R:=R) s.1.2.1).Models ZFC)
    (d:ZhuGTGGroundDeck (smdl_structure_l I (R:=R) s.1.2.1) (ZFC.models_zf_l NC))
    (cnt:∃f:Nat→M.Domain,Function.Surjective f)
    {β X:M.Domain}(bm:M.mem β D)
    (least:ZhuDeckLeast zhuCertTraceFormula
      (d.stable.image (ZFC.models_zf_l NC) Z (zhu_rank_include CM rank s)) β X):
    ∃b B,(zhu_rank_include CM rank s).map b=β∧(zhu_rank_include CM rank s).map B=X∧
      ZhuDeckLeast zhuCertTraceFormula d.stable b B:=by
  let N:=smdl_structure_l I (R:=R) s.1.2.1
  let NZ:=ZFC.models_zf_l NC
  let j:=zhu_rank_include CM rank s
  let d':=d.stable.image NZ Z j
  obtain ⟨f,sur⟩:=cnt
  have supply (q:M.Domain)(qp:Below_d M d'.P d'.L d'.P q d'.p):
      ∃v:ZhuRankJointGeneric NZ Z d.stable d' j,v.G' q∧∀p:N.Domain,v.G p↔v.G' (j.map p):=by
    obtain ⟨G,gen,qg⟩:=internal_generic_l d'.order f sur qp.1 qp.2.1
    have pg:=gen.upward q d'.p qg d'.pp qp.2.2
    obtain ⟨v,e1,e2⟩:=zhu_actual_rank_generic CM hw wm reg str rank s NC d gen pg
      (fun u e eg uv=>zhu_rank_source_name_real NZ Z j d least gen pg e eg uv)
    exact ⟨v,e1.symm ▸ qg,fun p=>by rw [e1,e2];rfl⟩
  have rr:ZhuRankRange Z j m D:=⟨rank,reg.isLimitOrdinal,fun a=>⟨fun h=>⟨⟨a,h⟩,rfl⟩,
      fun ⟨b,e⟩=>e ▸ b.property⟩⟩
  apply zhu_rank_stable_minimum NZ Z d.stable d' j rr rfl rfl rfl rfl _ _ bm least
  · intro q qp
    obtain ⟨v,qg,_⟩:=supply q qp
    exact ⟨v,qg⟩
  · intro q qp
    have q':Below_d M d'.P d'.L d'.P (j.map q) d'.p:=
      ⟨j.mem.mpr qp.1,fun eq=>qp.2.1 (j.inj eq),
        (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP NZ)) Z.1 ..).mp qp.2.2⟩
    obtain ⟨v,qg,read⟩:=supply (j.map q) q'
    exact ⟨v,(read q).mpr qg⟩
#print axioms zhu_actual_rank_minimum
end UltimateL.RouteCol
