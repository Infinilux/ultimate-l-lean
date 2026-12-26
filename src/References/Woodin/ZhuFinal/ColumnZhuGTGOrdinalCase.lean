import ColumnZhuGTGActualJoint
import ColumnZhuCaptureOrdinalCoverage
import ColumnZhuSameLiteralRstar
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000

/-- The original stable minimum ordinal in the common-H extension
is a literal old ground ordinal. It is below the actual moved high
height, and it is counted in the ambient ZFC via the TRUE captured
domain, not via any purported countable-cover theorem. -/
theorem zhu_gtg_ordinal_case {w η C A D η0 P R L H:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (dt:M.TransitiveSet D)(high:ZhuHighRankPair CM S D)
    (B:ZhuCommonHighBackground CM high.old w η0 P R L H)
    (β:(ZhuBgExt CM B.B).Domain)(ob:(ZhuBgExt CM B.B).IsOrdinal β):
    ∃ β':M.Domain,B.B.e β=β'∧M.mem β' high.moved∧M.IsOrdinal β'∧
      M.CardinalLessOrEqual I β' w:=by
  let N:=ZhuBgModel CM B.B
  let NZ:=ZhuBgZF CM B.B
  let Q:N.Domain:=⟨P,B.B.qD⟩
  let U:N.Domain:=⟨R,B.B.rD⟩
  let G:=fun p:N.Domain=>M.mem p.val H
  let E:=ZhuBgExt CM B.B
  have gen:=((B.B.source.generic_code_l I Z.1 B.B.transitive (ZF.modelsKP NZ) Q U Q H).mp B.B.gset).2
  obtain ⟨b,bg⟩:=gen.inhabited
  obtain ⟨e,ck,full,inj,ords⟩:=check_map_ordinals_l B.B.order NZ gen bg
  obtain ⟨a,oa,ea⟩:=(ords β).mp ob
  have ckβ:Gval_d N Q U Q G a β:=
    (gval_check_map_l B.B.order NZ gen bg e ck a β).mpr ea
  have ba:=B.B.checks a β ckβ
  let EZ:=preserves_zf_l B.B.order NZ gen
  let i:FullMap E M:=⟨B.B.e,B.B.inj,B.B.full⟩
  have oe:M.IsOrdinal (B.B.e β):=(KP.kp_ord_image_l (ZF.modelsKP EZ) (ZF.modelsKP Z) i.map i.inj i.full).mp ob
  have oa0:M.IsOrdinal a.val:=ba ▸ oe
  have am:=ZhuHighRankPair.ordinal_coverage CM S hw dt high a.property oa0
  obtain ⟨f,fi⟩:=S.counted
  obtain ⟨g,gi⟩:=ZF.exists_inverseBijection Z I (S.F0iso.bijection_l (ZF.modelsKP Z))
  have w0c:=ZF.exists_compositionInjection Z I gi.1 fi
  have sub:M.MemberSubset a.val S.W0:=fun α ah=>S.W0tr _ (S.F0iso.function.bound_l high.oldEdge).2 _ (high.oldtr _ a.property _ ah)
  obtain ⟨h,hi⟩:=ZF.exists_inclusionInjection Z I sub
  obtain ⟨k,ki⟩:=w0c
  exact ⟨a.val,ba,am,oa0,ZF.exists_compositionInjection Z I hi ki⟩

#print axioms zhu_gtg_ordinal_case
end UltimateL.RouteCol
