import ColumnInputBranchReflect
import ColumnSmallTreeShape
import ColumnRealHCZF
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.RouteUniform UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

/-- Preserve a genuine ordinal-word tree and both true digit clocks
in a single ordinal-set parameter. No alphabet bound by presented
ordinals is required for this capture. -/
theorem vp_tree_clock_ordinal_packet {w α Q F T L H:M.Domain}
    (hw:M.IsOmega w) (oa:M.IsOrdinal α)
    (pq:M.IsCartesianProduct J Q w α) (fs:Fseq_space_d J w Q F) (tr:Tree_d F T)
    (lf:Fn0_d w w L) (hf:Fn0_d w w H):
    ∃ P,(∀a,M.mem a P→M.IsOrdinal a)∧∀ x S,Seed (M:=M) P x S→
      La_d S Q∧La_d S T∧La_d S L∧La_d S H := by
  have ow:=hw.isOrdinal K
  obtain ⟨κ,kc,wk,ak⟩:∃ κ,M.IsCardinal J κ∧M.mem w κ∧M.mem α κ:=by
    rcases KP.ordinal_trichotomy_l K ow oa with rfl|wa|aw
    · obtain ⟨κ,kc,ak⟩:=ZF.exists_cardinalAbove Z J oa
      exact ⟨κ,kc,ak,ak⟩
    · obtain ⟨κ,kc,ak⟩:=ZF.exists_cardinalAbove Z J oa
      exact ⟨κ,kc,kc.1.transitive α ak w wa,ak⟩
    · obtain ⟨κ,kc,wk⟩:=ZF.exists_cardinalAbove Z J ow
      exact ⟨κ,kc,wk,kc.1.transitive w wk α aw⟩
  have sw:=kc.1.transitive.memberSubset wk
  have ka:=kc.1.transitive.memberSubset ak
  have inf:M.IsInfiniteCardinal J w κ:=⟨kc,ZF.exists_inclusionInjection Z J sw⟩
  obtain ⟨C,ct,cs,qc,tc,_⟩:=small_tree_envelope Z hw inf sw ka pq fs tr
  obtain ⟨D,d,dt,ld,df,di⟩:=actual_real_hc_zf Z hw lf
  obtain ⟨E,k,et,he,kf,ki⟩:=actual_real_hc_zf Z hw hf
  have ds:M.CardinalLessOrEqual J D w:=⟨d,fn0_function_l K df,fun a b i ai bi=>di a (df.bound_l ai).1 b (df.bound_l bi).1 i (df.bound_l ai).2 ai bi⟩
  have es:M.CardinalLessOrEqual J E w:=⟨k,fn0_function_l K kf,fun a b i ai bi=>ki a (kf.bound_l ai).1 b (kf.bound_l bi).1 i (kf.bound_l ai).2 ai bi⟩
  obtainₛ X,un:=⟪C ∪ D⟫
  obtainₛ Y,un':=⟪X ∪ E⟫
  have dx:M.CardinalLessOrEqual J D κ:=ZF.exists_compositionInjection Z J ds.choose_spec inf.2.choose_spec
  have ex:M.CardinalLessOrEqual J E κ:=ZF.exists_compositionInjection Z J es.choose_spec inf.2.choose_spec
  have xs:=ZF.infinite_union_two_l J Z hw inf cs dx un
  have ys:=ZF.infinite_union_two_l J Z hw inf xs ex un'
  have yt:M.TransitiveSet Y:=fun a ay b ba=>(un' b).mpr (((un' a).mp ay).elim
    (fun ax=>.inl ((un b).mpr (((un a).mp ax).elim (fun ac=>.inl (ct a ac b ba)) (fun ad=>.inr (dt a ad b ba)))))
    (fun ae=>.inr (et a ae b ba)))
  obtain ⟨P,po,cap⟩:=vp_ordinal_packet_transitive Z kc.1 yt ys
  refine ⟨P,po,fun x S s=>?_⟩
  have ys':=cap x S s
  have member a ay:=la_transitive_l S (ZF.models_kpi_l Z) s.transitive ys' (show M.mem a Y from ay)
  exact ⟨member Q ((un' Q).mpr (.inl ((un Q).mpr (.inl qc)))),
    member T ((un' T).mpr (.inl ((un T).mpr (.inl tc)))),
    member L ((un' L).mpr (.inl ((un L).mpr (.inr ld)))),
    member H ((un' H).mpr (.inr he))⟩

#print axioms vp_tree_clock_ordinal_packet
end UltimateL.RouteCol

