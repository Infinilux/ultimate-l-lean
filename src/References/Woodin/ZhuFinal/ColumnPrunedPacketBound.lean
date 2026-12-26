import ColumnPrunedCardinalPair
import UBOrdinalPacketEncode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

/-- Every member of a typed finite relation code is an actual bounded
canonical ordinal pair. The input bound controls the whole code uniformly. -/
theorem pruned_pair_relation_bound {μ E C γ:M.Domain}
    (ty:PairTyped μ E) (rd:PairRelCode Z E C)
    (bd:∀ a b c,M.mem a μ→M.mem b μ→Oc_pair_d J a b c→M.mem c γ):
    M.MemberSubset C γ := by
  intro c cc
  obtain ⟨t,te,a,b,tab,co⟩:=(rd c).mp cc
  obtain ⟨u,um,v,vm,tuv⟩:=ty t te
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M tab tuv
  exact bd _ _ _ um vm co

theorem pruned_label_relation_bound {w μ E C γ:M.Domain} (hw:M.IsOmega w)
    (wμ:M.MemberSubset w μ) (ty:LabelTyped w μ E) (rd:LabelRelCode Z w E C)
    (bd:∀ a b c,M.mem a μ→M.mem b μ→Oc_pair_d J a b c→M.mem c γ):
    M.MemberSubset C γ := by
  intro c cc
  obtain ⟨t,te,a,s,j,tas,sj,aj⟩:=(rd c).mp cc
  obtain ⟨u,um,v,tuv,n,nw,vf⟩:=ty t te
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M tas tuv
  have jw:=oc_seq_natural_l J Z hw (fn0_function_l K vf) sj
  exact bd _ _ _ um (wμ _ jw) aj

theorem pruned_response_relation_natural {w E C:M.Domain} (hw:M.IsOmega w)
    (ty:ResponseTyped w E) (rd:ResponseRelCode Z w E C):M.MemberSubset C w := by
  intro c cc
  obtain ⟨t,te,s,j,a,b,k,l,tj,jab,sk,ab,kl⟩:=(rd c).mp cc
  obtain ⟨s',j',tj',⟨n,nw,sf⟩,a',aw,b',bw,jab'⟩:=ty t te
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M tj tj'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M jab jab'
  exact oc_pair_natural_l J Z hw (oc_seq_natural_l J Z hw (fn0_function_l K sf) sk)
    (oc_pair_natural_l J Z hw aw bw ab) kl

/-- A literal finite table of subsets of an infinite cardinal is a subset
of that very cardinal, no successor-cardinal enlargement. -/
theorem pruned_cardinal_table_bound {w μ H S:M.Domain} {n:Nat} {rows:Fin n→M.Domain}
    (hw:M.IsOmega w) (inf:M.IsInfiniteCardinal J w μ) (wμ:M.MemberSubset w μ)
    (seq:Wt_seq_d J rows H)
    (small:∀ i,M.MemberSubset (rows i) μ) (tab:OrdinalTable Z H S):M.MemberSubset S μ := by
  intro c cc
  obtain ⟨i,A,a,iA,aA,code⟩:=(tab c).mp cc
  obtain ⟨j,jn,rfl⟩:=(seq.entries i A).mp iA
  exact pruned_cardinal_pair_closed Z hw inf (wμ _ (num_mem_l Z.1 hw jn)) (small j _ aA) code

theorem pruned_root_packet_cardinal_bound {w μ A E C L p ce cl pr H n S:M.Domain}
    (hw:M.IsOmega w) (inf:M.IsInfiniteCardinal J w μ) (wμ:M.MemberSubset w μ)
    (aμ:M.MemberSubset A μ) (cμ:M.MemberSubset C μ) (pμ:M.mem p μ)
    (seq:Wt_seq_d J (fun i:Fin 6=>[μ,A,C,ce,cl,pr].get i) H)
    (pack:RootPacket Z w μ A E C L p ce cl pr H n S):M.MemberSubset S μ := by
  obtain ⟨_,_,_,⟨_,_,_,tab⟩,_,_,_,_,_,_,ec,lc,et,lt,rt⟩:=pack
  have bd (a b c:M.Domain):M.mem a μ→M.mem b μ→Oc_pair_d J a b c→M.mem c μ :=
    pruned_cardinal_pair_closed Z hw inf
  have rows (i:Fin 6) : M.MemberSubset ([μ,A,C,ce,cl,pr].get i) μ:=by
    have mem: [μ,A,C,ce,cl,pr].get i ∈ [μ,A,C,ce,cl,pr]:=List.get_mem ..
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e|e|e
    · rw[e];exact fun _ h=>h
    · rw[e];exact aμ
    · rw[e];exact cμ
    · rw[e];exact pruned_pair_relation_bound Z et ec bd
    · rw[e];exact pruned_label_relation_bound Z hw wμ lt lc bd
    · rw[e];exact fun a am=>((rt a).mp am).symm▸pμ
  exact pruned_cardinal_table_bound Z hw inf wμ seq rows tab

theorem pruned_rank_packet_cardinal_bound {w μ A E C L h δ z O ce cl ch zs co H n S:M.Domain}
    (hw:M.IsOmega w) (inf:M.IsInfiniteCardinal J w μ) (wμ:M.MemberSubset w μ)
    (aμ:M.MemberSubset A μ) (cμ:M.MemberSubset C μ)
    (δμ:M.MemberSubset δ μ) (zδ:M.mem z δ)
    (seq:Wt_seq_d J (fun i:Fin 9=>[μ,A,C,ce,cl,ch,δ,zs,co].get i) H)
    (pack:RankPacket Z w μ A E C L h δ z O ce cl ch zs co H n S):M.MemberSubset S μ := by
  obtain ⟨_,_,_,⟨_,_,_,tab⟩,_,_,_,_,_,_,_,_,_,ec,lc,hc,oc,et,lt,ht,ot,zt⟩:=pack
  have bd (a b c:M.Domain):M.mem a μ→M.mem b μ→Oc_pair_d J a b c→M.mem c μ :=
    pruned_cardinal_pair_closed Z hw inf
  have rows (i:Fin 9):M.MemberSubset ([μ,A,C,ce,cl,ch,δ,zs,co].get i) μ:=by
    have mem:[μ,A,C,ce,cl,ch,δ,zs,co].get i ∈ [μ,A,C,ce,cl,ch,δ,zs,co]:=List.get_mem ..
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e|e|e|e|e|e
    · rw[e];exact fun _ h=>h
    · rw[e];exact aμ
    · rw[e];exact cμ
    · rw[e];exact pruned_pair_relation_bound Z et ec bd
    · rw[e];exact pruned_label_relation_bound Z hw wμ lt lc bd
    · rw[e];exact pruned_pair_relation_bound Z ht hc bd
    · rw[e];exact δμ
    · rw[e];exact fun a am=>δμ _ (((zt a).mp am).symm▸zδ)
    · rw[e];exact fun a am=>wμ _ (pruned_response_relation_natural Z hw ot oc _ am)
  exact pruned_cardinal_table_bound Z hw inf wμ seq rows tab

#print axioms pruned_cardinal_table_bound
#print axioms pruned_root_packet_cardinal_bound
#print axioms pruned_rank_packet_cardinal_bound
end UltimateL.RouteCol
