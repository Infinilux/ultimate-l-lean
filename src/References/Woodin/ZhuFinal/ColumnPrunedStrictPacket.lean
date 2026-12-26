import ColumnPrunedPacketBound
import ColumnPrunedStrictPair
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication
import YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.SetTheory.Card.BoundedComparison

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

/-- The ordinal packet table itself is bounded by another strict Θ-cut;
finite row addresses stay natural even in internally nonstandard models. -/
theorem pruned_strict_cardinal_table_bound {w θ ν H S:M.Domain} {n:Nat} {rows:Fin n→M.Domain}
    (hw:M.IsOmega w) (card:M.IsCardinal J θ) (wθ:M.mem w θ) (νθ:M.mem ν θ)
    (wν:M.MemberSubset w ν) (seq:Wt_seq_d J rows H)
    (small:∀ i,M.MemberSubset (rows i) ν) (tab:OrdinalTable Z H S):
    ∃ γ,M.mem γ θ∧M.MemberSubset S γ := by
  obtain ⟨γ,gθ,bd⟩:=pruned_cardinal_pair_uniform_strict Z hw card wθ νθ
  refine ⟨γ,gθ,fun c cc=>?_⟩
  obtain ⟨i,A,a,iA,aA,code⟩:=(tab c).mp cc
  obtain ⟨j,jn,rfl⟩:=(seq.entries i A).mp iA
  exact bd _ _ _ (wν _ (num_mem_l Z.1 hw jn)) (small j _ aA) code

/-- One strict cut containing both a first carrier and its full bounded
canonical pair image. The cut is chosen from comparison of two actual
ordinals, so no appeal to regularity of Θ is made. -/
theorem pruned_strict_cardinal_packet_row_bound {w θ μ:M.Domain} (hw:M.IsOmega w)
    (card:M.IsCardinal J θ) (wθ:M.mem w θ) (μθ:M.mem μ θ):
    ∃ ν,M.mem ν θ∧M.MemberSubset μ ν∧
      (∀ a b c,M.mem a μ→M.mem b μ→Oc_pair_d J a b c→M.mem c ν) := by
  obtain ⟨γ,gθ,bd⟩:=pruned_cardinal_pair_uniform_strict Z hw card wθ μθ
  rcases KP.ordinal_trichotomy_l K (card.1.mem μθ) (card.1.mem gθ) with e|mg|gm
  · exact ⟨μ,μθ,fun _ h=>h,fun a b c am bm co=>e.symm▸bd a b c am bm co⟩
  · exact ⟨γ,gθ,(card.1.mem gθ).transitive.memberSubset mg,bd⟩
  · exact ⟨μ,μθ,fun _ h=>h,fun a b c am bm co=>(card.1.mem μθ).transitive _ gm _ (bd a b c am bm co)⟩

theorem pruned_root_packet_below_cardinal {w θ μ A E C L p ce cl pr H n S:M.Domain}
    (hw:M.IsOmega w) (card:M.IsCardinal J θ) (wθ:M.mem w θ)
    (μθ:M.mem μ θ) (wμ:M.MemberSubset w μ)
    (aμ:M.MemberSubset A μ) (cμ:M.MemberSubset C μ) (pμ:M.mem p μ)
    (seq:Wt_seq_d J (fun i:Fin 6=>[μ,A,C,ce,cl,pr].get i) H)
    (pack:RootPacket Z w μ A E C L p ce cl pr H n S):
    ∃ γ,M.mem γ θ∧M.MemberSubset S γ := by
  obtain ⟨_,_,_,⟨_,_,_,tab⟩,_,_,_,_,_,_,ec,lc,et,lt,rt⟩:=pack
  obtain ⟨ν,νθ,mν,bd⟩:=pruned_strict_cardinal_packet_row_bound Z hw card wθ μθ
  have rows (i:Fin 6) : M.MemberSubset ([μ,A,C,ce,cl,pr].get i) ν:=by
    have mem: [μ,A,C,ce,cl,pr].get i ∈ [μ,A,C,ce,cl,pr]:=List.get_mem ..
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e|e|e
    · rw[e];exact mν
    · rw[e];exact fun a am=>mν _ (aμ _ am)
    · rw[e];exact fun a am=>mν _ (cμ _ am)
    · rw[e];exact pruned_pair_relation_bound Z et ec bd
    · rw[e];exact pruned_label_relation_bound Z hw wμ lt lc bd
    · rw[e];exact fun a am=>mν _ (((rt a).mp am).symm▸pμ)
  exact pruned_strict_cardinal_table_bound Z hw card wθ νθ (fun x xw=>mν _ (wμ _ xw)) seq rows tab

theorem pruned_rank_packet_below_cardinal {w θ μ A E C L h δ z O ce cl ch zs co H n S:M.Domain}
    (hw:M.IsOmega w) (card:M.IsCardinal J θ) (wθ:M.mem w θ)
    (μθ:M.mem μ θ) (wμ:M.MemberSubset w μ)
    (aμ:M.MemberSubset A μ) (cμ:M.MemberSubset C μ)
    (δμ:M.MemberSubset δ μ) (zδ:M.mem z δ)
    (seq:Wt_seq_d J (fun i:Fin 9=>[μ,A,C,ce,cl,ch,δ,zs,co].get i) H)
    (pack:RankPacket Z w μ A E C L h δ z O ce cl ch zs co H n S):
    ∃ γ,M.mem γ θ∧M.MemberSubset S γ := by
  obtain ⟨_,_,_,⟨_,_,_,tab⟩,_,_,_,_,_,_,_,_,_,ec,lc,hc,oc,et,lt,ht,ot,zt⟩:=pack
  obtain ⟨ν,νθ,mν,bd⟩:=pruned_strict_cardinal_packet_row_bound Z hw card wθ μθ
  have rows (i:Fin 9) : M.MemberSubset ([μ,A,C,ce,cl,ch,δ,zs,co].get i) ν:=by
    have mem: [μ,A,C,ce,cl,ch,δ,zs,co].get i ∈ [μ,A,C,ce,cl,ch,δ,zs,co]:=List.get_mem ..
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e|e|e|e|e|e
    · rw[e];exact mν
    · rw[e];exact fun a am=>mν _ (aμ _ am)
    · rw[e];exact fun a am=>mν _ (cμ _ am)
    · rw[e];exact pruned_pair_relation_bound Z et ec bd
    · rw[e];exact pruned_label_relation_bound Z hw wμ lt lc bd
    · rw[e];exact pruned_pair_relation_bound Z ht hc bd
    · rw[e];exact fun a am=>mν _ (δμ _ am)
    · rw[e];exact fun a am=>mν _ (δμ _ (((zt a).mp am).symm▸zδ))
    · rw[e];exact fun a am=>mν _ (wμ _ (pruned_response_relation_natural Z hw ot oc _ am))
  exact pruned_strict_cardinal_table_bound Z hw card wθ νθ (fun x xw=>mν _ (wμ _ xw)) seq rows tab

#print axioms pruned_root_packet_below_cardinal
#print axioms pruned_rank_packet_below_cardinal
end UltimateL.RouteCol
