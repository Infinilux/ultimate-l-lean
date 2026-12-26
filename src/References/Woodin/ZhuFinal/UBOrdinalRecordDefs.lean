import UBBooleanRankFieldsDown
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate PairRecord / pairRecord_m (t c) in M using I :=
  ⟪∃ a b, kpair0_sat_l(t,a,b) ∧ oc_pair_sat_l(a,b,c)⟫
set_predicate LabelRecord / labelRecord_m (w t c) in M using I :=
  ⟪∃ a s j, kpair0_sat_l(t,a,s) ∧ oc_seq_sat_l(w,s,j) ∧ oc_pair_sat_l(a,j,c)⟫
set_predicate ResponseRecord / responseRecord_m (w t c) in M using I :=
  ⟪∃ s j a b k l, kpair0_sat_l(t,s,j) ∧ kpair0_sat_l(j,a,b) ∧
    oc_seq_sat_l(w,s,k) ∧ oc_pair_sat_l(a,b,l) ∧ oc_pair_sat_l(k,l,c)⟫

include Z in
theorem pair_record_unique {t c d : M.Domain} (p : PairRecord Z t c) (q : PairRecord Z t d) : c=d := by
  obtain ⟨a,b,tb,ab⟩ := p
  obtain ⟨a',b',tb',ab'⟩ := q
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tb tb'
  exact oc_pair_unique_l I Z ab ab'
include Z in
theorem pair_record_inj {s t c : M.Domain} (p : PairRecord Z s c) (q : PairRecord Z t c) : s=t := by
  obtain ⟨a,b,sb,ab⟩ := p
  obtain ⟨a',b',tb,ab'⟩ := q
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z ab ab'
  exact kpair_unique_l M Z.1 sb tb
include Z in
theorem label_record_unique {w t c d : M.Domain} (p : LabelRecord Z w t c) (q : LabelRecord Z w t d) : c=d := by
  obtain ⟨a,s,j,ts,sj,aj⟩ := p
  obtain ⟨a',s',j',ts',sj',aj'⟩ := q
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ts ts'
  obtain rfl := oc_seq_unique_l I Z sj sj'
  exact oc_pair_unique_l I Z aj aj'
include Z in
theorem label_record_inj {w s t c : M.Domain} (hw : M.IsOmega w)
    (p : LabelRecord Z w s c) (q : LabelRecord Z w t c) : s=t := by
  obtain ⟨a,u,j,su,uj,aj⟩ := p
  obtain ⟨a',v,j',tv,vj,aj'⟩ := q
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z aj aj'
  obtain rfl := oc_seq_injective_l I Z hw uj vj
  exact kpair_unique_l M Z.1 su tv
include Z in
theorem response_record_unique {w t c d : M.Domain} (p : ResponseRecord Z w t c) (q : ResponseRecord Z w t d) : c=d := by
  obtain ⟨s,j,a,b,k,l,tj,jab,sk,ab,kl⟩ := p
  obtain ⟨s',j',a',b',k',l',tj',jab',sk',ab',kl'⟩ := q
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tj tj'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M jab jab'
  obtain rfl := oc_seq_unique_l I Z sk sk'
  obtain rfl := oc_pair_unique_l I Z ab ab'
  exact oc_pair_unique_l I Z kl kl'
include Z in
theorem response_record_inj {w p q c : M.Domain} (hw : M.IsOmega w)
    (r1 : ResponseRecord Z w p c) (r2 : ResponseRecord Z w q c) : p=q := by
  obtain ⟨s,j,a,b,k,l,tj,jab,sk,ab,kl⟩ := r1
  obtain ⟨s',j',a',b',k',l',tj',jab',sk',ab',kl'⟩ := r2
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z kl kl'
  obtain rfl := oc_seq_injective_l I Z hw sk sk'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z ab ab'
  obtain rfl := kpair_unique_l M Z.1 jab jab'
  exact kpair_unique_l M Z.1 tj tj'

include Z in
theorem pair_record_exists {a b t : M.Domain} (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (pair : KPair_d M t a b) : ∃ c, M.IsOrdinal c ∧ PairRecord Z t c := by
  obtain ⟨c,cc⟩ := oc_pair_exists_l I Z oa ob
  exact ⟨c,(oc_pair_types_l I Z cc).2.2,a,b,pair,cc⟩
include Z in
theorem label_record_exists {w a t s n : M.Domain} (hw : M.IsOmega w) (oa : M.IsOrdinal a)
    (nw : M.mem n w) (sf : M.IsSetFunctionFromTo I s n w)
    (pair : KPair_d M t a s) : ∃ c, M.IsOrdinal c ∧ LabelRecord Z w t c := by
  obtain ⟨j,jj⟩ := oc_seq_exists_l I Z nw
    (show M.IsOrdinalValuedSequence I s n from ⟨⟨(hw.isOrdinal K).mem nw,sf.1,sf.2.1⟩,
      fun _ _ _ e=>(hw.isOrdinal K).mem (sf.output_mem_of_pairMember e)⟩)
  obtain ⟨c,cc⟩ := oc_pair_exists_l I Z oa (oc_seq_ordinal_l I Z jj)
  exact ⟨c,(oc_pair_types_l I Z cc).2.2,a,s,j,pair,jj,cc⟩
include Z in
theorem response_record_exists {w n t s j a b : M.Domain} (hw : M.IsOmega w)
    (nw : M.mem n w) (sf : M.IsSetFunctionFromTo I s n w)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (pair : KPair_d M t s j) (pab : KPair_d M j a b) : ∃ c, M.IsOrdinal c ∧ ResponseRecord Z w t c := by
  obtain ⟨k,kk⟩ := oc_seq_exists_l I Z nw
    (show M.IsOrdinalValuedSequence I s n from ⟨⟨(hw.isOrdinal K).mem nw,sf.1,sf.2.1⟩,
      fun _ _ _ e=>(hw.isOrdinal K).mem (sf.output_mem_of_pairMember e)⟩)
  obtain ⟨l,ll⟩ := oc_pair_exists_l I Z oa ob
  obtain ⟨c,cc⟩ := oc_pair_exists_l I Z (oc_seq_ordinal_l I Z kk) (oc_pair_types_l I Z ll).2.2
  exact ⟨c,(oc_pair_types_l I Z cc).2.2,s,j,a,b,k,l,pair,pab,kk,ll,cc⟩

#print axioms pair_record_inj
#print axioms label_record_inj
#print axioms response_record_inj
end UltimateL.HODSeat.UBScaleSource
