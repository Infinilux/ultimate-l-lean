import UltimateL_Woodin44NamedSupportReturn
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementChecks

/-! Actual measured-complement source of UBScaleScaleSource. The
whole finite measure-candidate concentration graph has a joint real
code and returns to N. This is not the graph of actual ordinal
leftmost prefixes: the high ultrapower-chart inequalities remain. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro.RankMarker
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate CandidateWordBit / candidateWordBit_m (w P Q T Pool L h D p) in M :=
  ⟪∃ i ∈ w, ∃ s ∈ D, kpair0_sat_l(p,i,s) ∧
    ∃ t ∈ L, rd_entry0_sat_l(t,i,h) ∧ ∃ n ∈ w,
      Fn0_d(n,Pool,t) ∧ Fn0_d(n,w,s) ∧ Rq_candidate_d(w,P,Q,T,s,t)⟫

set_predicate NativeCandidate / nativeCandidate_m (D C x i) in N :=
  ⟪∃ s ∈ D, s ⊆ x ∧ ∃ p ∈ C, kpair0_sat_l(p,i,s)⟫

/-- The native table simultaneously represents every finite candidate
measure sequence and every genuine real. Its construction uses the
actual Rq_candidate_cut law; no information about the huge ordinal
quotient charts is used. -/
theorem actual_ms_candidate_table_original {w R : N.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R))
    {P Q T Pool L h : M.Domain}
    (words : Fseq_space_d J (e.map w) Pool L)
    (number : M.IsSetInjectionFromTo J h L (e.map w)) :
    ∃ D C : N.Domain, Fseq_space_d I w w D ∧
      ∀ i x : N.Domain, N.mem i w → N.mem x R →
        ∀ t, Rd_entry_d t (e.map i) h →
          (NativeCandidate D C x i ↔ Rq_candidate_d (e.map w) P Q T (e.map x) t) := by
  obtain ⟨id,bi,_⟩ := ZF.exists_identityBijection W I w
  have wc : N.CardinalLessOrEqual I w w := ⟨id,bi⟩
  obtain ⟨D,ds,dc⟩ := ZF.fseq_countable_space_l I W real.1 wc
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct W I w D
  have xc := ZF.countable_product_l I W real.1 wc dc prod
  have ds' := image_fseq_l W Z e.map e.inj e.full real.1 upper.1 ds
  let w' := e.map w
  let D' := e.map D
  let X' := e.map X
  obtainₛ C',rd := ⟪p ∈ X' | CandidateWordBit(w',P,Q,T,Pool,L,h,D',p)⟫
  obtain ⟨_,_,C,eq⟩ := gh_subset_of_countable_same_reals W Z e real upper xc
    (show M.MemberSubset C' X' from fun p pc => ((rd p).mp pc).1)
  refine ⟨D,C,ds,?_⟩
  intro i x iw xr t ti
  have xf := (upper.2 (e.map x)).mp (e.mem.mpr xr)
  obtain ⟨n,nw,tf⟩ := (words t).mp (number.1.input_mem_of_pairMember ti)
  have tfn := fn0_of_function_l K tf
  constructor
  · rintro ⟨s,sD,sx,p,pC,ip⟩
    have ip' := image_kpair_l e.map e.full ip
    have pc' : M.mem (e.map p) C' := eq ▸ e.mem.mpr pC
    obtain ⟨_,j,jw,v,vD,pj,t',tl,tj,m,mw,ft',vf,can⟩ := (rd (e.map p)).mp pc'
    obtain ⟨ej,ev⟩ := J.injective pj ip'
    subst j v
    have et := number.2 t' t (e.map i) tj ti
    subst t'
    have em := (fn0_function_l K ft').2.1.eq Z.1 tf.2.1
    subst m
    have sf := fn0_function_l K vf
    have sc := (ds_restrict_iff_l J sf xf.1).mpr ((image_subset_iff_l e.map e.inj e.full).mpr sx)
    exact (rq_candidate_cut_l Z tfn (fun _ h => h) ((upper.1.isOrdinal K).mem nw) xf.1 sf sc).mpr can
  · intro can
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z upper.1 xf nw
    have sd := (ds' s).mpr ⟨n,nw,sf⟩
    obtain ⟨s₀,sD,rfl⟩ := (e.full D s).mp sd
    have sx := (image_subset_iff_l e.map e.inj e.full).mp ((ds_restrict_iff_l J sf xf.1).mp sc)
    obtain ⟨p,ip⟩ := I.total i s₀
    have pc := (prod p).mpr ⟨i,iw,s₀,sD,ip⟩
    have cand := (rq_candidate_cut_l Z tfn (fun _ h => h) ((upper.1.isOrdinal K).mem nw) xf.1 sf sc).mp can
    have c' : M.mem (e.map p) C' := (rd _).mpr ⟨e.mem.mpr pc,e.map i,e.mem.mpr iw,e.map s₀,
      e.mem.mpr sD,image_kpair_l e.map e.full ip,t,number.1.input_mem_of_pairMember ti,ti,
      n,nw,tfn,fn0_of_function_l K sf,cand⟩
    exact ⟨s₀,sD,sx,p,e.mem.mp (eq.symm ▸ c'),ip⟩

set_predicate CandidateEdgeBit / candidateEdgeBit_m (w L h p) in M using J :=
  ⟪∃ i ∈ w, ∃ j ∈ w, kpair0_sat_l(p,i,j) ∧
    ∃ t ∈ L, ∃ u ∈ L, rd_entry0_sat_l(t,i,h) ∧ rd_entry0_sat_l(u,j,h) ∧ Step_d(w,t,u)⟫

/-- The entire direct-child table of the countable candidate word
menu belongs to the original model. This table is independent of the
input x; filter both endpoints by NativeCandidate to obtain each
actual concentration graph. -/
theorem actual_ms_candidate_edges_original {w R : N.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R))
    {L h : M.Domain} (number : M.IsSetInjectionFromTo J h L (e.map w)) :
    ∃ A : N.Domain, ∀ i j : N.Domain, ∀ t u,
      Rd_entry_d t (e.map i) h → Rd_entry_d u (e.map j) h →
      (Rd_entry_d i j A ↔ Step_d J (e.map w) t u) := by
  obtain ⟨id,bi,_⟩ := ZF.exists_identityBijection W I w
  have wc : N.CardinalLessOrEqual I w w := ⟨id,bi⟩
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct W I w w
  have xc := ZF.countable_product_l I W real.1 wc wc prod
  let w' := e.map w
  let X' := e.map X
  obtainₛ A',rd := ⟪p ∈ X' | CandidateEdgeBit(w',L,h,p)⟫ using J
  obtain ⟨_,_,A,eq⟩ := gh_subset_of_countable_same_reals W Z e real upper xc
    (show M.MemberSubset A' X' from fun p pc => ((rd p).mp pc).1)
  refine ⟨A,fun i j t u ti uj => ⟨?_,?_⟩⟩
  · rintro ⟨p,ip,pa⟩
    have pa' : M.mem (e.map p) A' := eq ▸ e.mem.mpr pa
    obtain ⟨_,i',iw,j',jw,ip',t',tL,u',uL,ti',uj',st⟩ := (rd _).mp pa'
    obtain ⟨ei,ej⟩ := J.injective ip' (image_kpair_l e.map e.full ip)
    subst i' j'
    obtain rfl := number.2 t' t _ ti' ti
    obtain rfl := number.2 u' u _ uj' uj
    exact st
  · intro st
    have iw := e.mem.mp (number.1.output_mem_of_pairMember ti)
    have jw := e.mem.mp (number.1.output_mem_of_pairMember uj)
    obtain ⟨p,ip⟩ := I.total i j
    have pa' : M.mem (e.map p) A' := (rd _).mpr
      ⟨e.mem.mpr ((prod p).mpr ⟨i,iw,j,jw,ip⟩),
      e.map i,e.mem.mpr iw,e.map j,e.mem.mpr jw,image_kpair_l e.map e.full ip,
      t,number.1.input_mem_of_pairMember ti,u,number.1.input_mem_of_pairMember uj,ti,uj,st⟩
    exact ⟨p,ip,e.mem.mp (eq.symm ▸ pa')⟩

set_predicate CandidatePrefixBit / candidatePrefixBit_m (w L h p) in M :=
  ⟪∃ i ∈ w, ∃ j ∈ w, kpair0_sat_l(p,i,j) ∧
    ∃ t ∈ L, ∃ u ∈ L, rd_entry0_sat_l(t,i,h) ∧ rd_entry0_sat_l(u,j,h) ∧ t ⊆ u⟫

/-- The entire full prefix table of the countable candidate word
menu belongs to the original model. This table is independent of the
input x; filter both endpoints by NativeCandidate to obtain each
actual concentration graph. -/
theorem actual_ms_candidate_prefix_original {w R : N.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R))
    {L h : M.Domain} (number : M.IsSetInjectionFromTo J h L (e.map w)) :
    ∃ A : N.Domain, ∀ i j : N.Domain, ∀ t u,
      Rd_entry_d t (e.map i) h → Rd_entry_d u (e.map j) h →
      (Rd_entry_d i j A ↔ M.MemberSubset t u) := by
  obtain ⟨id,bi,_⟩ := ZF.exists_identityBijection W I w
  have wc : N.CardinalLessOrEqual I w w := ⟨id,bi⟩
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct W I w w
  have xc := ZF.countable_product_l I W real.1 wc wc prod
  let w' := e.map w
  let X' := e.map X
  obtainₛ A',rd := ⟪p ∈ X' | CandidatePrefixBit(w',L,h,p)⟫ 
  obtain ⟨_,_,A,eq⟩ := gh_subset_of_countable_same_reals W Z e real upper xc
    (show M.MemberSubset A' X' from fun p pc => ((rd p).mp pc).1)
  refine ⟨A,fun i j t u ti uj => ⟨?_,?_⟩⟩
  · rintro ⟨p,ip,pa⟩
    have pa' : M.mem (e.map p) A' := eq ▸ e.mem.mpr pa
    obtain ⟨_,i',iw,j',jw,ip',t',tL,u',uL,ti',uj',st⟩ := (rd _).mp pa'
    obtain ⟨ei,ej⟩ := J.injective ip' (image_kpair_l e.map e.full ip)
    subst i' j'
    obtain rfl := number.2 t' t _ ti' ti
    obtain rfl := number.2 u' u _ uj' uj
    exact st
  · intro st
    have iw := e.mem.mp (number.1.output_mem_of_pairMember ti)
    have jw := e.mem.mp (number.1.output_mem_of_pairMember uj)
    obtain ⟨p,ip⟩ := I.total i j
    have pa' : M.mem (e.map p) A' := (rd _).mpr
      ⟨e.mem.mpr ((prod p).mpr ⟨i,iw,j,jw,ip⟩),
      e.map i,e.mem.mpr iw,e.map j,e.mem.mpr jw,image_kpair_l e.map e.full ip,
      t,number.1.input_mem_of_pairMember ti,u,number.1.input_mem_of_pairMember uj,ti,uj,st⟩
    exact ⟨p,ip,e.mem.mp (eq.symm ▸ pa')⟩

#print axioms actual_ms_candidate_prefix_original
#print axioms actual_ms_candidate_edges_original
#print axioms actual_ms_candidate_table_original
end UltimateL.Woodin44.MSCandidate
