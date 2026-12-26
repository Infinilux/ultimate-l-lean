import ColumnZhuInitialCompatibility
import ColumnZhuGlobalCertFrame
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

set_predicate ZhuRawEq / zhuRawEq_m (a b) in M using Z.1 :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

/-- Direct arithmetic diagram on the actual raw HC name indices.
The active indices are precisely those naming strict predecessors. -/
set_predicate ZhuRawDiagram / zhuRawDiagram_m (w f g one d P H F) in M using Z.1 :=
  ⟪∀k∈w,∀i∈w,∀j∈w,
    rd_entry0_sat_l(k,i,f)→rd_entry0_sat_l(k,j,g)→
      (rd_entry0_sat_l(k,one,d)↔∃a∈P,∃v∈P,
        rd_entry0_sat_l(i,a,F)∧rd_entry0_sat_l(j,v,F)∧(ZhuRawEq(i,j)∨rd_entry0_sat_l(a,v,H)))⟫

set_predicate ZhuRawCert / zhuRawCert_m (w z f g one b r d c u P H D T F) in M using Z.1 :=
  ⟪kc_iso_sat_l(w,z,f,g,b,D,T,F,c)∧kpair0_sat_l(c,r,u)∧kpair0_sat_l(u,P,H)∧
    ZhuRawDiagram(w,f,g,one,d,P,H,F)⟫

include Z in
theorem zhu_raw_np {w f g:M.Domain}(hw:M.IsOmega w)(idx:Kc_index_d J w f g):
    ∃NP,Npair_d J w NP∧∀i j k,Np_d J NP i j k↔Rd_entry_d k i f∧Rd_entry_d k j g:=by
  obtain ⟨D,h,prod,sq⟩:=kc_natural_square_l Z hw
  have bij:M.IsSetBijectionFromTo J h D w:=by
    refine ⟨⟨fn0_function_l K sq.2.2.2.1,?_⟩,sq.2.2.2.2.1⟩
    intro p q k pk qk
    obtain ⟨i,iw,j,jw,pp⟩:=(prod p).mp (sq.2.2.2.1.bound_l pk).1
    obtain ⟨a,aw,b,bw,qp⟩:=(prod q).mp (sq.2.2.2.1.bound_l qk).1
    obtain ⟨rfl,rfl⟩:=oc_pair_injective_l J Z ((sq.codes_l Z i j k).mpr ⟨p,(sq.2.2.2.1.bound_l pk).1,pp,pk⟩).1
      ((sq.codes_l Z a b k).mpr ⟨q,(sq.2.2.2.1.bound_l qk).1,qp,qk⟩).1
    exact J.unique pp qp
  refine ⟨h,⟨D,prod,bij⟩,?_⟩
  intro i j k
  constructor
  · rintro ⟨p,pp,pk⟩
    obtain ⟨i',iw,j',jw,pp'⟩:=(prod p).mp (bij.1.1.input_mem_of_pairMember pk)
    obtain ⟨rfl,rfl⟩:=J.injective pp pp'
    exact (idx.read k i j).mpr ⟨iw,jw,((sq.codes_l Z i j k).mpr ⟨p,bij.1.1.input_mem_of_pairMember pk,pp,pk⟩).1⟩
  · intro hit
    obtain ⟨iw,jw,code⟩:=(idx.read k i j).mp hit
    obtain ⟨p,pp⟩:=J.total i j
    have pd: M.mem p D:=(prod p).mpr ⟨i,iw,j,jw,pp⟩
    obtain ⟨k',kw,pk⟩:=bij.1.1.2.2 p pd
    have eq:=oc_pair_unique_l J Z code ((sq.codes_l Z i j k').mpr ⟨p,pd,pp,pk⟩).1
    exact ⟨p,pp,eq.symm▸pk⟩

include Z in
theorem zhu_raw_diagram_exists {w z f g one P H F:M.Domain}
    (idx:Kc_index_d J w f g)(zw:M.mem z w)(ow:M.mem one w)(ne:z≠one):
    ∃d,M.IsSetFunctionFromTo J d w w∧ZhuRawDiagram w f g one d P H F:=by
  let test (k:M.Domain):Prop:=∃i,M.mem i w∧∃j,M.mem j w∧Rd_entry_d k i f∧Rd_entry_d k j g∧
    ∃a,M.mem a P∧∃v,M.mem v P∧Rd_entry_d i a F∧Rd_entry_d j v F∧(i=j∨Rd_entry_d a v H)
  obtainₛ S,sr:=⟪k∈w | ∃i∈w,∃j∈w,rd_entry0_sat_l(k,i,f)∧rd_entry0_sat_l(k,j,g)∧
    ∃a∈P,∃v∈P,rd_entry0_sat_l(i,a,F)∧rd_entry0_sat_l(j,v,F)∧(ZhuRawEq(i,j)∨rd_entry0_sat_l(a,v,H))⟫ using J
  have ss k:M.mem k S↔M.mem k w∧test k:=sr k
  obtainₛ (point) d,df,dr:=⟪k∈w ↦ v∈w | (k∈S∧ZhuRawEq(v,one))∨(k∉S∧ZhuRawEq(v,z))⟫ using J
  case value =>
    intro k kw
    by_cases h:M.mem k S
    · exact ⟨one,ow,.inl ⟨h,rfl⟩,fun v r=>r.elim (fun q=>q.2.symm) (fun q=>(q.1 h).elim)⟩
    · exact ⟨z,zw,.inr ⟨h,rfl⟩,fun v r=>r.elim (fun q=>(h q.1).elim) (fun q=>q.2.symm)⟩
  refine ⟨d,df,?_⟩
  intro k kw i iw j jw ki kj
  have rd:M.mem k S↔∃a,M.mem a P∧∃v,M.mem v P∧Rd_entry_d i a F∧Rd_entry_d j v F∧(i=j∨Rd_entry_d a v H):=by
    constructor
    · rintro h
      obtain ⟨_,i',_,j',_,ki',kj',a,ap,v,vp,ia,jv,rel⟩:=(ss k).mp h
      obtain rfl: i=i':=(fn0_function_l K idx.fst).1.2 k i i' ki ki'
      obtain rfl: j=j':=(fn0_function_l K idx.snd).1.2 k j j' kj kj'
      exact ⟨a,ap,v,vp,ia,jv,rel⟩
    · intro h
      exact (ss k).mpr ⟨kw,i,iw,j,jw,ki,kj,h⟩
  refine Iff.trans ?_ rd
  constructor
  · intro h
    exact (((dr k one).mp h).2).elim (fun h=>h.1) (fun h=>(ne h.2.symm).elim)
  · intro h
    exact (dr k one).mpr ⟨kw,.inl ⟨h,rfl⟩⟩

include Z in
theorem zhu_raw_diagram_read {w f g one d P H F NP i j:M.Domain}
    (np:Npair_d J w NP)(nr:∀i j k,Np_d J NP i j k↔Rd_entry_d k i f∧Rd_entry_d k j g)
    (iw:M.mem i w)(jw:M.mem j w)
    (h:ZhuRawDiagram w f g one d P H F):
    (∃k,Np_d J NP i j k∧Rd_entry_d k one d)↔
      ∃a,M.mem a P∧∃v,M.mem v P∧Rd_entry_d i a F∧Rd_entry_d j v F∧(i=j∨Rd_entry_d a v H):=by
  obtain ⟨k,kw,ijk⟩:=np_total_l J np iw jw
  have read:=h k kw i iw j jw ((nr i j k).mp ijk).1 ((nr i j k).mp ijk).2
  refine Iff.trans ?_ read
  constructor
  · rintro ⟨k',kij,kone⟩
    exact (np_unique_l J np kij ijk) ▸ kone
  · intro kone
    exact ⟨k,ijk,kone⟩

#print axioms zhu_raw_np
#print axioms zhu_raw_diagram_exists
#print axioms zhu_raw_diagram_read
end UltimateL.RouteCol
