import ColumnZhuSplitProjectionDown
import YesMetaZFC.SetTheory.Ord.SubsetRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

/-- One actual natural address marks active diagram names. The same
one digit marks strict order off the diagonal. -/
set_predicate ZhuDiagActive / zhuDiagActive_m (P one d i) in M using J :=
  ⟪∃k,Np_d(P,i,i,k)∧rd_entry0_sat_l(k,one,d)⟫
set_predicate ZhuDiagEdge / zhuDiagEdge_m (P one d i j) in M using J :=
  ⟪i≠j∧∃k,Np_d(P,i,j,k)∧rd_entry0_sat_l(k,one,d)⟫

/-- The finite mask checks only digits actually present. In particular
the absent negative d-bit never becomes a negative order comparison. -/
set_predicate ZhuDiagramGuard / zhuDiagramGuard_m (P one d h) in M using Z,J,Z.1 :=
  ⟪∀i j u v k c,
     ZhuDiagActive(P,one,d,i)→ZhuDiagActive(P,one,d,j)→
     rd_entry0_sat_l(i,u,h)→rd_entry0_sat_l(j,v,h)→
     Np_d(P,i,j,k)→rd_entry0_sat_l(k,c,d)→
       ((i=j↔u=v)∧(i≠j→(c=one↔u∈v)))⟫

include Z in
theorem zhu_diag_active_mono {P one d d' i:M.Domain}(sub:M.MemberSubset d d')
    (a:ZhuDiagActive Z P one d i):ZhuDiagActive Z P one d' i:=by
  obtain ⟨k,ik,p,pk,pd⟩:=a
  exact ⟨k,ik,p,pk,sub p pd⟩

include Z in
theorem zhu_diagram_guard_down {P one d d' h h':M.Domain}
    (sd:M.MemberSubset d d')(sh:M.MemberSubset h h')
    (guard:ZhuDiagramGuard Z P one d' h'):ZhuDiagramGuard Z P one d h:=by
  intro i j u v k c ai aj iu jv ij kc
  obtain ⟨p,pi,ph⟩:=iu
  obtain ⟨q,qj,qh⟩:=jv
  obtain ⟨t,tk,td⟩:=kc
  exact guard i j u v k c (zhu_diag_active_mono Z sd ai)
    (zhu_diag_active_mono Z sd aj) ⟨p,pi,sh p ph⟩ ⟨q,qj,sh q qh⟩ ij ⟨t,tk,sd t td⟩

include Z in
theorem zhu_guard_diagram_compare {w P one d h β i j u v:M.Domain}
    (np:Npair_d J w P)(df:M.IsSetFunctionFromTo J d w w)
    (hf:M.IsSetFunctionFromTo J h w β)(_ord:M.IsOrdinal β)
    (guard:ZhuDiagramGuard Z P one d h)
    (ai:ZhuDiagActive Z P one d i)(aj:ZhuDiagActive Z P one d j)
    (iu:Rd_entry_d i u h)(jv:Rd_entry_d j v h):
    (i=j↔u=v)∧(ZhuDiagEdge Z P one d i j↔M.mem u v):=by
  have iw:=hf.input_mem_of_pairMember iu
  have jw:=hf.input_mem_of_pairMember jv
  obtain ⟨k,kw,ijk⟩:=np_total_l J np iw jw
  obtain ⟨c,_,kc⟩:=df.2.2 k kw
  obtain ⟨eq,cmp⟩:=guard i j u v k c ai aj iu jv ijk kc
  have same:(i=j↔u=v):=⟨fun e=>Z.1.eq_of_same_members _ _ (eq.mp (fun q=>by rw [e])),
    fun e=>Z.1.eq_of_same_members _ _ (eq.mpr (fun q=>by rw [e]))⟩
  refine ⟨same,⟨?_,?_⟩⟩
  · rintro ⟨ne,k',ijk',kone⟩
    obtain rfl:=np_unique_l J np ijk ijk'
    have eqc:=df.1.2 k c one kc kone
    exact (cmp ne).mp (fun q=>by rw [eqc])
  · intro uv
    have ne:¬∀q,M.mem q i↔M.mem q j:=fun h=>KP.mem_irrefl_d K u ((same.mp (Z.1.eq_of_same_members _ _ h)).symm▸uv)
    exact ⟨ne,k,ijk,(Z.1.eq_of_same_members _ _ ((cmp ne).mpr uv))▸kc⟩

set_predicate ZhuDiagCarrier / zhuDiagCarrier_m (w P one d D) in M using Z,J,Z.1 :=
  ⟪∀i,i∈D↔i∈w∧ZhuDiagActive(P,one,d,i)⟫

/-- An actual ordered bijection is the literal rank of the arithmetic
diagram, not the presentation rank of the original HC certificate. -/
set_predicate ZhuDiagramRank / zhuDiagramRank_m (w P one d a) in M using Z,J,Z.1 :=
  ⟪Formula.satisfies_isOrdinal_iff(a)∧∃D f,
      ZhuDiagCarrier(w,P,one,d,D)∧Formula.satisfies_isBijectionFromTo_iff(f,D,a)∧
      ∀i j u v,rd_entry0_sat_l(i,u,f)→rd_entry0_sat_l(j,v,f)→
        (ZhuDiagEdge(P,one,d,i,j)↔u∈v)⟫

#print axioms zhu_diagram_guard_down
#print axioms zhu_guard_diagram_compare
end UltimateL.RouteCol
