import ColumnZhuDiagramGuardSupply
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

/-- T is an actual section at the one fixed real y. The first letter
coordinate is the marked real r; dmap reads its arithmetic predecessor
diagram. Any additional certificate is in the ordinal witnesses. -/
set_predicate ZhuCertAt / zhuCertAt_m (w Q F T dmap r d) in M using Z,J,Z.1 :=
  ⟪∃b,Formula.satisfies_isFunctionFromTo_iff(b,w,Q)∧
    Branch_d(F,T,b)∧Formula.satisfies_isLeftFunctionProjection_iff(r,b,w,w)∧
    Formula.satisfies_isFunctionFromTo_iff(d,w,w)∧Fseq_recode_d(dmap,b,d)⟫
set_predicate ZhuCertRank / zhuCertRank_m (w P one Q F T dmap r a) in M using Z,J,Z.1 :=
  ⟪∃d,ZhuCertAt(w,Q,F,T,dmap,r,d)∧ZhuDiagramRank(w,P,one,d,a)⟫

include Z in
theorem zhu_rank_fiber_real {w R P one Q F T dmap r a:M.Domain}
    (real:Baire_d J w R)(hit:ZhuCertRank Z w P one Q F T dmap r a):
    M.mem r R:=by
  obtain ⟨d,cert,rank⟩:=hit
  obtain ⟨b,bf,bt,rp,df,rec⟩:=cert
  exact (real.2 r).mpr rp.1

include Z in
/-- The exact BAD-equal exclusion gives a single actual real per
ordinal type. Replacement, not a choice of chart codes, produces an
ω-enumeration covering the bounded rank projection. -/
theorem zhu_rank_fiber_enumeration {w R P one Q F T dmap γ H r₀:M.Domain}
    (real:Baire_d J w R)(rR:M.mem r₀ R)
    (hf:M.IsSetFunctionFromTo J H w γ)(onto:M.IsSetSurjectiveOnto J H w γ)
    (unique:∀r s a,ZhuCertRank Z w P one Q F T dmap r a→
      ZhuCertRank Z w P one Q F T dmap s a→r=s):
    ∃E,M.IsSetFunctionFromTo J E w R∧
      ∀r a,M.mem a γ→ZhuCertRank Z w P one Q F T dmap r a→∃i,Rd_entry_d i r E:=by
  obtainₛ (point) G,gf,gr:=⟪a∈γ ↦ r∈R | ZhuCertRank(w,P,one,Q,F,T,dmap,r,a)∨
    ((¬∃s,ZhuCertRank(w,P,one,Q,F,T,dmap,s,a))∧r=r₀)⟫ using J
  case value =>
    intro a aγ
    by_cases yes:∃r,ZhuCertRank Z w P one Q F T dmap r a
    · obtain ⟨r,hit⟩:=yes
      refine ⟨r,zhu_rank_fiber_real Z real hit,.inl hit,?_⟩
      intro s other
      rcases other with h|⟨no,_⟩
      · exact unique r s a hit h
      · exact (no ⟨r,hit⟩).elim
    · refine ⟨r₀,rR,.inr ⟨yes,rfl⟩,?_⟩
      intro s other
      rcases other with h|⟨_,eq⟩
      · exact (yes ⟨s,h⟩).elim
      · exact eq.symm
  obtain ⟨E,ef,rec⟩:=ZF.fseq_compose_l J Z gf hf
  refine ⟨E,ef,?_⟩
  intro r a aγ hit
  obtain ⟨i,iw,ia⟩:=onto a aγ
  exact ⟨i,(rec.2 i r).mpr ⟨a,ia,(gr a r).mpr ⟨aγ,.inl hit⟩⟩⟩

#print axioms zhu_rank_fiber_real
#print axioms zhu_rank_fiber_enumeration
end UltimateL.RouteCol
