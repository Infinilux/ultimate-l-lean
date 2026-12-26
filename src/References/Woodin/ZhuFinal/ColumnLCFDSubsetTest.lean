import ColumnLCFDLocalBitCode
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCProgramPacket / lcProgramPacket_m (D w R θ A P a b t u extra) in M :=
  ⟪∃v0 v1 v2 v3 v4 v5 v6 v7,
    kpair0_sat_l(D,w,v0)∧kpair0_sat_l(v0,R,v1)∧kpair0_sat_l(v1,θ,v2)∧
    kpair0_sat_l(v2,A,v3)∧kpair0_sat_l(v3,P,v4)∧kpair0_sat_l(v4,a,v5)∧
    kpair0_sat_l(v5,b,v6)∧kpair0_sat_l(v6,t,v7)∧kpair0_sat_l(v7,u,extra)⟫
set_predicate LCSubsetRead / lcSubsetRead_m (D H r δ E v extra) in M using C,Z,I,Z.1 :=
  ⟪∃w R θ A P a b t u e F G U,
    LCProgramPacket(D,w,R,θ,A,P,a,b,t,u,extra)∧δ∈θ∧e∈R∧v∈R∧GhSplit(w,r,e,v)∧
    LCScopedCoding(w,R,A,H,δ,P,a,b,t,u,F,G,U)∧LCDecodedSubset(w,R,δ,F,G,U,a,e,E)⟫

include C in
theorem program_packet_exists (w R θ A P a b t u extra:M.Domain):
    ∃D,LCProgramPacket (M:=M) D w R θ A P a b t u extra:=by
  obtain ⟨v7,k7⟩:=I.total u extra
  obtain ⟨v6,k6⟩:=I.total t v7
  obtain ⟨v5,k5⟩:=I.total b v6
  obtain ⟨v4,k4⟩:=I.total a v5
  obtain ⟨v3,k3⟩:=I.total P v4
  obtain ⟨v2,k2⟩:=I.total A v3
  obtain ⟨v1,k1⟩:=I.total θ v2
  obtain ⟨v0,k0⟩:=I.total R v1
  obtain ⟨D,k⟩:=I.total w v0
  exact ⟨D,v0,v1,v2,v3,v4,v5,v6,v7,k,k0,k1,k2,k3,k4,k5,k6,k7⟩

include C in
theorem program_packet_unique {D w R θ A P a b t u extra w' R' θ' A' P' a' b' t' u' extra':M.Domain}
    (l:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (r:LCProgramPacket (M:=M) D w' R' θ' A' P' a' b' t' u' extra'):
    w=w'∧R=R'∧θ=θ'∧A=A'∧P=P'∧a=a'∧b=b'∧t=t'∧u=u'∧extra=extra':=by
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,k,k0,k1,k2,k3,k4,k5,k6,k7⟩:=l
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7,l,l0,l1,l2,l3,l4,l5,l6,l7⟩:=r
  obtain ⟨rfl,rfl⟩:=I.injective k l
  obtain ⟨rfl,rfl⟩:=I.injective k0 l0
  obtain ⟨rfl,rfl⟩:=I.injective k1 l1
  obtain ⟨rfl,rfl⟩:=I.injective k2 l2
  obtain ⟨rfl,rfl⟩:=I.injective k3 l3
  obtain ⟨rfl,rfl⟩:=I.injective k4 l4
  obtain ⟨rfl,rfl⟩:=I.injective k5 l5
  obtain ⟨rfl,rfl⟩:=I.injective k6 l6
  obtain ⟨rfl,rfl⟩:=I.injective k7 l7
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

noncomputable def subset_test_formula (ψ:UnarySchema 4):Formula 1 4:=
  .existsE (.existsE (.existsE (.existsE (.conj
    (lcSubsetRead_m (.bound 7) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (pred_m ψ (fun i=>[.bound 3,.bound 6,.bound 1,.newest].get i) (.bound 2))))))

theorem subset_test_closed (ψ:UnarySchema 4):(subset_test_formula ψ).FreeClosed:=by
  simp only [subset_test_formula,Definitional.Formula.FreeClosed]
  exact ⟨lcSubsetRead_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl,
    pred_m_freeClosed _ _ _ (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))) rfl⟩

include C in
theorem subset_test_read (ψ:UnarySchema 4) (r H c D:M.Domain):
    Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) (subset_test_formula ψ)↔
    ∃δ E v extra,LCSubsetRead C D H r δ E v extra∧
      ψ.denote (⟨fun i=>[δ,c,v,extra].get i,fun _=>D⟩:Env M 4) E:=by
  simp only [subset_test_formula,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    lcSubsetRead_sat_l C,pred_sat_l]
  apply exists_congr
  intro δ
  apply exists_congr
  intro E
  apply exists_congr
  intro v
  apply exists_congr
  intro extra
  apply and_congr Iff.rfl
  rw [UnarySchema.denote_iff,UnarySchema.denote_iff]
  exact Formula.closed_env_l ψ.code.erase ψ.code.closed
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))))

#print axioms subset_test_read
end UltimateL.RouteCol.LCFD
