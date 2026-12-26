import ColumnLCFDReflectedAtom
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCAtomPacket / lcAtomPacket_m (P w R X model C N z o t u D) in M :=
  ⟪∃a b c d e f g h i,
    kpair0_sat_l(P,w,a)∧kpair0_sat_l(a,R,b)∧kpair0_sat_l(b,X,c)∧
    kpair0_sat_l(c,model,d)∧kpair0_sat_l(d,C,e)∧kpair0_sat_l(e,N,f)∧
    kpair0_sat_l(f,z,g)∧kpair0_sat_l(g,o,h)∧kpair0_sat_l(h,t,i)∧kpair0_sat_l(i,u,D)⟫
set_predicate LCPackedAtom / lcPackedAtom_m (P H c r) in M using Z,I,Z.1 :=
  ⟪∃w R X model C N z o t u D,
    LCAtomPacket(P,w,R,X,model,C,N,z,o,t,u,D)∧
    LCFormulaAtom(w,R,X,model,C,N,z,o,t,u,D,H,c,r)⟫

include Z in
theorem atom_packet_exists (w R X model C N z o t u D:M.Domain):
    ∃P,LCAtomPacket (M:=M) P w R X model C N z o t u D:=by
  obtain ⟨i,iu⟩:=I.total u D
  obtain ⟨h,hi⟩:=I.total t i
  obtain ⟨g,gh⟩:=I.total o h
  obtain ⟨f,fg⟩:=I.total z g
  obtain ⟨e,ef⟩:=I.total N f
  obtain ⟨d,de⟩:=I.total C e
  obtain ⟨c,cd⟩:=I.total model d
  obtain ⟨b,bc⟩:=I.total X c
  obtain ⟨a,ab⟩:=I.total R b
  obtain ⟨P,pa⟩:=I.total w a
  exact ⟨P,a,b,c,d,e,f,g,h,i,pa,ab,bc,cd,de,ef,fg,gh,hi,iu⟩

include Z in
theorem atom_packet_unique {P w R X model C N z o t u D w' R' X' model' C' N' z' o' t' u' D':M.Domain}
    (l:LCAtomPacket (M:=M) P w R X model C N z o t u D)
    (r:LCAtomPacket (M:=M) P w' R' X' model' C' N' z' o' t' u' D'):
    w=w'∧R=R'∧X=X'∧model=model'∧C=C'∧N=N'∧z=z'∧o=o'∧t=t'∧u=u'∧D=D':=by
  obtain ⟨a,b,c,d,e,f,g,h,i,pa,ab,bc,cd,de,ef,fg,gh,hi,iu⟩:=l
  obtain ⟨a',b',c',d',e',f',g',h',i',pa',ab',bc',cd',de',ef',fg',gh',hi',iu'⟩:=r
  obtain ⟨rfl,rfl⟩:=I.injective pa pa'
  obtain ⟨rfl,rfl⟩:=I.injective ab ab'
  obtain ⟨rfl,rfl⟩:=I.injective bc bc'
  obtain ⟨rfl,rfl⟩:=I.injective cd cd'
  obtain ⟨rfl,rfl⟩:=I.injective de de'
  obtain ⟨rfl,rfl⟩:=I.injective ef ef'
  obtain ⟨rfl,rfl⟩:=I.injective fg fg'
  obtain ⟨rfl,rfl⟩:=I.injective gh gh'
  obtain ⟨rfl,rfl⟩:=I.injective hi hi'
  obtain ⟨rfl,rfl⟩:=I.injective iu iu'
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

noncomputable def packed_atom_schema : UnarySchema 3:=
  ⟨closedₛ lcPackedAtom_m (.bound 3) (.bound 1) (.bound 2) .newest⟩

include Z in
theorem packed_atom_read {P w R X model C N z o t u D:M.Domain}
    (pack:LCAtomPacket (M:=M) P w R X model C N z o t u D)
    (H c r:M.Domain):
    packed_atom_schema.denote (⟨fun i=>[H,c,P].get i,fun _=>P⟩:Env M 3) r↔
      LCFormulaAtom Z w R X model C N z o t u D H c r:=by
  have sat:packed_atom_schema.denote (⟨fun i=>[H,c,P].get i,fun _=>P⟩:Env M 3) r↔
    LCPackedAtom Z P H c r:=by
    simp only [packed_atom_schema,schema_eval,lcPackedAtom_sat_l Z];rfl
  refine sat.trans ⟨?_,?_⟩
  · rintro ⟨w',R',X',model',C',N',z',o',t',u',D',p',truth⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=atom_packet_unique Z pack p'
    exact truth
  · intro truth
    exact ⟨w,R,X,model,C,N,z,o,t,u,D,pack,truth⟩

#print axioms atom_packet_exists
#print axioms packed_atom_read
end UltimateL.RouteCol.LCFD
