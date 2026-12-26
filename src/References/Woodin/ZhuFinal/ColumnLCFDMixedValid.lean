import ColumnLCFDGXPayoff
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

-- tag 0 is an ordinary truth atom; tag 1 is an instruction
-- (syntax number, fixed real parameter), whose children are precisely
-- the reals satisfying the encoded binary test.
set_predicate LCMixedAtom / lcMixedAtom_m (P w R z o H c r) in M using Z,I,Z.1 :=
  ⟪∃t∈R,∃v∈R,GhSplit(w,r,t,v)∧
    ((rd_entry0_sat_l(z,z,t)∧LCPackedAtom(P,H,c,v))∨rd_entry0_sat_l(z,o,t))⟫
set_predicate LCMixedEdge / lcMixedEdge_m (P w R z o H c r s) in M using Z,I,Z.1 :=
  ⟪∃t∈R,∃v∈R,GhSplit(w,r,t,v)∧rd_entry0_sat_l(z,o,t)∧
    ∃n∈R,∃y∈R,GhSplit(w,v,n,y)∧
      ∃u∈R,∃a∈R,GhSplit(w,u,y,s)∧GhSplit(w,a,n,u)∧LCPackedAtom(P,H,c,a)⟫
set_predicate LCMixedPost / lcMixedPost_m (P w R z o H c U) in M using Z,I,Z.1 :=
  ⟪U⊆R∧∀r∈U,LCMixedAtom(P,w,R,z,o,H,c,r)∧∀s∈R,LCMixedEdge(P,w,R,z,o,H,c,r,s)→s∈U⟫
set_predicate LCMixedValid / lcMixedValid_m (P w R z o H c r) in M using Z,I,Z.1 :=
  ⟪∃U,r∈U∧LCMixedPost(P,w,R,z,o,H,c,U)⟫
set_predicate LCMixedQuery / lcMixedQuery_m (P H c r) in M using Z,I,Z.1 :=
  ⟪∃w R X model C N z o t u D,LCAtomPacket(P,w,R,X,model,C,N,z,o,t,u,D)∧
    LCMixedValid(P,w,R,z,o,H,c,r)⟫

noncomputable def mixed_schema : UnarySchema 3:=
  ⟨closedₛ lcMixedQuery_m (.bound 3) (.bound 1) (.bound 2) .newest⟩

theorem mixed_valid_set {P w R z o H c:M.Domain}:
    ∃V,LCMixedPost Z P w R z o H c V∧∀r,M.mem r V↔LCMixedValid Z P w R z o H c r:=by
  obtainₛ V,vr:=⟪r∈R | LCMixedValid(P,w,R,z,o,H,c,r)⟫
  have read r:M.mem r V↔LCMixedValid Z P w R z o H c r:=
    ⟨fun h=>((vr r).mp h).2,fun h=>by
      obtain ⟨U,ru,post⟩:=h
      exact (vr r).mpr ⟨post.1 r ru,U,ru,post⟩⟩
  refine ⟨V,⟨fun r rv=>((vr r).mp rv).1,?_⟩,read⟩
  intro r rv
  obtain ⟨U,ru,post⟩:=(read r).mp rv
  exact ⟨(post.2 r ru).1,fun s sr edge=>(read s).mpr ⟨U,(post.2 r ru).2 s sr edge,post⟩⟩

theorem mixed_valid_equation {P w R z o H c r:M.Domain}:
    LCMixedValid Z P w R z o H c r↔M.mem r R∧LCMixedAtom Z P w R z o H c r∧
      ∀s,M.mem s R→LCMixedEdge Z P w R z o H c r s→LCMixedValid Z P w R z o H c s:=by
  constructor
  · rintro ⟨U,ru,post⟩
    exact ⟨post.1 r ru,(post.2 r ru).1,fun s sr es=>⟨U,(post.2 r ru).2 s sr es,post⟩⟩
  · rintro ⟨rr,atom,next⟩
    obtain ⟨V,post,read⟩:=mixed_valid_set Z (P:=P) (w:=w) (R:=R) (z:=z) (o:=o) (H:=H) (c:=c)
    obtain ⟨W,wr⟩:=KP.exists_insert K V r
    have good:LCMixedPost Z P w R z o H c W:=by
      refine ⟨fun s sw=>((wr s).mp sw).elim (post.1 s) (fun e=>e.symm ▸ rr),?_⟩
      intro s sw
      rcases (wr s).mp sw with sv|rfl
      · exact ⟨(post.2 s sv).1,fun t tr st=>(wr t).mpr (.inl ((post.2 s sv).2 t tr st))⟩
      · exact ⟨atom,fun t tr st=>(wr t).mpr (.inl ((read t).mpr (next t tr st)))⟩
    exact ⟨W,(wr r).mpr (.inr rfl),good⟩

include Z in
theorem mixed_schema_read {P w R X model C N z o t u D H c r:M.Domain}
    (pack:LCAtomPacket (M:=M) P w R X model C N z o t u D):
    mixed_schema.denote (⟨fun i=>[H,c,P].get i,fun _=>P⟩:Env M 3) r↔
      LCMixedValid Z P w R z o H c r:=by
  have sat:mixed_schema.denote (⟨fun i=>[H,c,P].get i,fun _=>P⟩:Env M 3) r↔
      LCMixedQuery Z P H c r:=by
    simp only [mixed_schema,schema_eval,lcMixedQuery_sat_l Z];rfl
  refine sat.trans ⟨?_,fun h=>⟨w,R,X,model,C,N,z,o,t,u,D,pack,h⟩⟩
  rintro ⟨w',R',X',model',C',N',z',o',t',u',D',p',h⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=atom_packet_unique Z pack p'
  exact h

include Z in
theorem mixed_atom_normal {P w R z o H c r v t:M.Domain}
    (real:Baire_d I w R) (rr:M.mem r R) (tr:M.mem t R) (vr:M.mem v R)
    (split:GhSplit Z w r t v) (mark:Rd_entry_d z z t) (ne:z≠o):
    LCMixedValid Z P w R z o H c r↔LCPackedAtom Z P H c v:=by
  have fn:=((real.2 t).mp tr).1
  constructor
  · intro h
    obtain ⟨t',_,v',_,sp,atom|bad⟩:=((mixed_valid_equation Z).mp h).2.1
    · obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split sp
      exact atom.2
    · obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split sp
      exact (ne (fn.2 z z o mark bad)).elim
  · intro a
    refine (mixed_valid_equation Z).mpr ⟨rr,⟨t,tr,v,vr,split,.inl ⟨mark,a⟩⟩,?_⟩
    rintro s sr ⟨t',_,v',_,sp,bad,_⟩
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split sp
    exact (ne (fn.2 z z o mark bad)).elim

include Z in
theorem mixed_atom_instruction {P w R z o H c r v t:M.Domain}
    (rr:M.mem r R) (tr:M.mem t R) (vr:M.mem v R)
    (split:GhSplit Z w r t v) (mark:Rd_entry_d z o t):
    LCMixedValid Z P w R z o H c r↔
      ∀s,M.mem s R→LCMixedEdge Z P w R z o H c r s→LCMixedValid Z P w R z o H c s:=by
  exact (mixed_valid_equation Z).trans ⟨fun h=>h.2.2,
    fun h=>⟨rr,⟨t,tr,v,vr,split,.inr mark⟩,h⟩⟩

#print axioms mixed_valid_equation
#print axioms mixed_schema_read
#print axioms mixed_atom_normal
#print axioms mixed_atom_instruction
end UltimateL.RouteCol.LCFD
