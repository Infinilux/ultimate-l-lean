import ColumnLCFDSubsetTest
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem clock_compare {θ H a b:M.Domain} (oθ:M.IsOrdinal θ)
    (at':M.mem a θ) (bt:M.mem b θ)
    (l:LCClockLeast (M:=M) H a) (r:LCClockLeast (M:=M) H b):a=b:=by
  rcases oθ.wellOrder.linear.compare a at' b bt with eq|ab|ba
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (r.2 a ab l.1).elim
  · exact (l.2 b ba r.1).elim

/-- The actual one-subset reflection instance replacing the first part
of LCFD 5.20. The query is a concrete fixed formula, true at the
terminal clock with the signed code obtained by the strategic coding
game. The reflected subset is the exact intersection, not only a
subset or an external encoding. -/
theorem actual_subset_reflection {w R θ Ar J Pack D A P a b t u extra F G U E e Atest y c:M.Domain}
    (T:FixedReflection C packed_atom_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (packet:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (ψ:UnarySchema 4)
    (deck:∀r,M.mem r R→∃v,M.mem v R∧∀H k,M.mem H T.X→M.mem k θ→
      (packed_atom_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) v↔
      Formula.satisfies (⟨fun i=>[r,H,k,D].get i,fun _=>D⟩:Env M 4) (subset_test_formula ψ)))
    (global:LCScopedCoding C w R A T.H T.κ P a b t u F G U)
    (ff:M.IsSetFunction I F) (sub:M.MemberSubset E T.κ)
    (er:M.mem e R) (yr:M.mem y R) (ct:M.mem c θ)
    (bit:VpBitTest Z w R T.κ F a E Atest)
    (safe:GhSafe (M:=M) R U Atest e)
    (hits:∀i,M.mem i T.κ→GhMeets (M:=M) R G U e i)
    (truth:ψ.denote (⟨fun i=>[T.κ,c,y,extra].get i,fun _=>D⟩:Env M 4) E):
    ∃i,M.mem i T.len∧∃s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
      ∃E', (∀α,M.mem α E'↔M.mem α s.a∧M.mem α E)∧
        ψ.denote (⟨fun j=>[s.a,s.c,y,extra].get j,fun _=>D⟩:Env M 4) E':=by
  obtain ⟨r,rr,split⟩:=gh_split_pair Z real er yr
  have dec:=bit_code_original_decode C real ff sub global.2.2.1 bit safe hits
  have test:Formula.satisfies (⟨fun i=>[r,T.H,c,D].get i,fun _=>D⟩:Env M 4) (subset_test_formula ψ):=
    (subset_test_read C ψ ..).mpr ⟨T.κ,E,y,extra,
      ⟨w,R,θ,A,P,a,b,t,u,e,F,G,U,packet,T.kθ,er,yr,split,global,dec⟩,truth⟩
  obtain ⟨v,vr,read⟩:=deck r rr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  obtain ⟨i,ii,s,sat⟩:=fixed_semantic_reflection C T real prod inj ct vr ((read T.H c hx ct).mpr test)
  have tt:Formula.satisfies (⟨fun j=>[r,s.pre,s.c,D].get j,fun _=>D⟩:Env M 4) (subset_test_formula ψ):=
    (read s.pre s.c (fixed_prefix_in C T ii s) s.cθ).mp sat
  obtain ⟨δ,E',y',extra',dec',truth'⟩:=(subset_test_read C ψ ..).mp tt
  obtain ⟨w',R',θ',A',P',a',b',t',u',e',F',G',U',packet',δθ,e'r,y'r,split',small,decoded⟩:=dec'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C packet packet'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split split'
  have δeq:δ=s.a:=clock_compare C ctx.oθ δθ s.aθ small.1 s.clock
  subst δ
  obtain ⟨fread,_,usub⟩:=scoped_coding_restrict C ctx ii s.aθ s.prev small global
  have exactE:=bit_code_decoded_exact C real ff (fun x α h=>((fread x α).mp h).1) usub small.2.2.1 bit safe decoded
  exact ⟨i,ii,s,E',exactE,truth'⟩

#print axioms actual_subset_reflection
end UltimateL.RouteCol.LCFD
