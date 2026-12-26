import ColumnLCFDStrongNormalityPrior
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Common point for four actual GX-large sets, without assuming
    determinacy of their intersection or joint goodness. -/
theorem gx_four_intersect {w R θ A P a b t u extra Ar J idx z o Pack D c d Tfin X Y B C0:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o) (zw:M.mem z w) (ow:M.mem o w) (ne:z≠o)
    (ct:M.mem c θ) (dr:M.mem d R) (dq:LCQuery (M:=M) T.Q T.H c d)
    (space:Fseq_space_d I w w Tfin) (number:Gs_number_d I w Tfin idx)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) counted_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (lx:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o X)
    (ly:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o Y)
    (lb:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B)
    (lc:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o C0):
    ∃i,M.mem i T.len∧M.mem i X∧M.mem i Y∧M.mem i B∧M.mem i C0:=by
  obtain ⟨v0,_,v0w⟩:=real.1.1.1
  obtain ⟨v1,s1,v1w⟩:=real.1.1.2 v0 v0w
  obtain ⟨v2,s2,v2w⟩:=real.1.1.2 v1 v1w
  have ne01:v0≠v1:=fun h=>KP.mem_irrefl_d K v1 (h ▸ s1.predecessor_mem)
  have ne12:v1≠v2:=fun h=>KP.mem_irrefl_d K v2 (h ▸ s2.predecessor_mem)
  have ne02:v0≠v2:=fun h=>KP.mem_irrefl_d K v2 (h ▸ ((real.1.isOrdinal K).mem v2w).transitive v1 s2.predecessor_mem v0 s1.predecessor_mem)
  obtain ⟨v3,s3,v3w⟩:=real.1.1.2 v2 v2w
  have ne23:v2≠v3:=fun h=>KP.mem_irrefl_d K v3 (h ▸ s3.predecessor_mem)
  have v1v3: M.mem v1 v3:=((real.1.isOrdinal K).mem v3w).transitive v2 s3.predecessor_mem v1 s2.predecessor_mem
  have ne13:v1≠v3:=fun h=>KP.mem_irrefl_d K v3 (h ▸ v1v3)
  have v0v3: M.mem v0 v3:=((real.1.isOrdinal K).mem v3w).transitive v1 v1v3 v0 s1.predecessor_mem
  have ne03:v0≠v3:=fun h=>KP.mem_irrefl_d K v3 (h ▸ v0v3)
  obtain ⟨W0,w0⟩:=KP.exists_pair K X Y
  obtain ⟨W1,w1⟩:=KP.exists_pair K B C0
  obtain ⟨W,wr⟩:=KP.exists_unionOfTwo K W0 W1
  have xW:M.mem X W:=(wr X).mpr (.inl ((w0 X).mpr (.inl rfl)))
  have yW:M.mem Y W:=(wr Y).mpr (.inl ((w0 Y).mpr (.inr rfl)))
  have bW:M.mem B W:=(wr B).mpr (.inr ((w1 B).mpr (.inl rfl)))
  have cW:M.mem C0 W:=(wr C0).mpr (.inr ((w1 C0).mpr (.inr rfl)))
  obtainₛ (point) F,ff,fr:=⟪n∈w ↦ v∈W | (n=v0∧v=X)∨(n=v1∧v=Y)∨(n=v2∧v=B)∨(n≠v0∧n≠v1∧n≠v2∧v=C0)⟫ using I
  case value =>
    intro n nw
    by_cases a:n=v0
    · exact ⟨X,xW,.inl ⟨a,rfl⟩,fun q h=>h.elim (fun h=>h.2.symm)
        (fun h=>h.elim (fun h=>(ne01 (a.symm.trans h.1)).elim) (fun h=>h.elim
          (fun h=>(ne02 (a.symm.trans h.1)).elim) (fun h=>(h.1 a).elim)))⟩
    · by_cases b:n=v1
      · exact ⟨Y,yW,.inr (.inl ⟨b,rfl⟩),fun q h=>h.elim (fun h=>(a h.1).elim)
          (fun h=>h.elim (fun h=>h.2.symm) (fun h=>h.elim (fun h=>(ne12 (b.symm.trans h.1)).elim)
            (fun h=>(h.2.1 b).elim)))⟩
      · by_cases d:n=v2
        · exact ⟨B,bW,.inr (.inr (.inl ⟨d,rfl⟩)),fun q h=>h.elim (fun h=>(a h.1).elim)
            (fun h=>h.elim (fun h=>(b h.1).elim) (fun h=>h.elim (fun h=>h.2.symm) (fun h=>(h.2.2.1 d).elim)))⟩
        · exact ⟨C0,cW,.inr (.inr (.inr ⟨a,b,d,rfl⟩)),fun q h=>h.elim (fun h=>(a h.1).elim)
            (fun h=>h.elim (fun h=>(b h.1).elim) (fun h=>h.elim (fun h=>(d h.1).elim) (fun h=>h.2.2.2.symm)))⟩
  have all n V (nw:M.mem n w) (nv:Rd_entry_d n V F):LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o V:=by
    rcases ((fr n V).mp nv).2 with h|h|h|h
    · exact h.2.symm ▸ lx
    · exact h.2.symm ▸ ly
    · exact h.2.symm ▸ lb
    · exact h.2.2.2.symm ▸ lc
  obtain ⟨i,ii,haveAll⟩:=gx_countably_intersects C T real prod inj pack arith zw ow ne ct dr dq space number deck ff.1
    (fun n nw=>by obtain ⟨V,_,nv⟩:=ff.2.2 n nw;exact ⟨V,nv⟩) all
  exact ⟨i,ii,haveAll v0 X v0w ((fr v0 X).mpr ⟨v0w,.inl ⟨rfl,rfl⟩⟩),
    haveAll v1 Y v1w ((fr v1 Y).mpr ⟨v1w,.inr (.inl ⟨rfl,rfl⟩)⟩),
    haveAll v2 B v2w ((fr v2 B).mpr ⟨v2w,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩),
    haveAll v3 C0 v3w ((fr v3 C0).mpr ⟨v3w,.inr (.inr (.inr ⟨Ne.symm ne03,Ne.symm ne13,Ne.symm ne23,rfl⟩))⟩)⟩

#print axioms gx_four_intersect
end UltimateL.RouteCol.LCFD
