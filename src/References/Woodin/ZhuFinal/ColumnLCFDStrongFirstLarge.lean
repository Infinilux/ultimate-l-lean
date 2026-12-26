import ColumnLCFDStrongFirst
import ColumnLCFDGXFour
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Semantic S1 is large by the actual four-set common-response
argument; the three source sets need not themselves be OD in the
one-good position. Only the semantic S1 payoff is decided. -/
theorem gx_strong_first_large {w R θ A P a b t u extra Ar J idx z o Pack D D0 c d0 Tfin
    h eη e X Y B S1 V:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pack:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o) (zw:M.mem z w) (ow:M.mem o w) (ne:z≠o)
    (ct:M.mem c θ) (dr:M.mem d0 R) (dq:LCQuery (M:=M) T.Q T.H c d0)
    (space:Fseq_space_d I w w Tfin) (number:Gs_number_d I w Tfin idx)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D0].get i,fun _=>D0⟩:Env M 4) counted_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (lx:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o X)
    (ly:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o Y)
    (lb:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B)
    (long:∀i,M.mem i X→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,M.mem s.a s.c)
    (less:∀i,M.mem i Y→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
      ∃v η,Rd_entry_d s.a v h∧LCProxyEtaRank C D s.c eη η∧M.mem v η)
    (cover:∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
      ∃η,LCProxyEtaRank C D s.c eη η∧∀α,M.mem α η→∃r,M.mem r R∧LCSelectedFibreMember C D s.c e α r)
    (unique:∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
      ∀η η',LCProxyEtaRank C D s.c eη η→LCProxyEtaRank C D s.c eη η'→η=η')
    (read:LCStrongFirstSet C D T.H T.len T.κ h eη e S1)
    (pay:LCGXPayoff Z w R Ar J T.Q T.H c T.len S1 V)
    (det:Det_d I w R Tfin V):
    LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o S1:=by
  obtainₛ C0,cr:=⟪i∈T.len | i∉S1⟫
  rcases gx_determined_large C (fun i is=>((read i).mp is).1) cr pay det with yes|no
  · exact yes
  · obtain ⟨i,ii,ix,iy,ib,ic⟩:=gx_four_intersect C T real prod inj pack arith zw ow ne ct dr dq space number deck lx ly lb no
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨v,η,ent,rank,ve⟩:=less i iy s
    obtain ⟨η',rank',hit⟩:=cover i ib s
    obtain rfl:=unique i ii s η η' rank rank'
    have point:LCStrongFirstPoint C D T.H T.κ h eη e i:=
      (strong_first_point_read C T ii s).mpr ⟨long i ix s,v,η,ent,rank,ve,
        fun α ae=>by obtain ⟨r,_,rr⟩:=hit α ae;exact ⟨r,rr⟩⟩
    exact (((cr i).mp ic).2 ((read i).mpr ⟨ii,point⟩)).elim

#print axioms gx_strong_first_large
end UltimateL.RouteCol.LCFD
