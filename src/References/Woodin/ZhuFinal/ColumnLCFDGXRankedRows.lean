import ColumnLCFDGXRankedCoverage
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCGXProgramWinnerRow / lcGXProgramWinnerRow_m (w R idx z o G U e i role σ) in M using C,Z,I,Z.1 :=
  ⟪∃r∈R,rd_entry0_sat_l(r,i,G)∧rd_entry0_sat_l(e,r,U)∧
    ∃x∈R,∃v∈R,GhSplit(w,r,x,v)∧
      ∃t∈R,∃u∈R,GhSplit(w,v,t,u)∧rd_entry0_sat_l(z,role,t)∧
        (role=z∨role=o)∧re_sat_l(idx,u,σ)⟫
set_predicate LCGXScopedWinner / lcGXScopedWinner_m (D H e i role σ) in M using C,Z,I,Z.1 :=
  ⟪∃w R θ A P a b t u extra Ar J idx z o δ F G U,
    LCProgramPacket(D,w,R,θ,A,P,a,b,t,u,extra)∧LCGXArithmetic(extra,Ar,J,idx,z,o)∧δ∈θ∧
      LCScopedCoding(w,R,A,H,δ,P,a,b,t,u,F,G,U)∧LCGXProgramWinnerRow(w,R,idx,z,o,G,U,e,i,role,σ)⟫

include C in
theorem scoped_coding_unique {θ w R A H P a b t u δ δ' F G U F' G' U':M.Domain}
    (oθ:M.IsOrdinal θ) (dt:M.mem δ θ) (dt':M.mem δ' θ)
    (l:LCScopedCoding C w R A H δ P a b t u F G U)
    (r:LCScopedCoding C w R A H δ' P a b t u F' G' U'):
    δ=δ'∧F=F'∧G=G'∧U=U':=by
  obtain rfl:=clock_compare C oθ dt dt' l.1 r.1
  obtain rfl:=vp_graph_eq_of_read Z l.2.1.1 r.2.1.1 (fun x i=>(l.2.1.2 x i).trans (r.2.1.2 x i).symm)
  obtain rfl:=vp_graph_eq_of_read Z l.2.2.1.1 r.2.2.1.1 (fun x i=>(l.2.2.1.2 x i).trans (r.2.2.1.2 x i).symm)
  exact ⟨rfl,rfl,rfl,vp_program_chart_unique Z l.2.2.2 r.2.2.2⟩

include C in
theorem gx_scoped_winner_read {D w R θ A P a b t u extra Ar J idx z o H δ F G U e i role σ:M.Domain}
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (oθ:M.IsOrdinal θ) (dt:M.mem δ θ)
    (sc:LCScopedCoding C w R A H δ P a b t u F G U):
    LCGXScopedWinner C D H e i role σ↔LCGXProgramWinnerRow C w R idx z o G U e i role σ:=by
  refine ⟨?_,fun h=>⟨w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,δ,F,G,U,pack,arith,dt,sc,h⟩⟩
  rintro ⟨w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',δ',F',G',U',pack',arith',dt',sc',row⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pack'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith arith'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=scoped_coding_unique C oθ dt dt' sc sc'
  exact row

include C in
theorem gx_program_winner_mono {w R idx z o G U G' U' e i role σ:M.Domain}
    (gs:∀r i,Rd_entry_d r i G'→Rd_entry_d r i G)
    (us:∀e r,Rd_entry_d e r U'→Rd_entry_d e r U)
    (row:LCGXProgramWinnerRow C w R idx z o G' U' e i role σ):
    LCGXProgramWinnerRow C w R idx z o G U e i role σ:=by
  obtain ⟨r,rr,ri,er,rest⟩:=row
  exact ⟨r,rr,gs r i ri,us e r er,rest⟩

include C in
theorem gx_program_winner_target {w R Ar J Q H c len T idx z o κ F G U γ Y A e i role σ:M.Domain}
    (real:Baire_d I w R)
    (ff:M.IsSetFunction I F) (gc:VpPairNorm Z w R κ F G)
    (target:LCGXRankedTarget C w R Ar J Q H c len T idx z o κ G γ Y A)
    (safe:GhSafe (M:=M) R U A e)
    (row:LCGXProgramWinnerRow C w R idx z o G U e i role σ):
    M.mem i κ∧
      ((M.mem i γ∧∃B,Rd_entry_d i B Y∧LCGXWinner C w R Ar J Q H c len T z o B role σ)∨
        (¬M.mem i γ∧LCGXWinner C w R Ar J Q H c len T z o len role σ)):=by
  obtain ⟨r,rr,ri,er,x,xr,v,vr,spl,t,tr,u,ur,vu,mark,_,decode⟩:=row
  obtain ⟨_,x',_,v',_,spl',j,jk,rj,choice⟩:=(target r).mp (safe r rr er)
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl spl'
  obtain ⟨_,ik,x0,_,v0,_,sp0,xi⟩:=(gc.2 r i).mp ri
  obtain ⟨_,_,x1,_,v1,_,sp1,xj⟩:=(gc.2 r j).mp rj
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 sp0 sp1
  obtain rfl:=ff.2 x0 i j xi xj
  exact ⟨ik,choice.imp
    (fun ⟨ig,B,ib,code⟩=>⟨ig,B,ib,gx_witness_code_read C real code tr vu mark decode⟩)
    (fun ⟨ig,code⟩=>⟨ig,gx_witness_code_read C real code tr vu mark decode⟩)⟩

/-- Local rank coverage supplies actual old valid strategy codes.
No family-wide representatives chosen and no equality of local/global
programs assumed: only the genuine monotone inclusion is used. -/
theorem gx_program_winner_hit {w R Ar J Q H c len T idx z o κ F G U γ Y A e G' U' i:M.Domain}
    (_real:Baire_d I w R) (_ff:M.IsSetFunction I F) (_gc:VpPairNorm Z w R κ F G)
    (target:LCGXRankedTarget C w R Ar J Q H c len T idx z o κ G γ Y A)
    (safe:GhSafe (M:=M) R U A e)
    (_gs:∀r i,Rd_entry_d r i G'→Rd_entry_d r i G)
    (us:∀e r,Rd_entry_d e r U'→Rd_entry_d e r U)
    (hit:GhMeets (M:=M) R G' U' e i):
    ∃role σ,LCGXProgramWinnerRow C w R idx z o G' U' e i role σ:=by
  obtain ⟨r,rr,er,ri⟩:=hit
  obtain ⟨_,x,xr,v,vr,spl,j,jk,rj,choice⟩:=(target r).mp (safe r rr (us e r er))
  have code:∃B,LCGXWitnessCode C w R Ar J Q H c len T idx z o B v:=
    choice.elim (fun ⟨_,B,_,code⟩=>⟨B,code⟩) (fun ⟨_,code⟩=>⟨len,code⟩)
  obtain ⟨B,_,t,tr,u,ur,vu,role,σ,mark,dec,win⟩:=code
  have role':(∀x,M.mem x role↔M.mem x z)∨(∀x,M.mem x role↔M.mem x o):=
    (gx_winner_shape C win).1.imp (fun (eq:role=z)=>eq ▸ fun _=>Iff.rfl) (fun (eq:role=o)=>eq ▸ fun _=>Iff.rfl)
  exact ⟨role,σ,r,rr,ri,er,x,xr,v,vr,spl,t,tr,u,ur,vu,mark,role',dec⟩

#print axioms gx_scoped_winner_read
#print axioms gx_program_winner_target
#print axioms gx_program_winner_hit
end UltimateL.RouteCol.LCFD
