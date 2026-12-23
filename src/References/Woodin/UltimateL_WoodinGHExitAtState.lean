import UltimateL_WoodinGHAnchoredRankExit
import UltimateL_WoodinGHMoveDerivation
import UltimateL_WoodinGHRichPoint

/-! An actual upper decoding frame, colored by the particular old opcode and
old assignment at which its signed split produces a new witness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 3200000 in
set_predicate GhExitTape / ghExitTape_m (w q x α U m F k g) in M using J, Z.1 :=
  ⟪∃ z p t e a s n f, oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧
    Sc_num_d(w,a,z) ∧ oc_seq_sat_l(w,s,p) ∧ (∀ i, ¬i ∈ e) ∧ n ∈ w ∧
    Formula.satisfies_isFunctionFromTo_iff(s,n,U) ∧ Senv_fill_d(w,e,n,s,f) ∧
    Senv_update_d(f,e,x,g) ∧ Sformula_d(w,a,m,F,k)⟫

set_option maxHeartbeats 3600000 in
set_predicate GhExitBody / ghExitBody_m (w U V S D E m F k g r u) in M using J, Z, Z.1 :=
  ⟪r ∈ m ∧ u ∈ D ∧ ghNegReach_sat_l(w,U,F,k,g,r,u) ∧ ∃ d i j v b,
    rd_entry0_sat_l(r,d,F) ∧ gh_ex_edge_read(d,i,j) ∧ i ∈ w ∧ j ∈ r ∧
    v ∈ V ∧ ¬v ∈ U ∧ Senv_update_d(u,i,v,b) ∧ Ssat_d(V,S,E,F,m,j,b) ∧
    ∀ z ∈ U, ∀ b', Senv_update_d(u,i,z,b') → ¬Ssat_d(V,S,E,F,m,j,b')⟫

set_option maxHeartbeats 4000000 in
set_predicate GhExitAt / ghExitAt_m (w q x α U V D E r u) in M using J, Z, Z.1 :=
  ⟪∃ m F k g c c' R S G H, GhExitTape(w,q,x,α,U,m,F,k,g) ∧
    Smem_d(c,U,R) ∧ Smem_d(c',V,S) ∧ Seval_d(U,R,D,F,m,G) ∧ Seval_d(V,S,E,F,m,H) ∧
    Ssat_d(U,R,D,F,m,k,g) ∧ ¬Ssat_d(V,S,E,F,m,k,g) ∧ GhExitBody(w,U,V,S,D,E,m,F,k,g,r,u)⟫

theorem gh_exit_state_of_anchor {w q x α U V D E : M.Domain} (hw : M.IsOmega w)
    (exit : GhAnchoredRankExit Z w q x α U V D E) :
    ∃ r u, M.mem r w ∧ M.mem u D ∧ GhExitAt Z w q x α U V D E r u := by
  obtain ⟨z,p,t,e,a,s,n,f,g,m,F,k,c,c',R,S,G,H,pt,pq,sc,sq,ez,nw,par,fill,up,program,
    str₀,str₁,old,new,yes,no,r,d,i,j,u,v,b,rm,ud,reach,opcode,ex,iw,jr,vv,vu,upd,hit,absent⟩ := exit
  exact ⟨r,u,hw.transitive K m program.2.1.1 r rm,ud,m,F,k,g,c,c',R,S,G,H,
    ⟨z,p,t,e,a,s,n,f,pt,pq,sc,sq,ez,nw,par,fill,up,program⟩,str₀,str₁,old,new,yes,no,
    rm,ud,reach,d,i,j,v,b,opcode,ex,iw,jr,vv,vu,upd,hit,absent⟩

variable (pat : BinarySchema 1)
set_option maxHeartbeats 5200000 in
set_predicate GhStateReply / ghStateReply_m (B w q x y α U D C r u) in M using pat, Z, Z.1, K, J :=
  ⟪Formula.satisfies_isTransitive_iff(C) ∧ rd_closed_sat_l(C) ∧ B ∈ C ∧ w ∈ C ∧
    GhCutDecodes(C,q,y) ∧ GhRichPoint(C,q,y) ∧ ∃ V E,
    GhMoveDomain(C,q,V) ∧ (E ∈ C ∧ ∀ h ∈ C, h ∈ E ↔ Formula.satisfies_isFunctionFromTo_iff(h,w,V)) ∧
    GhExitAt(w,q,x,α,U,V,D,E,r,u)⟫

end UltimateL.Intro.RankMarker