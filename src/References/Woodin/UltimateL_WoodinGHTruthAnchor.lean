import UltimateL_WoodinGHTruthRows
import UltimateL_WoodinGHHoldNested

/-! Start with the decoder's own answer at the real x. Keep the exact tape,
initial environment, two membership relations, terminal state, new witness
and updated environment visible to subsequent arguments. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w U R D V S E m F k g r u l h v b c a G H : M.Domain}

variable {B C q x y α β : M.Domain}

set_option maxHeartbeats 5000000 in
/-- An internal certificate with all shared parameters exposed. -/
set_predicate GhTruthAt / ghTruthAt_m (w q x α U V D E m F k g R S r u v b) in M using J, Z, Z.1 :=
  ⟪GhExitTape(w,q,x,α,U,m,F,k,g) ∧
    (∃ c a G H, Smem_d(c,U,R) ∧ Smem_d(a,V,S) ∧
      Seval_d(U,R,D,F,m,G) ∧ Seval_d(V,S,E,F,m,H)) ∧
    GhTruthExit(w,U,R,D,V,S,E,F,m,k,g,r,u,v,b)⟫

/-- Project to the existing interface at exactly (r,u,v,b). -/
theorem gh_truth_hold (atV : GhTruthAt Z w q x α U V D E m F k g R S r u v b) :
    GhHoldAt Z w q x α U V D E r u v b := by
  obtain ⟨tape,⟨c,a,G,H,sm,sn,ev,ev'⟩,reach,neg,wit⟩ := atV
  have marked := gh_truth_syntax Z reach neg
  obtain ⟨_,_,⟨yes,no⟩,rm,ud,_⟩ := reach
  exact ⟨m,F,k,g,c,a,R,S,G,H,tape,sm,sn,ev,ev',yes,no,rm,ud,marked,wit⟩

set_option maxHeartbeats 4600000 in
/-- The earlier rank-exit theorem supplies only the actual root data here.
Its syntactic endpoint is discarded *before* minimizing among true splits.
No elementary map is required between the two answers. -/
theorem gh_truth_anchor (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.MemberSubset B C)
    (first : GhCutFrame Z B w q x α U D) (second : GhCutFrame Z C w q y β V E)
    (ne : y ≠ x) :
    ∃ m F k g R S r u v b, M.mem r w ∧ M.mem u D ∧ ¬ M.mem v B ∧
      GhTruthAt Z w q x α U V D E m F k g R S r u v b ∧
      GhHoldAt Z w q x α U V D E r u v b := by
  obtain rfl := gh_move_height Z first second
  obtain ⟨uv,de,stable,out⟩ := gh_hold_nested Z tb rb tc bc first second
  obtain ⟨z,p,t,e,o,s,n,f,g,m,F,k,c,a,R,S,G,H,pt,pq,sc,sq,zero,nw,par,fill,up,
    program,sm,sn,ev,ev',yes,no,_⟩ :=
    (gh_rich_anchored_rank_exit Z hw tb rb tc rc bc first second ne).1
  have tape : GhExitTape Z w q x α U m F k g :=
    ⟨z,p,t,e,o,s,n,f,pt,pq,sc,sq,zero,nw,par,fill,up,program⟩
  have gd := gh_hold_sat_mem Z program.2.1 ev program.2.2 yes
  obtain ⟨r,u,v,b,exit⟩ := gh_truth_rank_exit Z stable uv de sm sn program.2.1 ev ev'
    program.2.2 gd ⟨yes,no⟩
  have atV : GhTruthAt Z w q x α U V D E m F k g R S r u v b :=
    ⟨tape,⟨c,a,G,H,sm,sn,ev,ev'⟩,exit⟩
  have hold := gh_truth_hold Z atV
  obtain ⟨_,vv,vu⟩ := gh_hold_exit Z hold
  exact ⟨m,F,k,g,R,S,r,u,v,b,hw.transitive K m program.2.1.1 r exit.1.2.2.2.1,
    exit.1.2.2.2.2.1,out v vv vu,atV,hold⟩

end UltimateL.Intro.RankMarker
