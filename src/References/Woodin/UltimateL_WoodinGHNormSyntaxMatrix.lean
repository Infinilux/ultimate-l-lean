import UltimateL_WoodinGHNormSeqMatrix
import UltimateL_WoodinGHReadySyntaxTape
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax

/-! Boundedly read the original syntax table, including every row of
any internally finite formula; no outside standardness assumption. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1500000

set_predicate GhNormProgram / ghNormProgram_m (T w n F) in M using K :=
 ⟪n ∈ w ∧ Fn0_d(n,T,F) ∧ ∀ r∈n,∀ c∈T,rd_entry0_sat_l(r,c,F) → Fb_node_d(w,r,c)⟫
theorem gh_norm_program_delta {d} (T w n F : Term d) : (ghNormProgram_m T w n F).IsDelta0 :=
 .conj (.mem ..) <| .conj (fn0_delta_l ..) <| .forallMem _ <| .forallMem _ <|
 .imp (rd_entry0_delta_l ..) (fb_node_delta_l ..)

theorem gh_norm_program_read {T w n F : M.Domain} (hw : M.IsOmega w) (tr : M.TransitiveSet T) (ft : M.mem F T) :
    GhNormProgram Z T w n F ↔ Sfm_d J w n F := by
  constructor
  · rintro ⟨nw,fn,rows⟩
    have on := (hw.isOrdinal K).mem nw
    have f := fn0_function_l K fn
    refine ⟨nw,⟨on,f.1,f.2.1⟩,?_⟩
    intro r c rc
    obtain ⟨i,iw,j,jw,h|h|h|h⟩ := rows r (fn.bound_l rc).1 c (fn.bound_l rc).2 rc
    · exact .inl ⟨i,j,h,iw,jw⟩
    · exact .inr (.inl ⟨i,j,h,iw,jw⟩)
    · exact .inr (.inr (.inl ⟨i,j,h⟩))
    · exact .inr (.inr (.inr ⟨i,j,h.1,iw,h.2⟩))
  · intro h
    have fn : Fn0_d n T F := fn0_of_function_l K ⟨h.2.1.2.1,h.2.1.2.2,fun r rn=>by
      obtain ⟨c,rc⟩ := (h.2.1.2.2 r).mp rn
      exact ⟨c,(rd_entry_transitive_l tr ft rc).2,rc⟩⟩
    refine ⟨h.1,fn,?_⟩
    intro r rn c _ rc
    have rw := hw.transitive K n h.1 r rn
    rcases h.2.2 r c rc with ⟨i,j,code,iw,jw⟩|⟨i,j,code,iw,jw⟩|⟨i,j,code,ir,jr⟩|⟨i,j,code,iw,jr⟩
    · exact ⟨i,iw,j,jw,.inl code⟩
    · exact ⟨i,iw,j,jw,.inr (.inl code)⟩
    · exact ⟨i,hw.transitive K r rw i ir,j,hw.transitive K r rw j jr,.inr (.inr (.inl ⟨code,ir,jr⟩))⟩
    · exact ⟨i,iw,j,hw.transitive K r rw j jr,.inr (.inr (.inr ⟨code,jr⟩))⟩

set_predicate GhNormNodeMatrix / ghNormNodeMatrix_m (T c z) in M using K :=
 ⟪∃ k∈T,∃ p∈T,∃ i∈T,∃ j∈T,∃ t∈T,kpair0_sat_l(c,k,p) ∧ kpair0_sat_l(p,i,j) ∧
   GhNormPairMatrix(T,i,j,t) ∧ GhNormPairMatrix(T,k,t,z)⟫
theorem gh_norm_node_matrix_delta {d} (T c z : Term d) : (ghNormNodeMatrix_m T c z).IsDelta0 :=
 .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
 .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) <| .conj (gh_norm_pair_matrix_delta ..) (gh_norm_pair_matrix_delta ..)

theorem gh_norm_node_matrix_read {T c z : M.Domain} (tr : M.TransitiveSet T) (ct : M.mem c T) :
    GhNormNodeMatrix (M:=M) T c z ↔ GhNodeTape Z T c z := by
  refine ⟨fun ⟨k,_,p,_,i,_,j,_,t,_,a,b,m,n⟩=>⟨k,p,i,j,t,a,b,(gh_norm_pair_matrix_read Z).mp m,
    (gh_norm_pair_matrix_read Z).mp n⟩,?_⟩
  rintro ⟨k,p,i,j,t,a,b,m,n⟩
  exact ⟨k,n.1,p,(a.mem_l M tr ct).2,i,m.1,j,m.2.1,t,n.2.1,a,b,(gh_norm_pair_matrix_read Z).mpr m,
    (gh_norm_pair_matrix_read Z).mpr n⟩

private theorem node_ambient {T d z : M.Domain} (h : GhNodeTape Z T d z) : Sc_node_d J d z := by
  obtain ⟨k,p,i,j,t,a,b,m,n⟩ := h
  exact ⟨k,p,i,j,t,a,b,gh_pair_cert_ambient Z m,gh_pair_cert_ambient Z n⟩

set_predicate GhNormSyntaxMatrix / ghNormSyntaxMatrix_m (T w a z) in M using Z,K,Z.1 :=
 ⟪∃ n∈T,∃ F∈T,∃ k∈n,∃ G∈T,∃ c∈T, kpair0_sat_l(a,F,k) ∧ GhNormProgram(T,w,n,F) ∧
     Fn0_d(n,w,G) ∧
     (∀r∈n,∀y∈w,rd_entry0_sat_l(r,y,G) → ∃ d∈T,rd_entry0_sat_l(r,d,F) ∧ GhNormNodeMatrix(T,d,y)) ∧
     GhNormSeqMatrix(T,w,G,c) ∧ GhNormPairMatrix(T,c,k,z)⟫
theorem gh_norm_syntax_matrix_delta {d} (T w a z : Term d) : (ghNormSyntaxMatrix_m T w a z).IsDelta0 :=
 .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
 .conj (gh_norm_program_delta ..) <| .conj (fn0_delta_l ..) <|
 .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..)
 (gh_norm_node_matrix_delta ..)))))) <| .conj (gh_norm_seq_matrix_delta ..) (gh_norm_pair_matrix_delta ..)

theorem gh_norm_syntax_matrix_read {T w a z : M.Domain} (hw : M.IsOmega w) (tr : M.TransitiveSet T) :
    GhNormSyntaxMatrix Z T w a z ↔ GhSyntaxTape Z T w a z := by
  constructor
  · rintro ⟨n,nt,F,ft,k,kn,G,gt,c,_,code,prog,fn,rows,seq,pair⟩
    have raw := (gh_norm_program_read Z hw tr ft).mp prog
    have each r y (ry : Rd_entry_d r y G) : ∃ d,Rd_entry_d r d F ∧ GhNodeTape Z T d y := by
      obtain ⟨d,dt,rd,hit⟩ := rows r (fn.bound_l ry).1 y (fn.bound_l ry).2 ry
      exact ⟨d,rd,(gh_norm_node_matrix_read Z tr dt).mp hit⟩
    refine ⟨n,F,k,G,c,nt,ft,gt,⟨code,raw,kn⟩,⟨fn0_function_l K fn,?_⟩,each,
      (gh_norm_seq_matrix_read Z hw tr gt).mp seq,(gh_norm_pair_matrix_read Z).mp pair⟩
    intro r y
    refine ⟨fun ry=>by obtain ⟨d,rd,h⟩ := each r y ry;exact ⟨(fn.bound_l ry).1,d,rd,node_ambient Z h⟩,?_⟩
    rintro ⟨rn,d,rd,hit⟩
    obtain ⟨v,_,rv⟩ := fn.2.1 r rn
    obtain ⟨d',rd',h⟩ := each r v rv
    have eq := raw.2.1.2.1.2 r d' d rd' rd
    subst d'
    exact sc_node_unique_l J Z (node_ambient Z h) hit ▸ rv
  · rintro ⟨n,F,k,G,c,nt,ft,gt,form,gr,each,seq,pair⟩
    refine ⟨n,nt,F,ft,k,form.2.2,G,gt,c,pair.1,form.1,(gh_norm_program_read Z hw tr ft).mpr form.2.1,
      fn0_of_function_l K gr.1,?_,(gh_norm_seq_matrix_read Z hw tr gt).mpr seq,(gh_norm_pair_matrix_read Z).mpr pair⟩
    intro r _ y _ ry
    obtain ⟨d,rd,h⟩ := each r y ry
    have dt := (rd_entry_transitive_l tr ft rd).2
    exact ⟨d,dt,rd,(gh_norm_node_matrix_read Z tr dt).mpr h⟩

#print axioms gh_norm_syntax_matrix_read
#print axioms gh_norm_program_read
end UltimateL.Intro.RankMarker
