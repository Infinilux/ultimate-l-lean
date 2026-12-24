import UltimateL_WoodinGHNormTruthMatrix

/-! The actual local OD verification, including its unique positive row,
is bounded over any transitive test set. In particular its truth-table
check does not assume that this set satisfies KP or is rud-closed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2100000

set_predicate GhNormMemMatrix / ghNormMemMatrix_m (c X R) in M :=
 ⟪kpair0_sat_l(c,X,R) ∧ (∃ x∈X,Formula.satisfies_extensionalEq_iff_eq(x,x)) ∧
    (∀p∈R,∃x∈X,∃y∈X,kpair0_sat_l(p,x,y) ∧ x ∈ y) ∧
    ∀x∈X,∀y∈X,x ∈ y → rd_entry0_sat_l(x,y,R)⟫
theorem gh_norm_mem_matrix_delta {d} (c X R : Term d) : (ghNormMemMatrix_m c X R).IsDelta0 :=
 .conj (kpair0_delta_l ..) <| .conj (.existsMem _ (.atom ..)) <|
 .conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.mem ..))))) <|
 .forallMem _ <| .forallMem _ <| .imp (.mem ..) (rd_entry0_delta_l ..)
theorem gh_norm_mem_matrix_read {c X R : M.Domain} : GhNormMemMatrix (M:=M) c X R ↔ Smem_d J c X R := by
  constructor
  · rintro ⟨p,⟨u,ux,_⟩,rows,back⟩
    have read {x y : M.Domain} (xy : Rd_entry_d x y R) : M.mem x X ∧ M.mem y X ∧ M.mem x y := by
      obtain ⟨k,hk,kr⟩ := xy
      obtain ⟨x',hx,y',hy,hk',lt⟩ := rows k kr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hk' hk
      exact ⟨hx,hy,lt⟩
    exact ⟨⟨p,⟨u,ux⟩,⟨fun k kr=>by obtain ⟨x,_,y,_,pair,_⟩ := rows k kr;exact ⟨x,y,pair⟩,
      fun _ _ xy=>⟨(read xy).1,(read xy).2.1⟩⟩⟩,fun x y=>⟨read,fun h=>back x h.1 y h.2.1 h.2.2⟩⟩
  · rintro ⟨model,read⟩
    obtain ⟨u,ux⟩ := model.2.1
    refine ⟨model.1,⟨u,ux,rfl⟩,?_,fun x hx y hy xy=>(read x y).mpr ⟨hx,hy,xy⟩⟩
    intro p pr
    obtain ⟨x,y,pair⟩ := model.2.2.1 p pr
    obtain ⟨hx,hy,xy⟩ := (read x y).mp ⟨p,pair,pr⟩
    exact ⟨x,hx,y,hy,pair,xy⟩

set_predicate GhNormFill / ghNormFill_m (w X e n s f) in M :=
 ⟪Fn0_d(w,X,f) ∧ ∀i∈w,∀y∈X,rd_entry0_sat_l(i,y,f) ↔
   ((i ∈ n ∧ rd_entry0_sat_l(i,y,s)) ∨ (¬i ∈ n ∧ Formula.satisfies_extensionalEq_iff_eq(y,e)))⟫
theorem gh_norm_fill_delta {d} (w X e n s f : Term d) : (ghNormFill_m w X e n s f).IsDelta0 :=
 .conj (fn0_delta_l ..) <| .forallMem _ <| .forallMem _ <| .iff (rd_entry0_delta_l ..)
  (.disj (.conj (.mem ..) (rd_entry0_delta_l ..)) (.conj (.neg (.mem ..)) (.atom ..)))
theorem gh_norm_fill_read {w X e n s f : M.Domain} (ex : M.mem e X) (hs : Fn0_d n X s) :
    GhNormFill (M:=M) w X e n s f ↔ Senv_fill_d J w e n s f := by
  constructor
  · rintro ⟨ff,rows⟩
    refine ⟨(fn0_function_l K ff).1.1,?_⟩
    intro i y
    refine ⟨fun h=>⟨(ff.bound_l h).1,(rows i (ff.bound_l h).1 y (ff.bound_l h).2).mp h⟩,?_⟩
    intro h
    have yx := h.2.elim (fun v=>(hs.bound_l v.2).2) (fun v=>v.2 ▸ ex)
    exact (rows i h.1 y yx).mpr h.2
  · intro h
    exact ⟨fn0_of_function_l K (h.function_l J (fn0_function_l K hs) ex),
      fun i iw y _=>(h.2 i y).trans (and_iff_right iw)⟩

set_predicate GhNormFixedMatrix / ghNormFixedMatrix_m (T w X e a s x E) in M using Z,K,Z.1 :=
 ⟪∃ c∈T,∃ R∈T,∃ n∈T,∃ f∈T,∃ g∈T,∃ m∈T,∃ F∈T,∃ k∈T,∃ H∈T,∃ Y∈T,
   GhNormMemMatrix(c,X,R) ∧ x ∈ X ∧ n ∈ w ∧ Fn0_d(n,X,s) ∧ GhNormFill(w,X,e,n,s,f) ∧
   Se_update0_d(w,X,f,e,x,g) ∧ kpair0_sat_l(a,F,k) ∧ GhNormProgram(T,w,m,F) ∧ k ∈ m ∧
   Fv_eval_d(w,X,R,E,m,T,F,T,H) ∧ rd_entry0_sat_l(k,Y,H) ∧ g ∈ Y⟫
theorem gh_norm_fixed_matrix_delta {d} (T w X e a s x E : Term d) : (ghNormFixedMatrix_m T w X e a s x E).IsDelta0 :=
 .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
 .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (gh_norm_mem_matrix_delta ..) <| .conj (.mem ..) <|
 .conj (.mem ..) <| .conj (fn0_delta_l ..) <| .conj (gh_norm_fill_delta ..) <| .conj (se_update0_delta_l ..) <|
 .conj (kpair0_delta_l ..) <| .conj (gh_norm_program_delta ..) <| .conj (.mem ..) <| .conj (fv_eval_delta_l ..) <|
 .conj (rd_entry0_delta_l ..) (.mem ..)

theorem gh_norm_fixed_matrix_read {T w X e a s x E : M.Domain} (hw : M.IsOmega w) (tr : M.TransitiveSet T)
    (ex : M.mem e X) (ew : M.mem e w) (assign : GhRelativeAssignments Z T w X E) :
    GhNormFixedMatrix Z T w X e a s x E ↔ GhFixedLocal Z T w X e a s x E := by
  constructor
  · rintro ⟨c,ct,R,rt,n,nt,f,ft,g,gt,m,mt,F,Ft,k,kt,H,Ht,Y,Yt,model,xx,nw,hs,fill,upd,code,prog,km,h,ky,gy⟩
    exact ⟨c,R,n,f,g,m,F,k,H,Y,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,(gh_norm_mem_matrix_read Z).mp model,
      xx,nw,fn0_function_l K hs,(gh_norm_fill_read Z ex hs).mp fill,(se_update0_l K fill.1 ew xx).mp upd,
      ⟨code,(gh_norm_program_read Z hw tr Ft).mp prog,km⟩,(gh_norm_truth_matrix_read Z hw tr Ht Ft prog assign).mp h,ky,gy⟩
  · rintro ⟨c,R,n,f,g,m,F,k,H,Y,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,model,xx,nw,hs,fill,upd,form,h,ky,gy⟩
    have prog := (gh_norm_program_read Z hw tr Ft).mpr form.2.1
    have fill' := (gh_norm_fill_read Z ex (fn0_of_function_l K hs)).mpr fill
    exact ⟨c,ct,R,rt,n,nt,f,ft,g,gt,m,mt,F,Ft,k,kt,H,Ht,Y,Yt,(gh_norm_mem_matrix_read Z).mpr model,
      xx,nw,fn0_of_function_l K hs,fill',(se_update0_l K fill'.1 ew xx).mpr upd,form.1,prog,form.2.2,
      (gh_norm_truth_matrix_read Z hw tr Ht Ft prog assign).mpr h,ky,gy⟩

#print axioms gh_norm_fixed_matrix_read
end UltimateL.Intro.RankMarker
