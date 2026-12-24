import UltimateL_WoodinGHNormLocalMatrix
import UltimateL_WoodinGHReadyDecodeTape

/-! One *bounded* test for the full original OD reading tape on any
transitive object of the ambient model. Its own rank bounds, function
space and truth table remain relative to this very test object. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2700000

set_predicate GhNormRankTest / ghNormRankTest_m (T a X) in M using K :=
 ⟪∃ B∈T,∃ F∈T,∀y∈T,vc_matrix_sat_l(a,X,B,F,y)⟫
theorem gh_norm_rank_test_delta {d} (T a X : Term d) : (ghNormRankTest_m T a X).IsDelta0 :=
 .existsMem _ (.existsMem _ (.forallMem _ (vc_matrix_delta_l ..)))
theorem gh_norm_rank_test_read {T a X : M.Domain} : GhNormRankTest (M:=M) T a X ↔ Vr_d T a X :=
 ⟨fun ⟨B,bt,F,ft,all⟩=>⟨B,F,bt,ft,all⟩,fun ⟨B,F,bt,ft,all⟩=>⟨B,bt,F,ft,all⟩⟩

set_predicate GhNormAssignTest / ghNormAssignTest_m (T w X E) in M :=
 ⟪E ∈ T ∧ ∀h∈T,h ∈ E ↔ Fn0_d(w,X,h)⟫
theorem gh_norm_assign_test_delta {d} (T w X E : Term d) : (ghNormAssignTest_m T w X E).IsDelta0 :=
 .conj (.mem ..) (.forallMem _ (.iff (.mem ..) (fn0_delta_l ..)))
theorem gh_norm_assign_test_read {T w X E : M.Domain} :
    GhNormAssignTest (M:=M) T w X E ↔ GhRelativeAssignments Z T w X E :=
 ⟨fun ⟨et,h⟩=>⟨et,fun g gt=>(h g gt).trans ⟨fn0_function_l K,fn0_of_function_l K⟩⟩,
  fun ⟨et,h⟩=>⟨et,fun g gt=>(h g gt).trans ⟨fn0_of_function_l K,fn0_function_l K⟩⟩⟩

set_predicate GhNormLocalMatrix / ghNormLocalMatrix_m (T w X e a s x) in M using Z,K,Z.1 :=
 ⟪∃ E∈T,GhNormAssignTest(T,w,X,E) ∧ GhNormFixedMatrix(T,w,X,e,a,s,x,E) ∧
   ∀ y∈T,GhNormFixedMatrix(T,w,X,e,a,s,y,E) → Formula.satisfies_extensionalEq_iff_eq(y,x)⟫
theorem gh_norm_local_matrix_delta {d} (T w X e a s x : Term d) : (ghNormLocalMatrix_m T w X e a s x).IsDelta0 :=
 .existsMem _ <| .conj (gh_norm_assign_test_delta ..) <| .conj (gh_norm_fixed_matrix_delta ..) <|
 .forallMem _ <| .imp (gh_norm_fixed_matrix_delta ..) (.atom ..)
theorem gh_norm_local_matrix_read {T w X e a s x : M.Domain}
    (hw : M.IsOmega w) (tr : M.TransitiveSet T) (ex : M.mem e X) (ew : M.mem e w) :
    GhNormLocalMatrix Z T w X e a s x ↔ GhLocalTape Z T w X e a s x := by
  constructor
  · rintro ⟨E,_,q,pos,u⟩
    have assign := (gh_norm_assign_test_read Z).mp q
    exact ⟨E,assign,(gh_norm_fixed_matrix_read Z hw tr ex ew assign).mp pos,
      fun y yt g=>u y yt ((gh_norm_fixed_matrix_read Z hw tr ex ew assign).mpr g)⟩
  · rintro ⟨E,assign,pos,u⟩
    exact ⟨E,assign.1,(gh_norm_assign_test_read Z).mpr assign,(gh_norm_fixed_matrix_read Z hw tr ex ew assign).mpr pos,
      fun y yt g=>u y yt ((gh_norm_fixed_matrix_read Z hw tr ex ew assign).mp g)⟩

set_predicate GhNormRootMatrix / ghNormRootMatrix_m (T q L) in M using Z,K,Z.1 :=
 ⟪∃ w∈T,omega0_sat_l(w) ∧ L ∈ T ∧
     ∃ a∈T,∃ z∈T,∃ p∈T,∃ t∈T,∃ X∈T,∃ e∈T,∃ f∈T,∃ s∈T,
     GhNormPairMatrix(T,a,z,t) ∧ GhNormPairMatrix(T,t,p,q) ∧ GhNormRankTest(T,a,X) ∧
     (∀b∈e,⊥) ∧ e ∈ X ∧ GhNormSyntaxMatrix(T,w,f,z) ∧ GhNormSeqMatrix(T,w,s,p) ∧
     GhNormLocalMatrix(T,w,X,e,f,s,L)⟫
theorem gh_norm_root_matrix_delta {d} (T q L : Term d) : (ghNormRootMatrix_m T q L).IsDelta0 :=
 .existsMem _ <| .conj (omega0_delta_l _) <| .conj (.mem ..) <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
 .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (gh_norm_pair_matrix_delta ..) <|
 .conj (gh_norm_pair_matrix_delta ..) <| .conj (gh_norm_rank_test_delta ..) <| .conj (.forallMem _ .falsum) <|
 .conj (.mem ..) <| .conj (gh_norm_syntax_matrix_delta ..) <| .conj (gh_norm_seq_matrix_delta ..) (gh_norm_local_matrix_delta ..)

theorem gh_norm_root_matrix_read {T w q L : M.Domain} (hw : M.IsOmega w) (tr : M.TransitiveSet T) :
    GhNormRootMatrix Z T q L ↔ GhRootTape Z T w q L := by
  constructor
  · rintro ⟨u,ut,ou,lt,a,_,z,_,p,_,t,_,X,xt,e,et,f,ft,s,st,pair,pair',rank,ee,ex,code,params,truth⟩
    have eq := (omega0_iff_l K₁ hw).mp ou
    subst u
    have ew := num_mem_l Z.1 hw (show Num_d 0 e from ee)
    exact ⟨a,z,p,t,X,e,f,s,ut,lt,xt,et,ft,st,(gh_norm_pair_matrix_read Z).mp pair,(gh_norm_pair_matrix_read Z).mp pair',
      gh_norm_rank_test_read.mp rank,ee,ex,(gh_norm_syntax_matrix_read Z hw tr).mp code,(gh_norm_seq_matrix_read Z hw tr st).mp params,
      (gh_norm_local_matrix_read Z hw tr ex ew).mp truth⟩
  · rintro ⟨a,z,p,t,X,e,f,s,wt,lt,xt,et,ft,st,pair,pair',rank,ee,ex,code,params,truth⟩
    have ew := num_mem_l Z.1 hw (show Num_d 0 e from ee)
    exact ⟨w,wt,(omega0_iff_l K₁ hw).mpr rfl,lt,a,pair.1,z,pair.2.1,p,pair'.2.1,t,pair'.1,X,xt,e,et,f,ft,s,st,
      (gh_norm_pair_matrix_read Z).mpr pair,(gh_norm_pair_matrix_read Z).mpr pair',gh_norm_rank_test_read.mpr rank,
      ee,ex,(gh_norm_syntax_matrix_read Z hw tr).mpr code,(gh_norm_seq_matrix_read Z hw tr st).mpr params,
      (gh_norm_local_matrix_read Z hw tr ex ew).mpr truth⟩

#print axioms gh_norm_root_matrix_read
#print axioms gh_norm_root_matrix_delta
end UltimateL.Intro.RankMarker
