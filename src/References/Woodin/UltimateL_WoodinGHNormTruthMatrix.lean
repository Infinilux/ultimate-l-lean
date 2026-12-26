import UltimateL_WoodinGHNormSyntaxMatrix
import UltimateL_WoodinGHReadyLocalTruth

/-! Verify genuine evaluation on the original *relative* assignment
space. The input program and recursively evaluated rows are sets, and
its internally finite length need not be externally standard. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1450000

private theorem argument {w X R E n C H f i j : M.Domain} (fn : M.IsSetFunctionFromTo J f w X)
    (iw : M.mem i w) (hc : Fn0_d n C H) (rows : ∀ r Y,Rd_entry_d r Y H → M.MemberSubset Y E) (k : Nat) :
    Fv_arg_d k w X R E C H f i j ↔ Sarg_d J k X R H f i j := by
  rcases k with _ | (_ | (_ | k))
  · exact ⟨fun ⟨x,_,y,_,hx,hy,h⟩=>⟨x,y,hx,hy,h⟩,
      fun ⟨x,y,hx,hy,h⟩=>⟨x,fn.output_mem_of_pairMember hx,y,fn.output_mem_of_pairMember hy,hx,hy,h⟩⟩
  · exact ⟨fun ⟨x,_,hx,hy⟩=>⟨x,hx,hy⟩,fun ⟨x,hx,hy⟩=>⟨x,fn.output_mem_of_pairMember hx,hx,hy⟩⟩
  · exact ⟨fun ⟨Y,_,V,_,hY,hV,h⟩=>⟨Y,V,hY,hV,h⟩,
      fun ⟨Y,V,hY,hV,h⟩=>⟨Y,(hc.bound_l hY).2,V,(hc.bound_l hV).2,hY,hV,h⟩⟩
  · exact ⟨fun ⟨Y,_,hy,x,hx,g,_,upd,gy⟩=>⟨Y,hy,x,g,hx,(se_update0_l K (fn0_of_function_l K fn) iw hx).mp upd,gy⟩,
      fun ⟨Y,hy,x,g,hx,upd,gy⟩=>⟨Y,(hc.bound_l hy).2,hy,x,hx,g,rows j Y hy g gy,
        (se_update0_l K (fn0_of_function_l K fn) iw hx).mpr upd,gy⟩⟩

private theorem node {w X R E n C H c f r : M.Domain} (fn : M.IsSetFunctionFromTo J f w X)
    (program : Fb_node_d K w r c) (hc : Fn0_d n C H) (rows : ∀ r Y,Rd_entry_d r Y H → M.MemberSubset Y E) :
    Fv_node_d K w X R E C H c f ↔ Snode_d J X R H c f := by
  refine ⟨fun ⟨k,i,iw,j,_,o,h⟩=>⟨k,i,j,o,(argument Z fn iw hc rows k.val).mp h⟩,?_⟩
  rintro ⟨k,i,j,o,h⟩
  obtain ⟨iw,jw⟩ := program.operands_l K o
  exact ⟨k,i,iw,j,jw,o,(argument Z fn iw hc rows k.val).mpr h⟩

theorem gh_norm_truth_matrix_read {w T X R E n F H : M.Domain}
    (hw : M.IsOmega w) (tr : M.TransitiveSet T) (ht : M.mem H T) (ft : M.mem F T)
    (program : GhNormProgram Z T w n F) (assign : GhRelativeAssignments Z T w X E) :
    Fv_eval_d K w X R E n T F T H ↔ Seval_d J X R E F n H := by
  have prog := (gh_norm_program_read Z hw tr ft).mp program
  have fn f (fe : M.mem f E) := (assign.2 f (tr E assign.1 f fe)).mp fe
  constructor
  · intro h
    have rows r Y (hY : Rd_entry_d r Y H) : M.MemberSubset Y E := by
      obtain ⟨c,ct,rc⟩ := program.2.1.2.1 r (h.1.bound_l hY).1
      exact (h.2 r (h.1.bound_l hY).1 c ct Y (h.1.bound_l hY).2 rc hY).1
    have fh := fn0_function_l K h.1
    refine ⟨⟨prog.2.1.1,fh.1,fh.2.1⟩,?_⟩
    intro r rn Y ry
    obtain ⟨c,ct,rc⟩ := program.2.1.2.1 r rn
    obtainₛ P,res := ⟪H ↾ r⟫ using J
    have dom := (res.isSetFunctionFromTo fh (prog.2.1.1.transitive r rn)).2.1
    have out := h.2 r rn c ct Y (h.1.bound_l ry).2 rc ry
    have opcode := program.2.2 r rn c ct rc
    refine ⟨P,res,?_⟩
    intro f
    have read : M.mem f Y ↔ M.mem f E ∧ Snode_d J X R H c f :=
      ⟨fun fy=>⟨out.1 f fy,(node Z (fn f (out.1 f fy)) opcode h.1 rows).mp ((out.2 f (out.1 f fy)).mp fy)⟩,
       fun ⟨fe,v⟩=>(out.2 f fe).mpr ((node Z (fn f fe) opcode h.1 rows).mpr v)⟩
    apply read.trans
    apply and_congr_right
    intro _
    refine ⟨fun v=>⟨r,c,dom,rc,(snode_restrict_l J K (prog.2.2 r c rc) res f).mpr v⟩,?_⟩
    rintro ⟨k,d,dc,kd,v⟩
    have eq := dc.eq Z.1 dom
    subst k
    have eq := prog.2.1.2.1.2 r d c kd rc
    subst d
    exact (snode_restrict_l J K (prog.2.2 r c rc) res f).mp v
  · intro h
    have hh := h.1
    have hg : Fn0_d n T H := fn0_of_function_l K ⟨hh.2.1,hh.2.2,fun i ni=>by
      obtain ⟨y,iy⟩ := (hh.2.2 i).mp ni
      exact ⟨y,(rd_entry_transitive_l tr ht iy).2,iy⟩⟩
    have rows r Y (hY : Rd_entry_d r Y H) : M.MemberSubset Y E := by
      obtain ⟨c,rc⟩ := (prog.2.1.2.2 r).mp (hg.bound_l hY).1
      exact fun f fy=>((seval_row_l J Z prog h rc hY f).mp fy).1
    refine ⟨hg,fun r rn c ct Y _ rc ry=>⟨rows r Y ry,?_⟩⟩
    intro f fe
    exact (seval_row_l J Z prog h rc ry f).trans <| (and_iff_right fe).trans
       (node Z (fn f fe) (program.2.2 r rn c ct rc) hg rows).symm

#print axioms gh_norm_truth_matrix_read
end UltimateL.Intro.RankMarker
