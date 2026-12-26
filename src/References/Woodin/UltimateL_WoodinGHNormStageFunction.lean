import UltimateL_WoodinGHNormPackedTree
import UltimateL_WoodinGHReadyNativeUnique
import UltimateL_WoodinGHLimitRud

/-! At a fixed Jensen stage the ordinal tag denotes a function before any
real input is looked up. Extract this one function from a positive cell.
The carrier need not satisfy KP, let alone ambient truth reflection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000

private theorem cell_read {U : M.Domain} (tr : M.TransitiveSet U)
    (nt : Nonempty {a // M.mem a U}) (rud : Rd_closed_d U)
    (z r t : (rt_model_l U nt).Domain) :
    St_d U ghNormODRealRead_m (fun i => [z.val,r.val,t.val].get i) ↔
      ∃ Y F : (rt_model_l U nt).Domain,
        Od_eval_d (rt_pair_l tr nt Z.1 (gh_rud_pair Z rud)) t F ∧
        (rt_model_l U nt).IsSetFunction (rt_pair_l tr nt Z.1 (gh_rud_pair Z rud)) F ∧
        Rd_entry_d r Y F ∧ M.mem z.val Y.val := by
  let η : Env (rt_model_l U nt) 3 := ⟨fun i=>[z,r,t].get i,fun _=>r⟩
  have params : ∀ i, (η.bound i).val = [z.val,r.val,t.val].get i :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  have sat : St_d U ghNormODRealRead_m (fun i => [z.val,r.val,t.val].get i) ↔
      Formula.satisfies η ghNormODRealRead_m := by
    constructor
    · rintro ⟨_,v,hv,yes⟩
      exact (Formula.closed_env_l ghNormODRealRead_m gh_norm_od_real_read_closed
        (funext fun i => Subtype.ext ((hv i).trans (params i).symm))).mp yes
    · exact fun yes => ⟨nt,η,params,yes⟩
  rw [sat]
  simp only [ghNormODRealRead_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,ob_eval_sat_l (rt_pair_l tr nt Z.1 (gh_rud_pair Z rud)) (rt_model_ext_l Z.1 tr nt)]
  constructor
  · rintro ⟨Y,⟨F,tag,fn,ry⟩,zy⟩
    exact ⟨Y,F,tag,fn,ry,zy⟩
  · rintro ⟨Y,F,tag,fn,ry,zy⟩
    exact ⟨Y,⟨F,tag,fn,ry⟩,zy⟩

include Z in
theorem gh_norm_stage_single_function {U w t r₀ z₀ : M.Domain}
    (tr : M.TransitiveSet U) (rud : Rd_closed_d U) (ow : M.IsOmega w) (wu : M.mem w U)
    (tu : M.mem t U) (r₀u : M.mem r₀ U) (z₀u : M.mem z₀ U)
    (pos : St_d U ghNormODRealRead_m (fun i=>[z₀,r₀,t].get i)) :
    ∃ F, M.mem F U ∧ (∃ X, M.mem X U ∧ M.TransitiveSet X ∧ M.mem F X) ∧ ∀ r z, M.mem r U → M.mem z U →
      (St_d U ghNormODRealRead_m (fun i=>[z,r,t].get i) ↔
        ∃ Y, Rd_entry_d r Y F ∧ M.mem z Y) := by
  let nt : Nonempty {q // M.mem q U} := ⟨⟨w,wu⟩⟩
  have base := (cell_read Z tr nt rud ⟨z₀,z₀u⟩ ⟨r₀,r₀u⟩ ⟨t,tu⟩).mp pos
  obtain ⟨_,F,tag,fn,_,_⟩ := base
  have enclosing : ∃ X, M.mem X U ∧ M.TransitiveSet X ∧ M.mem F.val X := by
    obtain ⟨α,_,_,_,_,_,_,X,_,_,_,_,rank,_,_,_,_,loc,_⟩ := tag
    obtain ⟨_,_,_,fx,_⟩ := loc
    have trans := (gh_native_v_to_rank Z tr nt rud α X rank).transitive_l tr X.property
    exact ⟨X.val,X.property,trans,fx⟩
  refine ⟨F.val,F.property,enclosing,?_⟩
  intro r z ru zu
  rw [cell_read Z tr nt rud ⟨z,zu⟩ ⟨r,ru⟩ ⟨t,tu⟩]
  constructor
  · rintro ⟨Y,F',tag',_,entry,ys⟩
    obtain rfl := gh_native_od_eval_unique Z tr nt rud ⟨w,wu⟩ ⟨t,tu⟩ F F' ow tag tag'
    exact ⟨Y.val,(rt_entry_l tr nt Z.1 ⟨r,ru⟩ Y F).mp entry,ys⟩
  · rintro ⟨Y,entry,ys⟩
    have yu := (rd_entry_transitive_l tr F.property entry).2
    exact ⟨⟨Y,yu⟩,F,tag,fn,(rt_entry_l tr nt Z.1 ⟨r,ru⟩ ⟨Y,yu⟩ F).mpr entry,ys⟩

#print axioms gh_norm_stage_single_function
end UltimateL.Intro.RankMarker
