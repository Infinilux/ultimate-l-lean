import UltimateL_WoodinGHNormThetaZeroWitness
import UltimateL_WoodinGHLimitRud
import UltimateL_WoodinGHReadyDecoderSupport

/-! An actual positive cell makes the *entire same-tag row interpreter*
descend below a limit stage. This is not downward elementarity: the
finite decoder and local rank-truth tapes have been retained, and the
functionality of the actual graph is absolute for transitive sets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3400000

private theorem stage_cell {U : M.Domain} (tr : M.TransitiveSet U)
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

theorem gh_norm_stage_cell_fixed {T w t r z : M.Domain}
    (tr : M.TransitiveSet T) (rud : Rd_closed_d T) (wt : M.mem w T)
    (tt : M.mem t T) (rr : M.mem r T) (zz : M.mem z T) :
    St_d T ghNormODRealRead_m (fun i=>[z,r,t].get i) ↔
      ∃ F, GhFixedHit (M:=M) T t F ∧ M.IsSetFunction J F ∧ ∃ Y, Rd_entry_d r Y F ∧ M.mem z Y := by
  let n : Nonempty {v // M.mem v T} := ⟨⟨w,wt⟩⟩
  let N := rt_model_l T n
  have cell := stage_cell Z tr n rud ⟨z,zz⟩ ⟨r,rr⟩ ⟨t,tt⟩
  constructor
  · intro pos
    obtain ⟨Y,F,tag,fn,en,zy⟩ := cell.mp pos
    exact ⟨F.val,⟨tt,F.property,(gh_native_decode_read Z tr n rud ⟨t,tt⟩ F).mpr tag⟩,
      (rt_function_l tr n Z.1 (KP.exists_pair K) (gh_rud_pair Z rud) F).mp fn,
      Y.val,(rt_entry_l tr n Z.1 _ _ _).mp en,zy⟩
  · rintro ⟨F,⟨_,ft,tag⟩,fn,Y,en,zy⟩
    let F' : N.Domain := ⟨F,ft⟩
    let Y' : N.Domain := ⟨Y,(rd_entry_transitive_l tr ft en).2⟩
    exact cell.mpr ⟨Y',F',(gh_native_decode_read Z tr n rud ⟨t,tt⟩ F').mp tag,
      (rt_function_l tr n Z.1 (KP.exists_pair K) (gh_rud_pair Z rud) F').mpr fn,
      (rt_entry_l tr n Z.1 _ _ _).mpr en,zy⟩

theorem gh_norm_stage_same_tag {T w t F : M.Domain} (tr : M.TransitiveSet T) (rud : Rd_closed_d T)
    (hw : M.IsOmega w) (wt : M.mem w T) (fixed : GhFixedHit (M:=M) T t F) (fn : M.IsSetFunction J F) :
    ∀ r z, M.mem r T → M.mem z T → (St_d T ghNormODRealRead_m (fun i=>[z,r,t].get i) ↔
      ∃ Y, Rd_entry_d r Y F ∧ M.mem z Y) := by
  obtain ⟨tt,ft,tag⟩ := fixed
  let n : Nonempty {v // M.mem v T} := ⟨⟨w,wt⟩⟩
  intro r z rr zz
  apply (gh_norm_stage_cell_fixed Z tr rud wt tt rr zz).trans
  refine ⟨?_,fun h => ⟨F,⟨tt,ft,tag⟩,fn,h⟩⟩
  rintro ⟨F',⟨_,ft',tag'⟩,_,en⟩
  have eq := gh_native_od_eval_unique Z tr n rud ⟨w,wt⟩ ⟨t,tt⟩ ⟨F',ft'⟩ ⟨F,ft⟩ hw
    ((gh_native_decode_read Z tr n rud _ _).mp tag') ((gh_native_decode_read Z tr n rud _ _).mp tag)
  have eqv : F'=F := congrArg Subtype.val eq
  exact eqv ▸ en

theorem gh_norm_stage_tag_support {S β U w t r₀ z₀ : M.Domain} (lim : M.IsLimitOrdinal β)
    (ss : M.TransitiveSet S) (ju : Ja_d S β U) (hw : M.IsOmega w)
    (wu : M.mem w U) (tu : M.mem t U) (ru : M.mem r₀ U) (zu : M.mem z₀ U)
    (pos : St_d U ghNormODRealRead_m (fun i=>[z₀,r₀,t].get i)) :
    ∃ F b L, M.mem b β ∧ Ja_d S b L ∧ M.mem w L ∧ M.mem t L ∧ M.mem F L ∧ M.IsSetFunction J F ∧
      ∀ T, M.MemberSubset L T → M.MemberSubset T U → M.TransitiveSet T → Rd_closed_d T →
        GhFixedHit (M:=M) T t F ∧
        ∀ r z, M.mem r T → M.mem z T →
          (St_d T ghNormODRealRead_m (fun i=>[z,r,t].get i) ↔ St_d U ghNormODRealRead_m (fun i=>[z,r,t].get i)) := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) ss ju.2
  have rud := plain_jensen_limit_rud Z lim ju
  obtain ⟨F,ft,fn,_⟩ := (gh_norm_stage_cell_fixed Z tr rud wu tu ru zu).mp pos
  obtain ⟨b,bβ,L,jl,wl,tl,fl,all⟩ := gh_fixed_hit_support Z lim ss ju hw wu ft
  refine ⟨F,b,L,bβ,jl,wl,tl,fl,fn,?_⟩
  intro T lT tU tT rT
  have here := all T lT tU tT rT
  refine ⟨here,fun r z rr zz => ?_⟩
  exact (gh_norm_stage_same_tag Z tT rT hw (lT w wl) here fn r z rr zz).trans
    (gh_norm_stage_same_tag Z tr rud hw wu ft fn r z (tU r rr) (tU z zz)).symm

#print axioms gh_norm_stage_tag_support
end UltimateL.Intro.RankMarker
