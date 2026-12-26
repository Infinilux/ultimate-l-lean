import ColumnZhuConcreteForcedTrees
import UltimateL_WoodinJoinedNamedProbe
import UltimateL_WoodinWeakCollapseTrees
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.Intro
universe u
variable {M:Structure.{u}} (C:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l C
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

/-- Put a genuinely complementing pair on the prescribed larger
ordinal lam without changing ground readings or forcing complementarity. -/
theorem vp_zhu_pad_pair {w R A μ lam Y F T S Y' F' P Q:M.Domain}
    (cnt:∃ l:Nat→M.Domain,Function.Surjective l)
    (O:Cond_order_d M P Q P) (small:M.MemberSubset μ lam)
    (old:GroundPair Z w R A μ Y F T S)
    (newprod:M.IsCartesianProduct I Y' w lam) (newspace:Fseq_space_d I w Y' F')
    (cov:QComplements (M:=M) P Q w Y F T S):
    ∃ T' S',GroundPair Z w R A lam Y' F' T' S'∧QComplements (M:=M) P Q w Y' F' T' S' := by
  obtain ⟨real,prod,space,tp,tn,sign⟩:=old
  obtain ⟨i,inj⟩:=ZF.exists_inclusionInjection Z I small
  obtain ⟨e,code⟩:=exists_coord_inj Z prod newprod inj
  obtain ⟨T',tp',np,pr⟩:=recode_tree_of_inj Z real.1 code space newspace tp
  obtain ⟨S',tn',nn,nr⟩:=recode_tree_of_inj Z real.1 code space newspace tn
  have pair':GroundPair Z w R A lam Y' F' T' S' :=
    ⟨real,newprod,newspace,tp',tn',fun x h=>⟨(pr x).trans (sign x h).1,(nr x).trans (sign x h).2⟩⟩
  refine ⟨T',S',pair',(qComplements_iff P Q w Y' F' T' S').mpr ?_⟩
  intro b hb _
  let fields:Fin 5→M.Domain:=fun i=>[w,Y',F',T',S'].get i
  obtain ⟨τ,ck⟩:=Classical.axiomOfChoice (fun i=>(zf_check_l M Z hb (fields i)).imp fun _ h=>h.1)
  have names i:=check_name_l M (check_range_l M Z) hb (ck i)
  refine ⟨τ,ck,forces_countable C O cnt UltimateL.Sealing.complement_m UltimateL.Sealing.complement_m_freeClosed τ names hb ?_⟩
  intro G gen gb ξ values
  let ZE:=preserves_zf_l O Z gen
  obtain ⟨j,checks,jf,ji⟩:=check_map_l O Z gen gb
  let em:FullMap M (extension_l M Z P Q P G):=⟨j,ji,jf⟩
  have ground x:=(gval_check_map_l O Z gen gb j checks x (j x)).mpr rfl
  have total:=Cr_force_cover_d.truth_l C (force_cover_of_complement Z O ((qComplements_iff P Q w Y F T S).mp cov)) O gen j ground
  have hw':=(image_omega_kp_l j ji jf Z (ZF.modelsKP ZE) real.1)
  have no:=tp_disjoint_image_l Z ZE j ji jf real.1 hw' (ZFC.dc_l I C real.1) prod prod space space tp tn
    (fun x hp hn=>by
      obtain ⟨r,rf,rb,left⟩:=hp
      have rx:=fn0_of_function_l (ZF.modelsKP Z) left.1
      exact (sign x rx).2.mp hn ((sign x rx).1.mp ⟨r,rf,rb,left⟩))
  have pi:=recode_projection_image Z ZE em real.1 code space newspace tp np
  have ni:=recode_projection_image Z ZE em real.1 code space newspace tn nn
  have same n:ξ.bound n=j (fields n):=qval_unique_l (values n) (checks _ _ (ck n))
  have eq:ξ.bound=fun n=>[j w,j Y',j F',j T',j S'].get n :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2) (Fin.cases (same 3) (Fin.cases (same 4) (fun n=>n.elim0))))))
  apply (UltimateL.Sealing.complement_sat_l ZE ξ).mpr
  change UltimateL.Sealing.Complement ZE ξ.bound
  rw [eq]
  intro x rx
  refine ⟨fun a b=>no x ((pi x).mp a) ((ni x).mp b),?_⟩
  intro hn
  rcases total x rx with p|n
  · exact (pi x).mpr p
  · exact (hn ((ni x).mpr n)).elim

#print axioms vp_zhu_pad_pair
end UltimateL.RouteCol
