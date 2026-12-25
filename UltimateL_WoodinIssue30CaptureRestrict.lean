import UltimateL_WoodinIssue30CaptureHeights
/-!
# Steel 6.7: the trace on the prescribed target structure

The larger elementary hull is retained, not discarded. It can carry
Skolem operations and comparison maps that are not elements of the
target structure.
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}


variable {C} {D b S n p f : M.Domain}

namespace Base
variable (base : Base C w χ H Y)
include base

theorem countable (hw : M.IsOmega w) (hy : M.mem X Y) (cnt : M.CardinalLessOrEqual I X w) :
    M.MemberSubset X Y := by
  obtain ⟨c,R,d,Q,m,sub,el⟩ := base.model
  exact ch_countable_subset_l C hw base.reg base.high base.her m sub el base.inside hy cnt

theorem evaluate (hw : M.IsOmega w) {B E z : M.Domain} (fy : M.mem f Y) (py : M.mem p Y)
    (fn : M.IsSetFunctionFromTo I f B E) (entry : M.PairMember I p z f) : M.mem z Y := by
  obtain ⟨c,R,d,Q,m,sub,el⟩ := base.model
  exact mh_function_value_mem_l Z hw (ZF.h_transitive_l I Z base.her) m sub el fy py
    (fn0_of_function_l k fn) entry

theorem closed (hw : M.IsOmega w) (trace : Sp_inter_d D Y X)
    (fy : M.mem f Y) (fn : M.IsSetFunctionFromTo I f S D) : Fs_closed_d I w f X := by
  obtain ⟨c,R,d,Q,m,sub,el⟩ := base.model
  exact mh_trace_closed_l C hw base.reg base.high base.her m sub el fy (fn0_of_function_l k fn) trace

theorem restrict (hw : M.IsOmega w) (trace : Sp_inter_d D Y X)
    {c R u B E L : M.Domain} (model : Smem_d I c D R)
    (sk : Ssk_d I w c D u B E T L G) (ty : M.mem T Y) (gy : M.mem G Y) :
    ∃ d Q, Ssub_d I c d D R X Q ∧ Selem_d I w c d := by
  obtain ⟨a,r,d,q,m,sub,el⟩ := base.model
  obtainₛ id, hid := ⟪idₛ(w)⟫ using I
  have lab := ZF.countable_product_l I Z hw (scode_countable_l I Z hw sk.codes) ⟨id,hid.1⟩ sk.labels
  have ly := ch_skolem_closed_l C hw base.reg base.high base.her m sub el base.inside
    ty gy lab (fn0_of_function_l k sk.graph)
  have subY : M.MemberSubset X Y := fun z zx => ((trace z).mp zx).1
  have subD : M.MemberSubset X D := fun z zx => ((trace z).mp zx).2
  have lx : Fc_closed_d I w T G X := by
    rintro z ⟨n,s,t,p,hn,hf,ht,hp,edge⟩
    exact (trace z).mpr ⟨ly z ⟨n,s,t,p,hn,hf.mono_target_l I subY,ht,hp,edge⟩,
      sk.graph.output_mem_of_pairMember edge⟩
  exact selem_of_skolem_l I Z hw model.1 sk.codes subD
    (sk.point_mem_l I Z hw model.1 lx) (sk.closed_l I subD lx)

end Base

theorem Captures.trace (hy : Captures C w Λ U Y) (rank : V_d I Λ V)
    (vd : M.MemberSubset V D) (trace : Sp_inter_d D Y X) : Captures C w Λ U X := by
  intro δ dl dx succ W ew uw P px sub pred
  have into : M.MemberSubset X Y := fun z hz => ((trace z).mp hz).1
  have low : M.MemberSubset W D := fun z hz =>
    vd z (v_transitive_l I rank W (ZF.v_mem_l I Z ew rank dl) z hz)
  obtain ⟨a,pa,ay,t,ta,hit⟩ := hy δ dl (into δ dx) succ W ew uw P (into P px) sub pred
  have aw := sub a pa
  have tr := v_transitive_l I ew
  exact ⟨a,pa,(trace a).mpr ⟨ay,low a aw⟩,t,ta,
    fun z hz => (trace z).mpr ⟨hit.1 z hz,low z (tr t (tr a aw t ta) z hz)⟩,
    hit.2.1,fun q hq z hz zx => hit.2.2 q hq z hz (into z zx)⟩

#print axioms Base.restrict
#print axioms Captures.trace
end UltimateL.Intro.WeakCollapse.Steel67
