import UltimateL_WoodinIssue30SupportBook
/-!
# Steel 6.6: the elementary evaluation image at a single support

The outer evaluation may use graphs of arbitrary rank in H_χ.
Cutting their values back to H = V_θ is justified by the wide layer
bound, so exactly the functions in X, not all outer graphs, suffice.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {B D L J b t γ η : M.Domain}


set_predicate Slice / slice_m (w Λ H X γ Y) in M using C,I,Z.1 :=
  ⟪γ ∈ Λ ∧ γ ∈ X ∧ ∃ W D t, v_sat_l(γ,W) ∧ CountPart(w,W,D) ∧
    Sp_inter_d(W,X,t) ∧ Mh_eval_d(D,H,X,t,Y)⟫

variable {C}

theorem part_unique (d : CountPart C w W D) (e : CountPart C w W J) : D = J :=
  Z.1.eq_of_same_members D J (fun z => (d z).trans (e z).symm)

theorem trace_unique {N} (d : Sp_inter_d W X t) (e : Sp_inter_d W X N)
    (ext : Extensional M) : t = N :=
  ext.eq_of_same_members t N (fun z => (d z).trans (e z).symm)

theorem Slice.unique (s : Slice C w Λ H X γ Y) (r : Slice C w Λ H X γ U) : Y = U := by
  obtain ⟨_,_,W,D,t,v,d,p,f⟩ := s
  obtain ⟨_,_,W',D',t',v',d',p',g⟩ := r
  obtain rfl := ZF.v_unique_l I Z v v'
  obtain rfl := part_unique d d'
  obtain rfl := trace_unique p p' Z.1
  exact Z.1.eq_of_same_members Y U (fun z => (f z).trans (g z).symm)

namespace Prepared
variable (a : Prepared C w Λ V θ H b χ L B X)
include a

theorem numbers : M.mem w X ∧ M.MemberSubset w X := by
  have tr := v_transitive_l I a.layer.rank
  have wh := ZF.v_ordinal_mem_l I Z a.layer.rank a.layer.hi
  obtainₛ f,hf := ⟪idₛ(w)⟫ using I
  have nat := a.base.countable a.omega a.base.inside ⟨f,hf.1⟩
  exact ⟨(a.trace w).mpr ⟨a.base.inside,wh⟩,fun z hw =>
    (a.trace z).mpr ⟨nat z hw,tr w wh z hw⟩⟩

theorem slice (gl : M.mem γ Λ) (gx : M.mem γ X) : ∃ Y, Slice C w Λ H X γ Y := by
  obtain ⟨W,D,v,d,_,_⟩ := a.supports γ gl gx
  obtain ⟨t,p⟩ := sp_inter_exists_l k W X
  obtain ⟨Y,h⟩ := mh_eval_exists_l Z D H X t
  exact ⟨Y,gl,gx,W,D,t,v,d,p,h⟩

theorem true_trace {N} (dx : M.mem D X) (dv : M.mem D V) (td : M.mem t D)
    (outer : Mh_eval_d D L B t N) (inner : Mh_eval_d D H X t Y) :
    Sp_inter_d H N Y := by
  obtain ⟨c,r,e,q,model,sub,el⟩ := a.base.model
  have hl := ZF.h_transitive_l I Z a.base.her H (sub.subset H a.source)
  have wh := ((a.trace w).mp a.numbers.1).2
  intro y
  constructor
  · intro hy
    obtain ⟨f,fx,hf,val⟩ := (inner y).mp hy
    exact ⟨(outer y).mpr ⟨f,((a.trace f).mp fx).1,hf.mono_target_l hl,val⟩,inner.subset_l y hy⟩
  · rintro ⟨yn,yh⟩
    obtain ⟨f,fb,fn,val⟩ := (outer y).mp yn
    obtain ⟨g,gb,cut⟩ := mh_cut_mem_l C a.omega a.base.reg a.base.high a.base.her model
      sub el ((a.trace D).mp dx).1 a.source fb a.base.inside fn wh
    have gh := a.layer.function dv (v_transitive_l I a.rank) (fn0_function_l k cut.1)
    exact (inner y).mpr ⟨g,(a.trace g).mpr ⟨gb,gh⟩,cut.1,cut.2.1 t td y yh val⟩

theorem evaluate (s : Slice C w Λ H X γ Y) :
    Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
      ∀ W t, V_d I γ W → Sp_inter_d W X t → M.mem t Y := by
  obtain ⟨gl,gx,W,D,t,v,d,p,f⟩ := s
  obtain ⟨W',D',v',d',_,dx⟩ := a.supports γ gl gx
  obtain rfl := ZF.v_unique_l I Z v v'
  obtain rfl := part_unique d d'
  have td := point_in a.point.2.1 d p
  have dv := (count_part a.omega a.limit a.rank (ZF.v_mem_l I Z v a.rank gl) d).1.1
  have db := ((a.trace D).mp dx).1
  obtain ⟨N,outer⟩ := mh_eval_exists_l Z D L B t
  have tr := a.true_trace dx dv td outer f
  obtain ⟨c,R,q,Q,m,sub,el⟩ := a.base.model
  have bn := outer.contains_l C a.omega a.base.reg a.base.high a.base.her m sub el db td
  have tn := outer.point_l C a.omega a.base.reg a.base.high a.base.her m sub el db td
  obtain ⟨q',Q',sub',el'⟩ := mh_eval_elementary_l C a.omega a.base.reg a.base.high
    a.base.her m sub el db td outer
  obtain ⟨g,hg⟩ := a.base.count
  have base : Base C w χ L N := ⟨a.base.reg,a.base.high,a.base.her,
    ⟨c,R,q',Q',m,sub',el'⟩,outer.small_l Z td (a.omega.isOrdinal k) hg,bn w a.base.inside⟩
  obtain ⟨c₀,R₀,u,E,S,T,A,G,m₀,sk,tb,gb⟩ := a.skolem
  obtain ⟨e,F,h,l⟩ := base.restrict a.omega tr m₀ sk (bn T tb) (bn G gb)
  obtain ⟨i,hi⟩ := a.point.2.1
  refine ⟨⟨c₀,R₀,e,F,m₀,h,l⟩,f.small_l Z td (a.omega.isOrdinal k) hi,?_,?_⟩
  · intro z zx
    obtain ⟨zb,zh⟩ := (a.trace z).mp zx
    exact (tr z).mpr ⟨bn z zb,zh⟩
  · intro W' t' v' p'
    obtain rfl := ZF.v_unique_l I Z v v'
    obtain rfl := trace_unique p p' Z.1
    exact (tr t).mpr ⟨tn,v_transitive_l I a.layer.rank D ((a.trace D).mp dx).2 t td⟩

end Prepared

#print axioms Prepared.evaluate
end UltimateL.Intro.WeakCollapse.Steel66
