import UltimateL_WoodinIssue30PointEvaluation
/-!
# Steel 6.6: larger seeds recover smaller seeds inside their evaluation hulls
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


set_predicate Cut / cut_m (W p t) in M :=
  ⟪(∀ z ∈ t, z ∈ p ∧ z ∈ W) ∧ (∀ z ∈ p, z ∈ W → z ∈ t)⟫

theorem cut_delta {n} (W p t : Term n) : Formula.IsDelta0 (cut_m W p t) :=
  .conj (.forallMem _ (.conj (.mem ..) (.mem ..))) (.forallMem _ (.imp (.mem ..) (.mem ..)))

theorem intersection (hw : M.IsOmega w) (tr : M.TransitiveSet H)
    (el : Bh_elem_d I w H Y) {p}
    (wy : M.mem W Y) (py : M.mem p Y) (th : M.mem t H)
    (hit : Sp_inter_d W p t) : M.mem t Y := by
  let φ : Delta0UnarySchema 2 :=
    {code := closedₛ cut_m (.bound 1) (.bound 2) .newest,delta0 := deltaₛ cut_delta ..}
  let ρ : Env M 2 := ⟨Fin.cases W (fun _ => p),fun _ => W⟩
  have rd b : φ.denote ρ b ↔ Cut (M:=M) W p b := readₛ cut_sat_l ..
  obtain ⟨c,R,d,S,model,sub,elem⟩ := el
  obtain ⟨b,by',ok⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ
    (Fin.cases wy (fun _ => py)) th ((rd t).mpr ⟨fun z => (hit z).mp,
      fun z zp zw => (hit z).mpr ⟨zp,zw⟩⟩)
  have right := (rd b).mp ok
  have eq := Z.1.eq_of_same_members b t fun z =>
    Iff.trans (show M.mem z b ↔ M.mem z p ∧ M.mem z W from
      ⟨right.1 z,fun h => right.2 z h.1 h.2⟩) (hit z).symm
  exact eq ▸ by'

namespace Prepared
variable {C} (a : Prepared C w Λ V θ H b χ L B X)
include a

theorem project (s : Slice C w Λ H X γ Y) (r : Slice C w Λ H X η U)
    (le : M.MemberSubset γ η) : M.MemberSubset Y U := by
  obtain ⟨eu,_,xu,available⟩ := a.evaluate r
  obtain ⟨el,_,W',D',p,wh,_,pt,_⟩ := r
  have pu := available W' p wh pt
  obtain ⟨gl,gx,W,D,t,rank,d,tr,ev⟩ := s
  obtain ⟨R,P,rv,_,rx,_⟩ := a.supports γ gl gx
  obtain rfl := ZF.v_unique_l I Z rv rank
  have lower := ZF.v_mono_l I Z rv wh le
  have hit : Sp_inter_d R p t := by
    intro z
    rw [tr z,pt z]
    exact ⟨fun h => ⟨⟨h.1,lower z h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have th := v_subset_mem_l I a.layer.rank ((a.trace R).mp rx).2
    (show M.MemberSubset t R from fun z hz => ((tr z).mp hz).2)
  have tu := intersection C a.omega (v_transitive_l I a.layer.rank) eu (xu R rx) pu th hit
  obtain ⟨c,F,e,Q,m,sub,elem⟩ := eu
  intro z zy
  obtain ⟨f,fx,fn,val⟩ := (ev z).mp zy
  exact mh_function_value_mem_l Z a.omega (v_transitive_l I a.layer.rank)
    m sub elem (xu f fx) tu fn val


theorem range :
    ∃ E, M.CardinalLessOrEqual I E w ∧
      ∀ U, M.mem U E ↔ ∃ γ, Slice C w Λ H X γ U := by
  obtain ⟨J,cap⟩ := sp_inter_exists_l k Λ X
  let φ : BinarySchema 4 := ⟨closedₛ slice_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,Λ,H,X].get i,fun _ => X⟩
  have rd γ U : φ.denote ρ γ U ↔ Slice C w Λ H X γ U := by
    simp only [φ,schema_eval,slice_sat_l C];rfl
  obtain ⟨Q,F,fn,choice⟩ := ZFC.collect_choice_l I C φ ρ J (by
    intro γ gj
    obtain ⟨gx,gl⟩ := (cap γ).mp gj
    obtain ⟨U,h⟩ := a.slice gl gx
    exact ⟨U,(rd γ U).mpr h⟩)
  obtainₛ E, ran := ⟪ranₛ(F)⟫ using I via fn.1,fn.2.1
  have fe : M.IsSetFunctionFromTo I F J E := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro γ h
    obtain ⟨Y,_,e⟩ := fn.2.2 γ h
    exact ⟨Y,(ran Y).mpr ⟨γ,e⟩,e⟩
  have jx : M.MemberSubset J X := fun z h => ((cap z).mp h).1
  obtainₛ i, inj := ⟪J ↪ X⟫ using I via jx
  obtain ⟨g,hg⟩ := a.point.2.1
  have small := ZF.exists_compositionInjection Z I inj hg
  have count := ZF.ordinal_image_bound_l I Z (a.omega.isOrdinal k) small fe (by
    intro Y hy
    obtain ⟨γ,e⟩ := (ran Y).mp hy
    exact ⟨γ,fn.input_mem_of_pairMember e,e⟩)
  refine ⟨E,count,fun U => (ran U).trans ?_⟩
  constructor
  · rintro ⟨γ,e⟩
    exact ⟨γ,(rd γ U).mp (choice γ U e)⟩
  · rintro ⟨γ,s⟩
    obtain ⟨Y,_,e⟩ := fn.2.2 γ ((cap γ).mpr ⟨s.2.1,s.1⟩)
    have eq := ((rd γ Y).mp (choice γ Y e)).unique s
    exact ⟨γ,eq ▸ e⟩

theorem directed :
    ∃ Y, Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
      ∀ z, M.mem z Y ↔ ∃ γ U, Slice C w Λ H X γ U ∧ M.mem z U := by
  obtain ⟨E,small,ran⟩ := a.range
  obtainₛ Y, union := ⟪⋃E⟫
  obtain ⟨U,s⟩ := a.slice a.above a.numbers.1
  have ue := (ran U).mpr ⟨w,s⟩
  obtain ⟨el,_,xu,_⟩ := a.evaluate s
  have count := ZFC.countable_union_l I C a.omega small union (by
    intro P pe
    obtain ⟨_,r⟩ := (ran P).mp pe
    exact (a.evaluate r).2.1)
  obtain ⟨c,R,d,S,model,_,_⟩ := el
  obtain ⟨e,Q,sub,elementary⟩ := mh_elementary_union_l I Z a.omega model.1 ⟨U,ue⟩ union (by
    intro W D we de
    obtain ⟨γ,v⟩ := (ran W).mp we
    obtain ⟨η,r⟩ := (ran D).mp de
    rcases a.limit.1.wellOrder.linear.compare γ v.1 η r.1 with eq|lt|gt
    · have h := Z.1.eq_of_same_members _ _ eq
      subst η
      obtain rfl := v.unique r
      exact ⟨W,we,fun _ h => h,fun _ h => h⟩
    · exact ⟨D,de,a.project v r ((a.limit.1.mem r.1).transitive γ lt),fun _ h => h⟩
    · exact ⟨W,we,fun _ h => h,a.project r v ((a.limit.1.mem v.1).transitive η gt)⟩) (by
    intro W we
    obtain ⟨γ,v⟩ := (ran W).mp we
    obtain ⟨c',R',d',S',m,h,l⟩ := (a.evaluate v).1
    obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 m model
    exact ⟨d',S',h,l⟩)
  refine ⟨Y,⟨c,R,e,Q,model,sub,elementary⟩,count,
    fun z h => (union z).mpr ⟨U,ue,xu z h⟩,fun z => (union z).trans ?_⟩
  constructor
  · rintro ⟨W,we,zw⟩
    obtain ⟨γ,v⟩ := (ran W).mp we
    exact ⟨γ,W,v,zw⟩
  · rintro ⟨γ,W,v,zw⟩
    exact ⟨W,(ran W).mpr ⟨γ,v⟩,zw⟩

end Prepared
#print axioms Prepared.project
#print axioms Prepared.directed
end UltimateL.Intro.WeakCollapse.Steel66
