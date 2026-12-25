import UltimateL_WoodinIssue30Steel67Antichain
import UltimateL_CaptureWide
/-!
# Steel 6.6: a common reflected layer closed under all small graphs

Strong enough for the true tower representatives, without requiring
an inaccessible above the arbitrary tree and ordinal parameters.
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


set_predicate Cover / cover_m (x κ) in M using I,Z.1 :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧ Hmem_d(κ,x)⟫

structure Layer (w V θ H : M.Domain) : Prop where
  rank : V_d I θ H
  lim : M.IsLimitOrdinal θ
  hi : M.mem w θ
  her : H_d I θ H
  vh : M.mem V H
  budget : ∃ ν μ, M.IsCofinality I ν θ ∧ M.mem μ ν ∧ M.CardinalLessOrEqual I V μ

theorem wide (hw : M.IsOmega w) (V pack : M.Domain) (Φ : List Lr_formula) :
    ∃ θ H, Layer C w V θ H ∧ M.mem pack H ∧ ∀ q ∈ Φ, Lr_reflect_d q.2.val H := by
  obtain ⟨ν,L,reg,_,her,vl⟩ := ZFC.h_cover_l I C hw V
  obtain ⟨S,μ,tc,mn,sm⟩ := (her V).mp vl
  have sub : M.MemberSubset V S := tc.1 V tc.2.1
  obtainₛ inj,emb := ⟪V ↪ S⟫ using I via sub
  obtain ⟨f,fi⟩ := sm
  have size := ZF.exists_compositionInjection Z I emb fi
  let φ : UnarySchema 1 := ⟨closedₛ cover_m (.bound 1) .newest⟩
  let qs := Φ.flatMap (fun p : Lr_formula => @lr_queries_l p.1 p.2.val p.2.property)
  let Ψ : Lr_family := ⟨1,φ⟩ :: qs
  let v : Fin 3 → M.Domain := fun i => [w,V,pack].get i
  obtain ⟨P,_,mem⟩ := ZF.finite_params_l I Z hw v
  obtain ⟨θ,card,lim,cf,step⟩ := CaptureModel.wide_chain I C hw reg Ψ P
  obtain ⟨H,vh⟩ := ZF.v_exists_l I Z lim.1
  have tr := v_transitive_l I vh
  obtain ⟨α,ha⟩ := lim.2.1
  obtain ⟨_,_,_,_,_,_,bt,_,vx,px,_⟩ := step α ha
  have pp i : M.mem (v i) H := tr P (tr _ (ZF.v_mem_l I Z vx vh bt) P px)
    _ ((mem _).mpr ⟨i,rfl⟩)
  have closed : Lr_step_d Ψ H H := by
    intro q hq ρ hρ hex
    obtain ⟨a,B,at',vb,hb⟩ := CaptureModel.finite_rank_bound I Z lim vh ρ.bound hρ
    obtain ⟨γ,β,W,X,ag,_,bt,vw,vx,_,s⟩ := step a at'
    have bw := v_transitive_l I vw _ (ZF.v_mem_l I Z vb vw ag)
    obtain ⟨x,xx,ok⟩ := s q hq ρ (fun i => bw _ (hb i)) hex
    exact ⟨x,tr _ (ZF.v_mem_l I Z vx vh bt) _ xx,ok⟩
  have hθ : H_d I θ H := by
    intro x
    constructor
    · intro xh
      let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
      have read b : φ.denote ρ b ↔ Cover C x b := by
        simp only [φ,schema_eval,cover_sat_l C];rfl
      obtain ⟨χ,D,reg,_,hd,xd⟩ := ZFC.h_cover_l I C hw x
      obtain ⟨κ,kh,ok⟩ := closed ⟨1,φ⟩ (List.mem_cons_self ..) ρ (fun _ => xh)
        ⟨χ,(read χ).mpr ⟨reg.isCardinal,(hd x).mp xd⟩⟩
      obtain ⟨kc,T,η,t,nk,small⟩ := (read κ).mp ok
      have kt := ZF.v_ordinal_height_l Z vh kc.1 kh
      exact ⟨T,η,t,lim.1.transitive κ kt η nk,small⟩
    · rintro ⟨T,η,t,et,small⟩
      exact ZF.rk_transitive_bound_l I Z t.1 card et small vh x t.2.1
  refine ⟨θ,H,⟨vh,lim,ZF.v_ordinal_height_l Z vh (hw.isOrdinal k) (pp 0),hθ,pp 1,
    ν,μ,cf,mn,size⟩,pp 2,?_⟩
  intro q hq ρ params
  exact lr_reflect_core_l q.2.val q.2.property
    (fun r hr => closed r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q,hq,hr⟩)))
    ρ (ρ.push H) .newest (fun i => .bound i.succ) rfl (fun _ => rfl) params

namespace Layer
variable {C} (a : Layer C w V θ H)
include a

theorem function {D F} (dv : M.mem D V) (tr : M.TransitiveSet V)
    (fn : M.IsSetFunctionFromTo I F D H) : M.mem F H := by
  obtain ⟨ν,μ,cf,mn,f,hf⟩ := a.budget
  have sub : M.MemberSubset D V := tr D dv
  obtainₛ g, hg := ⟪D ↪ V⟫ using I via sub
  have small := ZF.exists_compositionInjection Z I hg hf
  exact (ZF.v_small_function_l Z cf mn small (v_transitive_l I a.rank V a.vh D dv) a.rank fn).choose_spec.2.2

end Layer
#print axioms wide
#print axioms Layer.function
end UltimateL.Intro.WeakCollapse.Steel66
