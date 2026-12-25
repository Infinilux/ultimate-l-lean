import UltimateL_WoodinIssue30TowerQueries
/-!
# Steel 6.6: a set in the captured hull containing the trace is stationary

A putative counter-test is returned to X by one finite query. The
*same* trace, not a different point, is closed under that counter-test.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}


set_predicate Selected / selected_m (w V X a) in M using I,Z.1 :=
  ⟪a ∈ X ∧ Ct_cond_d(w,V,a) ∧ ∃ R t, Formula.satisfies_isUnion_iff(R,a) ∧
    Sp_inter_d(R,X,t) ∧ t ∈ a⟫

set_predicate Miss / miss_m (w W a F) in M using I,Z.1 :=
  ⟪∃ S, Fseq_space_d(w,W,S) ∧ Formula.satisfies_isFunctionFromTo_iff(F,S,W) ∧
    ¬ (∃ t ∈ a, Fs_closed_d(w,F,t))⟫

noncomputable def miss : UnarySchema 3 :=
  ⟨closedₛ miss_m (.bound 1) (.bound 2) (.bound 3) .newest⟩

variable {C}
theorem Selected.up (sel : Selected C w V X a) (dx : M.mem d X) (cond : Ct_cond_d I w V d)
    (le : Ft_le_d (M:=M) a d) : Selected C w V X d := by
  obtain ⟨_,_,R,t,hr,hit,ta⟩ := sel
  obtain ⟨_,U,_,hu,_⟩ := cond.1
  obtain ⟨sub,proj⟩ := ft_le_read_l Z.1 hr hu le
  obtain ⟨s,sd,tr⟩ := proj t ta
  exact ⟨dx,cond,U,s,hu,hit.comp_l sub tr,sd⟩

namespace Prepared
variable (p : Prepared C w Λ V θ H b χ L B X)
include p

theorem start (cond : Ct_cond_d I w V b) : Selected C w V X b := by
  obtain ⟨_,_,bx,U,hu,⟨t,tb,hit⟩,_⟩ := p.point
  exact ⟨bx,cond,U,t,hu,hit,tb⟩

theorem closed {S F} (wv : M.mem W V) (tr : Sp_inter_d W X t)
    (fx : M.mem F X) (fn : M.IsSetFunctionFromTo I F S W) : Fs_closed_d I w F t := by
  have wh := v_transitive_l I p.layer.rank V p.layer.vh W wv
  have tb : Sp_inter_d W B t := by
    intro z
    rw [tr z,p.trace z]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,v_transitive_l I p.layer.rank W wh z h.2⟩,h.2⟩⟩
  exact p.base.closed p.omega tb ((p.trace F).mp fx).1 fn

theorem selects (map : MapOn X Φ π) (q : ∀ r ∈ asks miss, r ∈ Φ)
    (wv : M.mem W V) (wx : M.mem W X) (ax : M.mem a X)
    (sub : ∀ z, M.mem z a → M.MemberSubset z W ∧ M.CardinalLessOrEqual I z w)
    (hit : Sp_inter_d W X t) (ta : M.mem t a) :
    Selected C w V X a ∧ M.IsUnionOf W a := by
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l I Z p.omega W
  obtainₛ Q, power := ⟪𝒫(W)⟫
  have av := v_subset_mem_l I p.rank (v_power_mem_l I p.rank p.limit wv power)
    (show M.MemberSubset a Q from fun z za => (power z).mpr (sub z za).1)
  have stat : Fs_stationary_d I w W S a := by
    refine ⟨space,fun z za => (sub z za).1,⟨t,ta⟩,?_⟩
    intro F fn
    apply Classical.byContradiction
    intro no
    obtain ⟨e,_⟩ := (map.range _).mp wx
    letI : Nonempty N.Domain := ⟨e⟩
    let ρ : Env M 3 := ⟨fun i => [w,W,a].get i,fun _ => w⟩
    have read f : miss.denote ρ f ↔ Miss C w W a f := by
      simp only [miss,schema_eval,miss_sat_l C];rfl
    obtain ⟨g,gx,missed⟩ := map.query miss q ρ
      (Fin.cases p.numbers.1 (Fin.cases wx (Fin.cases ax (fun i => i.elim0))))
      ⟨F,(read F).mpr ⟨S,space,fn,no⟩⟩
    obtain ⟨S',_,gn,fail⟩ := (read g).mp missed
    exact fail ⟨t,ta,p.closed wv hit gx gn⟩
  have union := stat.union_l I Z p.omega
  exact ⟨⟨ax,⟨⟨av,W,S,union,stat⟩,fun z za => (sub z za).2⟩,W,t,union,hit,ta⟩,union⟩

end Prepared
#print axioms Selected.up
#print axioms Prepared.selects
end UltimateL.Intro.WeakCollapse.Steel66
