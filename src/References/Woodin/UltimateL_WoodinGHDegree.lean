import UltimateL_WoodinGHLimitPreimage
import YesMetaZFC.SetTheory.Collapse.RelationMap

/-! Ordinal parameters for the signed continuous degrees.
The minimum principle is explicitly internal to the model. No external
well-foundedness assumption on its ordinals or its reals is made. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Every nonempty set of subsets of the real space has a member
continuously reducible, up to sign, to all the others. -/
def GhDegreeMinimum (R F : M.Domain) : Prop :=
  ∀ C, (∀ A, M.mem A C → M.MemberSubset A R) → (∃ A, M.mem A C) →
    ∃ A, M.mem A C ∧ ∀ B, M.mem B C → GhSignedReducible Z R F A B

set_predicate GhRed_d / ghRed_m (R F B A) in M using I :=
  ⟪(∃ f, cont_sat_l(F,R,f) ∧ ip_sat_l(R,f,A,B)) ∨
    (∃ C f, cm_sat_l(R,A,C) ∧ cont_sat_l(F,R,f) ∧ ip_sat_l(R,f,C,B))⟫

set_predicate GhBelow_d / ghBelow_m (R F G P) in M using Z, Z.1, I :=
  ⟪∀ p, p ∈ P ↔ ∃ a ∈ G, ∃ b ∈ G, kpair0_sat_l(p,a,b) ∧ ¬ GhRed_d(R,F,b,a)⟫

set_predicate GhDegree_d / ghDegree_m (R F A α) in M using Z, Z.1, I :=
  ⟪∃ G P D H x, (∀ a, a ∈ G ↔ a ⊆ R) ∧ GhBelow_d(R,F,G,P) ∧
    wc_map_sat_l(G,P,D,H) ∧ rd_entry0_sat_l(A,x,H) ∧
    V_bound_d(x,α) ∧ (∀ γ ∈ α, ¬ V_bound_d(x,γ))⟫

include Z

theorem gh_below_entry {R F G P a b : M.Domain} (rel : GhBelow_d Z R F G P)
    (ha : M.mem a G) (hb : M.mem b G) :
    Rd_entry_d a b P ↔ ¬ GhSignedReducible Z R F b a := by
  constructor
  · rintro ⟨p,kp,hp⟩
    obtain ⟨a',_,b',_,kp',neg⟩ := (rel p).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M kp kp'
    exact neg
  · intro neg
    obtain ⟨p,kp⟩ := I.total a b
    exact ⟨p,kp,(rel p).mpr ⟨a,ha,b,hb,kp,neg⟩⟩

/-- Construct the actual set relation, its internal collapse, and the
least cumulative level containing the value of A. The collapse is
allowed to identify distinct sets of reals. -/
theorem gh_degree_exists {R F A : M.Domain} (minimum : GhDegreeMinimum Z R F)
    (sub : M.MemberSubset A R) :
    ∃ α, M.IsOrdinal α ∧ GhDegree_d Z R F A α := by
  obtain ⟨G,pow⟩ := ZF.exists_powerSet Z R
  obtainₛ U,prod := ⟪G × G⟫ using I
  obtainₛ P,hp := ⟪p ∈ U | ∃ a ∈ G, ∃ b ∈ G, kpair0_sat_l(p,a,b) ∧ ¬ GhRed_d(R,F,b,a)⟫ using I
  have rel : GhBelow_d Z R F G P := by
    intro p
    refine (hp p).trans (and_iff_right_of_imp ?_)
    rintro ⟨a,ha,b,hb,kp,_⟩
    exact (prod p).mpr ⟨a,ha,b,hb,kp⟩
  have wf : Wf_rel_d G P := by
    intro C cg ne
    obtain ⟨a,ac,least⟩ := minimum C (fun b bc => (pow b).mp (cg b bc)) ne
    exact ⟨a,ac,fun b bc ba => (gh_below_entry Z rel (cg b bc) (cg a ac)).mp ba (least b bc)⟩
  obtain ⟨D,H,h⟩ := wc_map_exists_l Z wf
  obtain ⟨x,_,ax⟩ := h.function.2.1 A ((pow A).mpr sub)
  obtain ⟨γ,V,hv,xv⟩ := ZF.v_cover_l I Z x
  let φ : UnarySchema 1 := ⟨closedₛ v_bound_m kpair_convention_l (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have read a : φ.denote ρ a ↔ V_bound_d I x a := by
    simp only [schema_eval,φ,v_bound_sat_l I Z.1]
    rfl
  obtain ⟨α,ord,hit,least⟩ := ZF.ordinal_min_l Z φ ρ (v_ordinal_l I hv) ((read γ).mpr ⟨V,hv,xv⟩)
  exact ⟨α,ord,G,P,D,H,x,pow,rel,h,ax,(read α).mp hit,
    fun i hi bad => least i hi ((read i).mpr bad)⟩

/-- Equal ordinal tags force both signed reductions. The proof uses
the collapse equation, not injectivity of the collapse. -/
theorem gh_degree_compare {R F A B α : M.Domain}
    (a : GhDegree_d Z R F A α) (b : GhDegree_d Z R F B α) :
    GhSignedReducible Z R F A B := by
  obtain ⟨G,P,D,H,x,pow,rel,h,ax,⟨V,hv,xv⟩,_⟩ := a
  obtain ⟨G',P',D',H',y,pow',rel',h',by',_,least⟩ := b
  obtain rfl : G = G' := Z.1.eq_of_same_members G G' fun t => (pow t).trans (pow' t).symm
  obtain rfl : P = P' := Z.1.eq_of_same_members P P' fun t => (rel t).trans (rel' t).symm
  obtain rfl := h.graph_unique_l Z h'
  have ag := (h.function.bound_l ax).1
  have bg := (h.function.bound_l by').1
  apply Classical.byContradiction
  intro neg
  have yx := ((h.graph_l.2 A x ax).2.2 y).mpr
    ⟨B,bg,(gh_below_entry Z rel bg ag).mpr neg,by'⟩
  obtain ⟨γ,W,lt,hw,sub⟩ := (ZF.v_unfold_l I Z hv x).mp xv
  exact least γ lt ⟨W,hw,sub y yx⟩

#print axioms gh_degree_exists
#print axioms gh_degree_compare
end UltimateL.Intro.Remark44.Bounded
