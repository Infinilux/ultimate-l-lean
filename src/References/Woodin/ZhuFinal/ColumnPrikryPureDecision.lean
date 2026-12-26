import ColumnPrikryBadSuccessors
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem prikry_avoiding_pure_tree {w F X U C D0 D1 t : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (ct : MathiasTree Z w F X U t C)
    (d0 : PrikryDecisionSet Z w F X U D0) (d1 : PrikryDecisionSet Z w F X U D1)
    (bad0 : ¬ PrikryPureAt Z w F X U C D0 t) (bad1 : ¬ PrikryPureAt Z w F X U C D1 t) :
    ∃ V,MathiasTree Z w F X U t V ∧ M.MemberSubset V C ∧
      ∀ s,M.mem s V → M.MemberSubset t s →
        ¬ PrikryPureAt Z w F X U C D0 s ∧ ¬ PrikryPureAt Z w F X U C D1 s := by
  obtainₛ V,vr := ⟪s ∈ C | s ⊆ t ∨ (t ⊆ s ∧ ∀ q ∈ F,t ⊆ q → q ⊆ s →
    ¬ PrikryPureAt(w,F,X,U,C,D0,q) ∧ ¬ PrikryPureAt(w,F,X,U,C,D1,q))⟫
  have avoid s (sv : M.mem s V) (ts : M.MemberSubset t s) :
      ∀ q,M.mem q F → M.MemberSubset t q → M.MemberSubset q s →
        ¬ PrikryPureAt Z w F X U C D0 q ∧ ¬ PrikryPureAt Z w F X U C D1 q := by
    intro q qf tq qs
    rcases ((vr s).mp sv).2 with st|h
    · have eq := Z.1.eq_of_same_members q t (fun a=>⟨fun aq=>st a (qs a aq),tq a⟩)
      exact eq.symm ▸ ⟨bad0,bad1⟩
    · exact h.2 q qf tq qs
  refine ⟨V,⟨ct.1,(vr t).mpr ⟨ct.2.1,.inl (fun _ h=>h)⟩,?_,?_,?_⟩,
    fun s sv=>((vr s).mp sv).1,?_⟩
  · intro s sv
    exact ct.2.2.1 s ((vr s).mp sv).1
  · intro s sv q qf qs
    obtain ⟨sc,h⟩ := (vr s).mp sv
    refine (vr q).mpr ⟨ct.2.2.2.1 s sc q qf qs,?_⟩
    rcases h with st|⟨ts,h⟩
    · exact .inl (fun a aq=>st a (qs a aq))
    · rcases word_prefix_comparable Z hw space qf ct.1 (ct.2.2.1 s sc).1 qs ts with qt|tq
      · exact .inl qt
      · exact .inr ⟨tq,fun r rf tr rq=>h r rf tr (fun x xr=>qs x (rq x xr))⟩
  · intro s sv ts
    have sc := ((vr s).mp sv).1
    have sf := (ct.2.2.1 s sc).1
    obtain ⟨b0,b1⟩ := avoid s sv ts s sf ts (fun _ h=>h)
    obtain ⟨A,au,ar⟩ := prikry_bad_successors Z hw space ult ct ts sc d0 d1 b0 b1
    obtainₛ B,br := ⟪x ∈ X | ∃ v ∈ V,v ∈ F ∧ fseq_end_sat_l(w,v,s,x)⟫ using J
    have bu := ult.1.2.2.1 A B au (fun x xa=>by
      obtain ⟨v,vc,vs,vb0,vb1⟩ := ar x xa
      have vf := (ct.2.2.1 v vc).1
      have tv : M.MemberSubset t v := fun a at'=>vs.subset_l J a (ts a at')
      have vv := (vr v).mpr ⟨vc,.inr ⟨tv,fun q qf tq qv=>by
        rcases snoc_prefix_le Z hw space qf sf vf vs qv with qs|eq
        · exact avoid s sv ts q qf tq qs
        · exact eq.symm ▸ ⟨vb0,vb1⟩⟩⟩
      exact (br x).mpr ⟨ult.1.1 A au x xa,v,vv,vf,vs⟩) (fun x xb=>((br x).mp xb).1)
    exact ⟨B,bu,br⟩
  · intro s sv ts
    exact avoid s sv ts s (ct.2.2.1 s ((vr s).mp sv).1).1 ts (fun _ h=>h)

/- The full pure decision property for actual regular decision sets.
The proof works without selecting subtrees simultaneously over the
degree space and does not invoke an external well-order. -/
include Z in
theorem prikry_pure_decision {w F X U C D0 D1 t : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (ct : MathiasTree Z w F X U t C)
    (d0 : PrikryDecisionSet Z w F X U D0) (d1 : PrikryDecisionSet Z w F X U D1)
    (dense : ∀ p,MathiasCondition Z w F X U p →
      ∃ q,MathiasCondition Z w F X U q ∧ MathiasOrder (M:=M) q p ∧
        (M.mem q D0 ∨ M.mem q D1)) :
    PrikryPureAt Z w F X U C D0 t ∨ PrikryPureAt Z w F X U C D1 t := by
  apply Classical.byContradiction
  intro no
  obtain ⟨V,vt,vc,avoid⟩ := prikry_avoiding_pure_tree Z hw space ult ct d0 d1
    (fun h=>no (.inl h)) (fun h=>no (.inr h))
  obtain ⟨p,pv⟩ := J.total t V
  obtain ⟨q,qp,qt,d⟩ := dense p ⟨t,V,pv,vt⟩
  obtain ⟨s,B,sb,bt⟩ := qp
  obtain ⟨s',B',t',V',sb',pv',ts,bv⟩ := qt
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M sb sb'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pv pv'
  obtain ⟨n0,n1⟩ := avoid s (bv s bt.2.1) ts
  have bc : M.MemberSubset B C := fun x xb=>vc x (bv x xb)
  rcases d with h|h
  · exact n0 ⟨q,h,B,sb,bt,bc⟩
  · exact n1 ⟨q,h,B,sb,bt,bc⟩
#print axioms prikry_pure_decision
end UltimateL.RouteCol
