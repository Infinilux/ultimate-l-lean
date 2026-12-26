import ColumnPrikryGraftDecision
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryPureAt / prikryPureAt_m (w F X U C D s) in M using Z,Z.1,J :=
  ⟪∃ p ∈ D,∃ W,kpair0_sat_l(p,s,W) ∧ MathiasTree(w,F,X,U,s,W) ∧ W ⊆ C⟫

structure PrikryDecisionSet (w F X U D : M.Domain) : Prop where
  downward : ∀ p q,MathiasCondition Z w F X U p → M.mem q D → MathiasOrder (M:=M) p q → M.mem p D
  regular : ∀ p,MathiasCondition Z w F X U p →
    (∀ r,MathiasCondition Z w F X U r → MathiasOrder (M:=M) r p →
      ∃ q,M.mem q D ∧ MathiasOrder (M:=M) q r) → M.mem p D

include Z in
theorem prikry_bad_successors {w F X U C D0 D1 t s : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (ct : MathiasTree Z w F X U t C) (ts : M.MemberSubset t s) (sc : M.mem s C)
    (d0 : PrikryDecisionSet Z w F X U D0) (d1 : PrikryDecisionSet Z w F X U D1)
    (bad0 : ¬ PrikryPureAt Z w F X U C D0 s) (bad1 : ¬ PrikryPureAt Z w F X U C D1 s) :
    ∃ A,M.mem A U ∧ ∀ x,M.mem x A → ∃ v,M.mem v C ∧ Fseq_end_d J w v s x ∧
      ¬ PrikryPureAt Z w F X U C D0 v ∧ ¬ PrikryPureAt Z w F X U C D1 v := by
  obtain ⟨P,pw⟩ := ZF.exists_powerSet Z X
  have avoid {D} (d : PrikryDecisionSet Z w F X U D) (bad : ¬ PrikryPureAt Z w F X U C D s) :
      ∃ B,M.mem B U ∧ ∀ x,M.mem x B → ∀ v,Fseq_end_d J w v s x → ¬ PrikryPureAt Z w F X U C D v := by
    obtainₛ G,gr := ⟪x ∈ X | ∃ v W p,PrikryChild(w,F,X,U,C,D,s,x,v,W,p)⟫
    obtainₛ B,br := ⟪x ∈ X | x ∉ G⟫
    have gnot : ¬ M.mem G U := by
      intro gu
      obtain ⟨V,p,vt,vc,pv,pd⟩ := prikry_graft_decision Z hw space ult (ct.2.2.1 s sc).1 gu
        (fun x xg=>((gr x).mp xg).2) d.downward d.regular
      exact bad ⟨p,pd,V,pv,vt,vc⟩
    have bu := (maximal_decides_d K pw ult (fun x xg=>((gr x).mp xg).1) br).resolve_left gnot
    refine ⟨B,bu,?_⟩
    intro x xb v vs vp
    obtain ⟨p,pd,W,pw,wt,wc⟩ := vp
    obtain ⟨xx,ng⟩ := (br x).mp xb
    exact ng ((gr x).mpr ⟨xx,v,W,p,vs,pw,pd,wt,wc⟩)
  obtain ⟨B0,b0u,b0⟩ := avoid d0 bad0
  obtain ⟨B1,b1u,b1⟩ := avoid d1 bad1
  obtain ⟨A,au,ar⟩ := ct.2.2.2.2 s sc ts
  obtain ⟨B,bu,ba,bb0⟩ := ult.1.2.2.2 A B0 au b0u
  obtain ⟨D,du,db,db1⟩ := ult.1.2.2.2 B B1 bu b1u
  refine ⟨D,du,?_⟩
  intro x xd
  obtain ⟨xx,v,vc,vf,vs⟩ := (ar x).mp (ba x (db x xd))
  exact ⟨v,vc,vs,b0 x (bb0 x (db x xd)) v vs,b1 x (db1 x xd) v vs⟩
#print axioms prikry_bad_successors
end UltimateL.RouteCol
