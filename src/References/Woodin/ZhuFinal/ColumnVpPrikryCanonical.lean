import ColumnPrikryFormula
import ColumnVpHODPreserve
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryPureUnion / prikryPureUnion_m (w F X U C D t V) in M using Z,Z.1,J :=
  ⟪∀s,s∈V↔s∈F ∧ ∃p∈D,∃W,kpair0_sat_l(p,t,W) ∧ MathiasTree(w,F,X,U,t,W) ∧ W⊆C ∧ s∈W⟫

/- Canonical pure refinement from a regular decision set: the union
of *all* deciding trees with this stem still decides. No choice of
canonical tree or witnesses across a degree space. -/
include Z in
theorem prikry_pure_union {w F X U C D t : M.Domain}
    (ult : Maximal_d (ℳ:=M) X U) (dec : PrikryDecisionSet Z w F X U D)
    (yes : PrikryPureAt Z w F X U C D t) :
    ∃ V p,PrikryPureUnion Z w F X U C D t V∧MathiasTree Z w F X U t V∧
      M.MemberSubset V C∧KPair_d M p t V∧M.mem p D := by
  obtainₛ V,vr := ⟪s∈F | ∃p∈D,∃W,kpair0_sat_l(p,t,W)∧MathiasTree(w,F,X,U,t,W)∧W⊆C∧s∈W⟫
  obtain ⟨q,qd,A,qp,atree,ac⟩ := yes
  have vt : MathiasTree Z w F X U t V := by
    refine ⟨atree.1,(vr t).mpr ⟨atree.1,q,qd,A,qp,atree,ac,atree.2.1⟩,?_,?_,?_⟩
    · intro s sv
      obtain ⟨_,p,pd,B,pb,btree,bc,sb⟩ := (vr s).mp sv
      exact btree.2.2.1 s sb
    · intro s sv u uf us
      obtain ⟨_,p,pd,B,pb,btree,bc,sb⟩ := (vr s).mp sv
      exact (vr u).mpr ⟨uf,p,pd,B,pb,btree,bc,btree.2.2.2.1 s sb u uf us⟩
    · intro s sv ts
      obtain ⟨_,p,pd,B,pb,btree,bc,sb⟩ := (vr s).mp sv
      obtain ⟨J',ju,jr⟩ := btree.2.2.2.2 s sb ts
      obtainₛ A',ar := ⟪x∈X | ∃v∈V,v∈F∧fseq_end_sat_l(w,v,s,x)⟫ using J
      have au := ult.1.2.2.1 J' A' ju (fun x xj=>by
        obtain ⟨xx,v,vb,vf,vs⟩ := (jr x).mp xj
        exact (ar x).mpr ⟨xx,v,(vr v).mpr ⟨vf,p,pd,B,pb,btree,bc,vb⟩,vf,vs⟩)
        (fun x xa=>((ar x).mp xa).1)
      exact ⟨A',au,ar⟩
  have vc : M.MemberSubset V C := fun s sv=>by
    obtain ⟨_,_,_,B,_,_,bc,sb⟩ := (vr s).mp sv
    exact bc s sb
  obtain ⟨p,pv⟩ := J.total t V
  refine ⟨V,p,vr,vt,vc,pv,dec.regular p ⟨t,V,pv,vt⟩ ?_⟩
  intro r rc rp
  obtain ⟨u,B,rb,btree⟩ := rc
  obtain ⟨u',B',t',V',rb',pv',tu,bv⟩ := rp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M rb rb'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pv pv'
  obtain ⟨_,s,sd,W,sw,wt,wc,uw⟩ := (vr u).mp (bv u btree.2.1)
  obtain ⟨H,ht,hb,hw⟩ := mathias_intersection Z ult wt btree tu uw
  obtain ⟨j,jh⟩ := J.total u H
  have jc : MathiasCondition Z w F X U j := ⟨u,H,jh,ht⟩
  have js : MathiasOrder (M:=M) j s := ⟨u,H,t,W,jh,sw,tu,hb⟩
  have jr : MathiasOrder (M:=M) j r := ⟨u,H,u,B,jh,rb,fun _ h=>h,hw⟩
  exact ⟨j,dec.downward j s jc sd js,jr⟩

include Z in
theorem prikry_pure_union_unique {w F X U C D t V W : M.Domain}
    (v : PrikryPureUnion Z w F X U C D t V) (h : PrikryPureUnion Z w F X U C D t W) : V=W :=
  Z.1.eq_of_same_members _ _ (fun s=>(v s).trans (h s).symm)

#print axioms prikry_pure_union
end UltimateL.RouteCol
