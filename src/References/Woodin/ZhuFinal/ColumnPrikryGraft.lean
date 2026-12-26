import ColumnMathiasPoset
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryChild / prikryChild_m (w F X U C D s x v W p) in M using Z,Z.1,J :=
  ⟪fseq_end_sat_l(w,v,s,x) ∧ kpair0_sat_l(p,v,W) ∧ p ∈ D ∧
    MathiasTree(w,F,X,U,v,W) ∧ W ⊆ C⟫

set_predicate PrikryGraft / prikryGraft_m (w F X U C D s G r) in M using Z,Z.1,J :=
  ⟪∃ x ∈ G,∃ v W p,PrikryChild(w,F,X,U,C,D,s,x,v,W,p) ∧ r ∈ W⟫

include Z in
theorem prikry_graft_tree {w F X U C D s G : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (sf : M.mem s F) (gu : M.mem G U)
    (child : ∀ x,M.mem x G → ∃ v W p,PrikryChild Z w F X U C D s x v W p) :
    ∃ V,MathiasTree Z w F X U s V ∧ M.MemberSubset V C ∧
      ∀ r,M.mem r V ↔ PrikryGraft Z w F X U C D s G r := by
  obtainₛ V,vr := ⟪r ∈ F | PrikryGraft(w,F,X,U,C,D,s,G,r)⟫
  have add x v W p r (xg : M.mem x G) (ch : PrikryChild Z w F X U C D s x v W p) (rw : M.mem r W) :
      M.mem r V := (vr r).mpr ⟨(ch.2.2.2.1.2.2.1 r rw).1,x,xg,v,W,p,ch,rw⟩
  have all r (rv : M.mem r V) := ((vr r).mp rv).2
  have root : M.mem s V := by
    obtain ⟨x,xg⟩ := ult.2.1 G gu
    obtain ⟨v,W,p,ch⟩ := child x xg
    exact add x v W p s xg ch (ch.2.2.2.1.2.2.2.1 v ch.2.2.2.1.2.1 s sf (ch.1.subset_l J))
  refine ⟨V,⟨sf,root,?_,?_,?_⟩,?_,?_⟩
  · intro r rv
    obtain ⟨x,xg,v,W,p,ch,rw⟩ := all r rv
    have wt := ch.2.2.2.1
    have rc := wt.2.2.1 r rw
    refine ⟨rc.1,?_⟩
    rcases rc.2 with rv'|vr'
    · rcases snoc_prefix_le Z hw space rc.1 sf wt.1 ch.1 rv' with rs|eq
      · exact .inl rs
      · exact .inr (eq.symm ▸ ch.1.subset_l J)
    · exact .inr (fun a as'=>vr' a (ch.1.subset_l J a as'))
  · intro r rv q qf qr
    obtain ⟨x,xg,v,W,p,ch,rw⟩ := all r rv
    exact add x v W p q xg ch (ch.2.2.2.1.2.2.2.1 r rw q qf qr)
  · intro r rv sr
    obtainₛ A,ar := ⟪x ∈ X | ∃ v ∈ V,v ∈ F ∧ fseq_end_sat_l(w,v,r,x)⟫ using J
    have au : M.mem A U := by
      by_cases eq : r=s
      · subst r
        exact ult.1.2.2.1 G A gu (fun x xg=>by
          obtain ⟨v,W,p,ch⟩ := child x xg
          have wt := ch.2.2.2.1
          exact (ar x).mpr ⟨ult.1.1 G gu x xg,v,add x v W p v xg ch wt.2.1,wt.1,ch.1⟩)
          (fun x xa=>((ar x).mp xa).1)
      · obtain ⟨x,xg,v,W,p,ch,rw⟩ := all r rv
        have wt := ch.2.2.2.1
        have rf := (wt.2.2.1 r rw).1
        have vr' : M.MemberSubset v r := by
          rcases (wt.2.2.1 r rw).2 with rv'|vr'
          · rcases snoc_prefix_le Z hw space rf sf wt.1 ch.1 rv' with rs|eq'
            · exact (eq (Z.1.eq_of_same_members r s fun a=>⟨rs a,sr a⟩)).elim
            · exact eq' ▸ fun _ h=>h
          · exact vr'
        obtain ⟨B,bu,br⟩ := wt.2.2.2.2 r rw vr'
        exact ult.1.2.2.1 B A bu (fun y yb=>by
          obtain ⟨yx,u,uw,uf,ue⟩ := (br y).mp yb
          exact (ar y).mpr ⟨yx,u,add x v W p u xg ch uw,uf,ue⟩) (fun y ya=>((ar y).mp ya).1)
    exact ⟨A,au,ar⟩
  · intro r rv
    obtain ⟨x,xg,v,W,p,ch,rw⟩ := all r rv
    exact ch.2.2.2.2 r rw
  · intro r
    exact ⟨all r,fun ⟨x,xg,v,W,p,ch,rw⟩=>add x v W p r xg ch rw⟩
#print axioms prikry_graft_tree
end UltimateL.RouteCol
