import ColumnPrikryGraft
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem prikry_graft_compatible {w F X U C D s G V r B q : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (sf : M.mem s F) (gu : M.mem G U)
    (child : ∀ x,M.mem x G → ∃ v W p,PrikryChild Z w F X U C D s x v W p)
    (vg : ∀ r,M.mem r V ↔ PrikryGraft Z w F X U C D s G r)
    (qt : MathiasTree Z w F X U r B) (pair : KPair_d M q r B)
    (sr : M.MemberSubset s r) (bv : M.MemberSubset B V) :
    ∃ p u, M.mem p D ∧ MathiasCondition Z w F X U u ∧ MathiasOrder (M:=M) u q ∧ MathiasOrder (M:=M) u p := by
  by_cases eq : r=s
  · subst r
    obtain ⟨A,au,ar⟩ := qt.2.2.2.2 s qt.2.1 (fun _ h=>h)
    obtain ⟨K',ku,ka,kg⟩ := ult.1.2.2.2 A G au gu
    obtain ⟨x,xk⟩ := ult.2.1 K' ku
    obtain ⟨_,v,vb,vf,vs⟩ := (ar x).mp (ka x xk)
    obtain ⟨v',W,p,ch⟩ := child x (kg x xk)
    obtain rfl := fseq_end_rebuild_l J Z.1 vs ch.1
    obtain ⟨T,tr,tb,tw⟩ := mathias_intersection Z ult qt ch.2.2.2.1 (vs.subset_l J) vb
    obtain ⟨u,ut⟩ := J.total v T
    exact ⟨p,u,ch.2.2.1,⟨v,T,ut,tr⟩,⟨v,T,s,B,ut,pair,(vs.subset_l J),tb⟩,
      ⟨v,T,v,W,ut,ch.2.1,(fun _ h=>h),tw⟩⟩
  · have rv := bv r qt.2.1
    obtain ⟨x,xg,v,W,p,ch,rw⟩ := (vg r).mp rv
    have wt := ch.2.2.2.1
    have vr : M.MemberSubset v r := by
      rcases (wt.2.2.1 r rw).2 with rv'|vr'
      · rcases snoc_prefix_le Z hw space qt.1 sf wt.1 ch.1 rv' with rs|eq'
        · exact (eq (Z.1.eq_of_same_members r s fun a=>⟨rs a,sr a⟩)).elim
        · exact eq' ▸ fun _ h=>h
      · exact vr'
    obtain ⟨T,tr,tw,tb⟩ := mathias_intersection Z ult wt qt vr rw
    obtain ⟨u,ut⟩ := J.total r T
    exact ⟨p,u,ch.2.2.1,⟨r,T,ut,tr⟩,⟨r,T,r,B,ut,pair,(fun _ h=>h),tb⟩,
      ⟨r,T,v,W,ut,ch.2.1,vr,tw⟩⟩

/- If D is the regular open set of conditions deciding one value,
a large family of children deciding that value already yields a
pure decision at the old stem. No global choice of subtrees. -/
include Z in
theorem prikry_graft_decision {w F X U C D s G : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (sf : M.mem s F) (gu : M.mem G U)
    (child : ∀ x,M.mem x G → ∃ v W p,PrikryChild Z w F X U C D s x v W p)
    (closed : ∀ p q,MathiasCondition Z w F X U p → M.mem q D → MathiasOrder (M:=M) p q → M.mem p D)
    (regular : ∀ p,MathiasCondition Z w F X U p →
      (∀ r,MathiasCondition Z w F X U r → MathiasOrder (M:=M) r p →
        ∃ q,M.mem q D ∧ MathiasOrder (M:=M) q r) → M.mem p D) :
    ∃ V p,MathiasTree Z w F X U s V ∧ M.MemberSubset V C ∧ KPair_d M p s V ∧ M.mem p D := by
  obtain ⟨V,vt,vc,vg⟩ := prikry_graft_tree Z hw space ult sf gu child
  obtain ⟨p,pv⟩ := J.total s V
  refine ⟨V,p,vt,vc,pv,regular p ⟨s,V,pv,vt⟩ ?_⟩
  intro r rc rp
  obtain ⟨t,B,rt,bt⟩ := rc
  obtain ⟨t',B',s',V',rt',pv',st,bv⟩ := rp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M rt rt'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pv pv'
  obtain ⟨q,u,qd,uc,ur,uq⟩ := prikry_graft_compatible Z hw space ult sf gu child vg bt rt st bv
  exact ⟨u,closed u q uc qd uq,ur⟩
#print axioms prikry_graft_decision
end UltimateL.RouteCol
