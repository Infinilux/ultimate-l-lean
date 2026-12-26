import UBDerivedIndexedTagUnion
import UBDerivedBoundedTagFunctionCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 4000000

private theorem vp_index_recode_left {w A Γ X Y d p q x : M.Domain}
    (prod : M.IsCartesianProduct I X A Γ) (fd : M.IsSetFunctionFromTo I d X Y)
    (fp : M.IsSetFunctionFromTo I p w X) (rec : Fseq_recode_d I d p q)
    (left : M.IsLeftFunctionProjection I x p w A)
    (keep : ∀ a b, M.PairMember I a b d → ∀ z y, I.Codes a z y → ∃ y', I.Codes b z y') :
    M.IsLeftFunctionProjection I x q w A := by
  refine ⟨left.1,fun k z => ⟨?_,?_⟩⟩
  · intro kz
    obtain ⟨a,y,ka,za⟩ := (left.2 k z).mp kz
    obtain ⟨b,_,ab⟩ := fd.2.2 a (fp.output_mem_of_pairMember ka)
    obtain ⟨y',by'⟩ := keep a b ab z y za
    exact ⟨b,y',(rec.2 k b).mpr ⟨a,ka,ab⟩,by'⟩
  · rintro ⟨b,y,kb,zb⟩
    obtain ⟨a,ka,ab⟩ := (rec.2 k b).mp kb
    obtain ⟨z',_,y',_,za'⟩ := (prod a).mp (fp.output_mem_of_pairMember ka)
    obtain ⟨v,bv⟩ := keep a b ab z' y' za'
    have eq := (I.injective bv zb).1
    exact (left.2 k z).mpr ⟨a,y',ka,eq ▸ za'⟩

include Z in
theorem vp_index_tagged_lift {w A Γ old P Y X G F T S d x α p:M.Domain}
    (hw:M.IsOmega w)(inT:M.mem α old)
    (prod:M.IsCartesianProduct I P old Γ)(alphabet:M.IsCartesianProduct I Y A P)
    (letters:M.IsCartesianProduct I X A Γ)
    (big:Fseq_space_d I w Y F)(small:Fseq_space_d I w X G)
    (drop:Tv_drop_d I Y X d)(tag:VpIndexTagged Z d F α T S)
    (fp:M.IsSetFunctionFromTo I p w X)(bp:Branch_d G T p)(left:M.IsLeftFunctionProjection I x p w A):
    ∃q,M.IsSetFunctionFromTo I q w Y∧Branch_d F S q∧M.IsLeftFunctionProjection I x q w A∧
      ∀i v,Rd_entry_d i v q→∃a,Rd_entry_d i a p∧VpIndexLiftLetter α a v:=by
  obtain ⟨U,pull⟩:=tr_pull_exists_l I Z d F T
  obtain ⟨g,fg,read⟩ := vp_index_lift_map Z inT prod alphabet letters
  obtain ⟨q,fq,enc⟩ := ZF.fseq_compose_l I Z fg fp
  have rightInverse a b (ab : M.PairMember I a b g) : M.PairMember I b a d := by
    obtain ⟨z,c,v,az,tv,bz⟩ := ((read a b).mp ab).2
    exact (drop.2 b a).mpr ⟨fg.output_mem_of_pairMember ab,z,α,c,v,bz,tv,az⟩
  have dec : Fseq_recode_d I d q p := by
    refine ⟨fp.1.1,fun i a => ⟨?_,?_⟩⟩
    · intro ia
      obtain ⟨b,_,ab⟩ := fg.2.2 a (fp.output_mem_of_pairMember ia)
      exact ⟨b,(enc.2 i b).mpr ⟨a,ia,ab⟩,rightInverse a b ab⟩
    · rintro ⟨b,ib,ba⟩
      obtain ⟨a',ia',ab⟩ := (enc.2 i b).mp ib
      exact (drop.1.1.2 b a' a (rightInverse a' b ab) ba) ▸ ia'
  have qb := (pull.branch_l I Z hw drop.1 big small fq dec).mpr bp
  refine ⟨q,fq,?_,vp_index_recode_left Z letters fg fp enc left ?_,?_⟩
  · intro t ht tq
    refine (tag t).mpr ⟨ht,?_,((pull t).mp (qb t ht tq)).2⟩
    intro e he
    obtain ⟨k,b,kb⟩ := fq.1.1 e (tq e he)
    obtain ⟨a,_,ab⟩ := (enc.2 k b).mp ⟨e,kb,tq e he⟩
    obtain ⟨z,c,v,_,tv,bz⟩ := ((read a b).mp ab).2
    exact ⟨k,b,z,c,v,kb,bz,tv⟩
  · rintro a b hit z v zv
    obtain ⟨a',c,v',av,_,ac⟩ := ((read a b).mp hit).2
    obtain ⟨rfl,rfl⟩ := I.injective av zv
    exact ⟨v',ac⟩


  · intro i v iv
    obtain ⟨a,ia,av⟩:=(enc.2 i v).mp iv
    exact ⟨a,ia,((read a v).mp av).2⟩

#print axioms vp_index_tagged_lift
end UltimateL.HODSeat.RelativeDegree.Vopenka
