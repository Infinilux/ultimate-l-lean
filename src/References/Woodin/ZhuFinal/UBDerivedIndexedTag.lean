import UBDerivedBoundedFunctionCapture
import UltimateL_WoodinSteelTagImage
import OrdGameCommonAlphabet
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

set_predicate VpIndexTagged / vp_index_tagged_m (d F α T S) in M using I :=
  ⟪∀ p,p∈S↔p∈F∧Steel_mark_d(α,p)∧∃q∈T,fseq_recode_sat_l(d,p,q)⟫
include Z in
theorem vp_index_tagged_exists (d F α T:M.Domain):∃S,VpIndexTagged Z d F α T S:=by
  obtainₛ S,sr:=⟪p∈F | Steel_mark_d(α,p)∧∃q∈T,Fseq_recode_d(d,p,q)⟫ using I
  exact ⟨S,sr⟩
include Z in
theorem vp_index_tagged_tree {w X Y d F G α T S:M.Domain}
    (fd:M.IsSetFunctionFromTo I d X Y)(space:Fseq_space_d I w X F)
    (target:Fseq_space_d I w Y G)(old:Tree_d G T)(tag:VpIndexTagged Z d F α T S):Tree_d F S:=by
  obtain ⟨P,pull⟩:=tr_pull_exists_l I Z d F T
  have tree:=pull.tree_l I Z fd space target old
  refine ⟨fun s h=>((tag s).mp h).1,?_⟩
  intro s ss t tf ts
  obtain ⟨sf,ms,read⟩:=(tag s).mp ss
  have tp:=tree.2 s ((pull s).mpr ⟨sf,read⟩) t tf ts
  exact (tag t).mpr ⟨tf,fun e he=>ms e (ts e he),((pull t).mp tp).2⟩

set_predicate VpIndexLiftLetter / vp_index_lift_letter_m (T a b) in M :=
  ⟪∃ x y z, kpair0_sat_l(a,x,y) ∧ kpair0_sat_l(z,T,y) ∧ kpair0_sat_l(b,x,z)⟫

theorem vp_index_lift_map {A Γ old P Y X T : M.Domain} (inT : M.mem T old)
    (prod : M.IsCartesianProduct I P old Γ) (alphabet : M.IsCartesianProduct I Y A P)
    (letters : M.IsCartesianProduct I X A Γ) :
    ∃ g, M.IsSetFunctionFromTo I g X Y ∧ ∀ p q,
      M.PairMember I p q g ↔ M.mem p X ∧ VpIndexLiftLetter T p q := by
  obtainₛ (point) g, fn, gr := ⟪p ∈ X ↦ q ∈ Y | VpIndexLiftLetter(T,p,q)⟫ using I
  case value =>
    intro p hp
    obtain ⟨x,xA,y,yΓ,xy⟩ := (letters p).mp hp
    obtain ⟨z,tz⟩ := I.total T y
    obtain ⟨b,xb⟩ := I.total x z
    refine ⟨b,(alphabet b).mpr ⟨x,xA,z,(prod z).mpr ⟨T,inT,y,yΓ,tz⟩,xb⟩,⟨x,y,z,xy,tz,xb⟩,?_⟩
    rintro b' ⟨x',y',z',xy',tz',xb'⟩
    obtain ⟨rfl,rfl⟩ := I.injective xy xy'
    obtain rfl := I.unique tz tz'
    exact I.unique xb xb'
  exact ⟨g,fn,gr⟩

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

/-- Tagging preserves the projected real, not just nonemptiness.
The forward direction erases tags, and the reverse direction forms
an actual internal function inserting the designated tag at every
coordinate of the original branch. -/
theorem vp_index_tagged_projection {w A Γ old P Y X G F T S d x α : M.Domain}
    (hw : M.IsOmega w) (inT : M.mem α old)
    (prod : M.IsCartesianProduct I P old Γ) (alphabet : M.IsCartesianProduct I Y A P)
    (letters : M.IsCartesianProduct I X A Γ)
    (big : Fseq_space_d I w Y F) (small : Fseq_space_d I w X G)
    (drop : Tv_drop_d I Y X d) (tag : VpIndexTagged Z d F α T S) :
    Tp_projection_d I w A Y F S x ↔ Tp_projection_d I w A X G T x := by
  obtain ⟨U,pull⟩ := tr_pull_exists_l I Z d F T
  constructor
  · rintro ⟨q,fq,bq,left⟩
    obtain ⟨p,fp,rec⟩ := ZF.fseq_compose_l I Z drop.1 fq
    have br : Branch_d F U q := by
      intro t ht ts
      obtain ⟨_,_,hit⟩ := (tag t).mp (bq t ht ts)
      exact (pull t).mpr ⟨ht,hit⟩
    refine ⟨p,fp,(pull.branch_l I Z hw drop.1 big small fq rec).mp br,
      vp_index_recode_left Z alphabet drop.1 fq rec left ?_⟩
    rintro a b hit z v zv
    obtain ⟨a',i,c,v',av,ic,ac⟩ := ((drop.2 a b).mp hit).2
    obtain ⟨rfl,rfl⟩ := I.injective av zv
    exact ⟨c,ac⟩
  · rintro ⟨p,fp,bp,left⟩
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
    refine ⟨q,fq,?_,vp_index_recode_left Z letters fg fp enc left ?_⟩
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


#print axioms vp_index_tagged_projection
end UltimateL.HODSeat.RelativeDegree.Vopenka
