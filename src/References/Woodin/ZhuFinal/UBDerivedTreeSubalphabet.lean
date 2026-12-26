import UBDerivedBranchLabelForcing
import UltimateL_SteelRecodedComplement
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem vp_subalphabet_fseq {w Y Q F F₀:M.Domain}
    (sub:M.MemberSubset Q Y) (words:Fseq_space_d J w Y F) (small:Fseq_space_d J w Q F₀):
    M.MemberSubset F₀ F:=by
  intro t tf
  obtain ⟨n,nw,tn⟩:=(small t).mp tf
  exact (words t).mpr ⟨n,nw,tn.1,tn.2.1,fun i iw=>by
    obtain ⟨a,aq,ia⟩:=tn.2.2 i iw;exact ⟨a,sub a aq,ia⟩⟩

include Z in
theorem vp_subalphabet_tree {w Y Q F F₀ T:M.Domain}
    (sub:M.MemberSubset Q Y) (words:Fseq_space_d J w Y F) (small:Fseq_space_d J w Q F₀)
    (tree:Tree_d F T):∃ T₀,Tree_d F₀ T₀∧∀ t,M.mem t T₀↔M.mem t T∧M.mem t F₀:=by
  obtainₛ T₀,tr:=⟪t ∈ T | t ∈ F₀⟫
  have fs:=vp_subalphabet_fseq Z sub words small
  exact ⟨T₀,⟨fun t tt=>((tr t).mp tt).2,fun t tt s sf st=>(tr s).mpr
    ⟨tree.2 t ((tr t).mp tt).1 s (fs s sf) st,sf⟩⟩,tr⟩

include Z in
theorem vp_subalphabet_projection {w Ω A Y Q F F₀ T T₀ x:M.Domain}
    (sub:M.MemberSubset A Ω) (prod:M.IsCartesianProduct J Y w Ω) (p₀:M.IsCartesianProduct J Q w A)
    (words:Fseq_space_d J w Y F) (small:Fseq_space_d J w Q F₀)
    (nodes:∀ t,M.mem t T₀↔M.mem t T∧M.mem t F₀):
    Tp_projection_d J w w Q F₀ T₀ x ↔
      ∃ b,M.IsSetFunctionFromTo J b w Y ∧ Branch_d F T b ∧ M.IsLeftFunctionProjection J x b w w ∧
        ∀ n v a α,Rd_entry_d n v b→KPair_d M v a α→M.mem α A := by
  have qY:M.MemberSubset Q Y:=fun q qq=>by
    obtain ⟨a,aw,α,αA,pair⟩:=(p₀ q).mp qq
    exact (prod q).mpr ⟨a,aw,α,sub α αA,pair⟩
  have fs:=vp_subalphabet_fseq Z qY words small
  constructor
  · rintro ⟨b,bf,br,lx⟩
    have by':M.IsSetFunctionFromTo J b w Y:=⟨bf.1,bf.2.1,fun i iw=>by obtain ⟨q,qq,iq⟩:=bf.2.2 i iw;exact ⟨q,qY q qq,iq⟩⟩
    refine ⟨b,by',?_,lx,?_⟩
    · intro t tf tb
      obtain ⟨n,nw,tn⟩:=(words t).mp tf
      have ts:M.IsSetFunctionFromTo J t n Q:=⟨tn.1,tn.2.1,fun i iw=>by
        obtain ⟨q,qy,iq⟩:=tn.2.2 i iw
        obtain ⟨v,pair,pv⟩:=iq
        exact ⟨q,bf.output_mem_of_pairMember ⟨v,pair,tb v pv⟩,⟨v,pair,pv⟩⟩⟩
      have tF:=(small t).mpr ⟨n,nw,ts⟩
      exact ((nodes t).mp (br t tF tb)).1
    · intro n v a α nv pair
      obtain ⟨a',aw,α',αA,pair'⟩:=(p₀ v).mp (bf.output_mem_of_pairMember nv)
      exact (kpair_injective_l M pair pair').2.symm ▸ αA
  · rintro ⟨b,bf,br,lx,all⟩
    have bq:M.IsSetFunctionFromTo J b w Q:=⟨bf.1,bf.2.1,fun i iw=>by
      obtain ⟨v,vy,iv⟩:=bf.2.2 i iw
      obtain ⟨a,aw,α,αΩ,pair⟩:=(prod v).mp vy
      exact ⟨v,(p₀ v).mpr ⟨a,aw,α,all i v a α iv pair,pair⟩,iv⟩⟩
    exact ⟨b,bq,fun t tf tb=>(nodes t).mpr ⟨br t (fs t tf) tb,tf⟩,lx⟩

#print axioms vp_subalphabet_fseq
#print axioms vp_subalphabet_tree
#print axioms vp_subalphabet_projection
end UltimateL.HODSeat.RelativeDegree.Vopenka
