import UBDerivedIndexedTag
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_index_tag_family {w X Y d F G A B H:M.Domain}
    (hf:M.IsSetFunctionFromTo I H A B)
    (fd:M.IsSetFunctionFromTo I d X Y)(space:Fseq_space_d I w X F)
    (target:Fseq_space_d I w Y G)(old:∀α T,Rd_entry_d α T H→Tree_d G T):
    ∃family,(∀S,M.mem S family↔∃α T,Rd_entry_d α T H∧VpIndexTagged Z d F α T S)∧
      SeparatedTreeTags family∧∀S,M.mem S family→Tree_d F S:=by
  obtainₛ P,pow:=⟪𝒫(F)⟫
  obtainₛ family,law:=⟪S∈P | ∃α T,rd_entry0_sat_l(α,T,H)∧VpIndexTagged(d,F,α,T,S)⟫ using I
  have read S : M.mem S family↔∃α T,Rd_entry_d α T H∧VpIndexTagged Z d F α T S:=by
    refine (law S).trans ⟨And.right,?_⟩
    intro h
    obtain ⟨α,T,aT,tag⟩:=h
    exact ⟨(pow S).mpr (fun p ps=>((tag p).mp ps).1),⟨α,T,aT,tag⟩⟩
  refine ⟨family,read,?_,?_⟩
  · intro S sf U uf p ps pu ne
    obtain ⟨α,T,aT,tag⟩:=(read S).mp sf
    obtain ⟨β,V,bv,tag'⟩:=(read U).mp uf
    obtain rfl:=steel_tags_same_at_nonempty ((tag p).mp ps).2.1 ((tag' p).mp pu).2.1 ne
    obtain rfl:=hf.1.2 _ _ _ aT bv
    exact Z.1.eq_of_same_members S U (fun p=>(tag p).trans (tag' p).symm)
  · intro S sf
    obtain ⟨α,T,aT,tag⟩:=(read S).mp sf
    exact vp_index_tagged_tree Z fd space target (old α T aT) tag

include Z in
theorem vp_indexed_tree_union {w A Γ tags P Y X G F B H d:M.Domain}
    (hw:M.IsOmega w)
    (hf:M.IsSetFunctionFromTo I H tags B)
    (prod:M.IsCartesianProduct I P tags Γ)(alphabet:M.IsCartesianProduct I Y A P)
    (letters:M.IsCartesianProduct I X A Γ)
    (big:Fseq_space_d I w Y F)(small:Fseq_space_d I w X G)
    (drop:Tv_drop_d I Y X d)
    (old:∀α T,Rd_entry_d α T H→Tree_d G T):
    ∃U,Tree_d F U∧
      (∀p,M.mem p U↔∃α T S,Rd_entry_d α T H∧VpIndexTagged Z d F α T S∧M.mem p S)∧
      ∀x,Tp_projection_d I w A Y F U x↔∃α T,Rd_entry_d α T H∧Tp_projection_d I w A X G T x:=by
  obtain ⟨family,read,sep,trees⟩:=vp_index_tag_family Z hf drop.1 big small old
  obtain ⟨U,un,ut⟩:=tagged_tree_union_exists Z trees
  refine ⟨U,ut,?_,?_⟩
  · intro p
    exact (un p).trans ⟨fun ⟨S,sf,ps⟩=>let ⟨α,T,h,t⟩:=(read S).mp sf;⟨α,T,S,h,t,ps⟩,
      fun ⟨α,T,S,h,t,ps⟩=>⟨S,(read S).mpr ⟨α,T,h,t⟩,ps⟩⟩
  · intro x
    refine (tagged_union_projection Z hw big trees sep un).trans ⟨?_,?_⟩
    · rintro ⟨S,sf,sx⟩
      obtain ⟨α,T,aT,tag⟩:=(read S).mp sf
      exact ⟨α,T,aT,(vp_index_tagged_projection Z hw (hf.input_mem_of_pairMember aT) prod alphabet letters big small drop tag).mp sx⟩
    · rintro ⟨α,T,aT,tx⟩
      obtain ⟨S,tag⟩:=vp_index_tagged_exists Z d F α T
      exact ⟨S,(read S).mpr ⟨α,T,aT,tag⟩,(vp_index_tagged_projection Z hw (hf.input_mem_of_pairMember aT) prod alphabet letters big small drop tag).mpr tx⟩

#print axioms vp_index_tag_family
#print axioms vp_indexed_tree_union
end UltimateL.HODSeat.RelativeDegree.Vopenka
