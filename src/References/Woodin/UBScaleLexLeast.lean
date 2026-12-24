import UBScaleLexOrder
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
include Z in
theorem zip_projections {w Λ x h b : M.Domain}
    (fx : Fn0_d w w x) (fh : Fn0_d w Λ h) (zip : Td_zip_d x h b) :
    M.IsLeftFunctionProjection I x b w w ∧ M.IsRightFunctionProjection I h b w Λ := by
  constructor
  · refine ⟨fn0_function_l K fx,fun i a=>⟨?_,?_⟩⟩
    · intro ia
      obtain ⟨v,_,iv⟩ := fh.2.1 i (fx.bound_l ia).1
      obtain ⟨p,pair⟩ := I.total a v
      exact ⟨p,v,(zip i p).mpr ⟨a,v,ia,iv,pair⟩,pair⟩
    · rintro ⟨p,v,ip,pr⟩
      obtain ⟨a',v',ia,_,pr'⟩ := (zip i p).mp ip
      exact (kpair_injective_l M pr' pr).1 ▸ ia
  · refine ⟨fn0_function_l K fh,fun i v=>⟨?_,?_⟩⟩
    · intro iv
      obtain ⟨a,_,ia⟩ := fx.2.1 i (fh.bound_l iv).1
      obtain ⟨p,pair⟩ := I.total a v
      exact ⟨p,a,(zip i p).mpr ⟨a,v,ia,iv,pair⟩,pair⟩
    · rintro ⟨p,a,ip,pr⟩
      obtain ⟨a',v',_,iv,pr'⟩ := (zip i p).mp ip
      exact (kpair_injective_l M pr' pr).2 ▸ iv
include Z in
theorem leftmost_prefix_le {w Y Λ F T x b p f g n : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ) (nw : M.mem n w)
    (prod : M.IsCartesianProduct I Y w Λ)
    (lb : GhChartLeftmost Z w Y F T x b)
    (pb : GhChartBranch Z w Y F T x p)
    (rf : M.IsRightFunctionProjection I f b w Λ)
    (rg : M.IsRightFunctionProjection I g p w Λ) :
    LexPrefixLE n Λ f g := by
  have ff := fn0_of_function_l K rf.1
  have gf := fn0_of_function_l K rg.1
  have sub := (hw.isOrdinal K).transitive.memberSubset nw
  rcases lex_prefix_trichotomy Z ((hw.isOrdinal K).mem nw) oΛ sub sub ff gf with ag | lt | gt
  · exact .inl ag
  · exact .inr lt
  · obtain ⟨i,in',ag,a,aΛ,d,dΛ,ia,id,ad⟩ := gt
    have iw := sub i in'
    obtain ⟨u,l,iu,pairu⟩ := (rf.2 i d).mp id
    obtain ⟨v,l',iv,pairv⟩ := (rg.2 i a).mp ia
    have il := (lb.1.2.2.2 i l).mpr ⟨u,d,iu,pairu⟩
    have il' := (pb.2.2.2 i l').mpr ⟨v,a,iv,pairv⟩
    have eq := lb.1.2.2.1.1.2 i l' l il' il
    subst l'
    have same k (ki : M.mem k i) y (ky : Rd_entry_d k y b) : Rd_entry_d k y p := by
      obtain ⟨l,_,c,cΛ,lc⟩ := (prod y).mp (lb.1.1.output_mem_of_pairMember ky)
      have fc := (rf.2 k c).mpr ⟨y,l,ky,lc⟩
      have gc := agreement_symm Z (fun j ji=>sub j (((hw.isOrdinal K).mem nw).transitive i in' j ji)) gf ff ag k ki c cΛ fc
      obtain ⟨v,l',kv,pr⟩ := (rg.2 k c).mp gc
      have kl := (lb.1.2.2.2 k l).mpr ⟨y,c,ky,lc⟩
      have kl' := (pb.2.2.2 k l').mpr ⟨v,c,kv,pr⟩
      obtain rfl := lb.1.2.2.1.1.2 k l' l kl' kl
      exact kpair_unique_l M Z.1 pr lc ▸ kv
    exact (lb.2 i iw l u d iu pairu p pb same v a iv pairv ad).elim
#print axioms zip_projections
#print axioms leftmost_prefix_le
end UltimateL.HODSeat.UBScaleSource
