import ColumnZhuNestedEncode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
/-- The left projection of the ordinary recoded branch is exactly
the pointwise NP packing of all three literal certificate tracks. -/
theorem zhu_nested_track_read {w Λ P Q C cr cd Y NP e b q y r d s t:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (enc:∀v u,Rd_entry_d v u e↔M.mem v C∧ZhuNestedEncode Z NP v u)
    (_bf:M.IsSetFunctionFromTo J b w C)(qf:M.IsSetFunctionFromTo J q w Y)
    (rec:Fseq_recode_d J e b q)
    (yp:M.IsLeftFunctionProjection J y b w w)
    (rr:Fseq_recode_d J cr b r)(dr:Fseq_recode_d J cd b d)
    (inner:Rp_d J NP r d s)(outer:Rp_d J NP y s t)(tf:M.IsSetFunctionFromTo J t w w):
    M.IsLeftFunctionProjection J t q w w:=by
  have digit i u v (iu:Rd_entry_d i u b)(uv:Rd_entry_d u v e):
      ∃ k l,KPair_d M v k l∧Rd_entry_d i k t:=by
    obtain ⟨uc,a,b,c,l,q,p,k,j,uq,qp,pl,bc,aj,vl⟩:=(enc u v).mp uv
    have ia:Rd_entry_d i a y:=(yp.2 i a).mpr ⟨u,q,iu,uq⟩
    have ub:Rd_entry_d u b cr:=(cf.rRead u b).mpr ⟨uc,a,q,p,uq,qp⟩
    have uc':Rd_entry_d u c cd:=(cf.dRead u c).mpr ⟨uc,a,q,b,p,l,uq,qp,pl⟩
    have ib:Rd_entry_d i b r:=(rr.2 i b).mpr ⟨u,iu,ub⟩
    have ic:Rd_entry_d i c d:=(dr.2 i c).mpr ⟨u,iu,uc'⟩
    have ij:Rd_entry_d i j s:=(inner.2 i j).mpr ⟨b,c,ib,ic,bc⟩
    exact ⟨k,l,vl,(outer.2 i k).mpr ⟨a,j,ia,ij,aj⟩⟩
  refine ⟨tf,fun i k=>⟨?_,?_⟩⟩
  · intro ik
    obtain ⟨v,_,iv⟩:=qf.2.2 i (tf.input_mem_of_pairMember ik)
    obtain ⟨u,iu,uv⟩:=(rec.2 i v).mp iv
    obtain ⟨k',l,vl,ik'⟩:=digit i u v iu uv
    exact ⟨v,l,iv,tf.1.2 i k' k ik' ik▸vl⟩
  · rintro ⟨v,l,iv,vl⟩
    obtain ⟨u,iu,uv⟩:=(rec.2 i v).mp iv
    obtain ⟨k',l',vl',ik'⟩:=digit i u v iu uv
    exact (kpair_injective_l M vl' vl).1▸ik'

#print axioms zhu_nested_track_read
end UltimateL.RouteCol
