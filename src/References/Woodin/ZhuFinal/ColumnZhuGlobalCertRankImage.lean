import ColumnZhuGlobalCertEmbedImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4000000

include Z ZE in
theorem zhu_global_cert_rank_image {w NP one Λ P Q C F T cr cd y r a:M.Domain}
    (frame:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (cert:ZhuGlobalCertRank Z w NP one C F T cr cd y r a):
    ZhuGlobalCertRank ZE (e.map w) (e.map NP) (e.map one) (e.map C) (e.map F)
      (e.map T) (e.map cr) (e.map cd) (e.map y) (e.map r) (e.map a):=by
  obtain ⟨d,cert,rank⟩:=cert
  obtain ⟨b,bf,bt,yp,rf,df,br,bd⟩:=cert
  exact ⟨e.map d,⟨e.map b,image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full bf,
    (vp_literal_branch_image e).mp bt,(vp_literal_left_projection_image Z ZE e).mp yp,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full rf,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full df,
    image_fseq_recode_l Z ZE e.map e.inj e.full frame.rFn bf br,
    image_fseq_recode_l Z ZE e.map e.inj e.full frame.dFn bf bd⟩,zhu_diagram_rank_image Z ZE e rank⟩

variable {N:Structure.{0}}(W:N.Models ZF)(j:FullMap N E)
local_alias "KN" => ZF.modelsKP W
local_alias "JN" => kp_pair_l KN

include W ZE in
theorem zhu_global_counted_rank_forward {w Λ P Q C cr cd F T NP one a₀ y:N.Domain}{R r z:E.Domain}
    (cf:ZhuGlobalCertFrame W w Λ P Q C cr cd)
    (hw:N.IsOmega w)(np:Npair_d JN w NP)(ol:N.IsOrdinal Λ)
    (fs:Fseq_space_d JN w C F)(tree:Tree_d F T)(yf:N.IsSetFunctionFromTo JN y w w)
    (real:Baire_d JE (j.map w) R)(dc:Dc_d JE (j.map w))
    (small:E.CardinalLessOrEqual JE (j.map a₀) (j.map w))
    (zw:E.mem z (j.map w))(ne:z≠j.map one)
    (eqPack:ZhuBadRankPack ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C) (j.map NP)
      (j.map one) (j.map one) (j.map F) (j.map T))
    (strictPack:ZhuBadRankPack ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C) (j.map NP)
      (j.map one) z (j.map F) (j.map T))
    (hit:ZhuGlobalCertRank ZE (j.map w) (j.map NP) (j.map one) (j.map C) (j.map F)
      (j.map T) (j.map cr) (j.map cd) (j.map y) r (j.map a₀)):
    ∃s,j.map s=r∧ZhuGlobalCertRank W w NP one C F T cr cd y s a₀:=by
  have oE:E.IsOrdinal (j.map a₀):=by obtain ⟨_,_,ra⟩:=hit;exact ra.1
  have oa:N.IsOrdinal a₀:=(KP.kp_ord_image_l KN KE j.map j.inj j.full).mpr oE
  obtain ⟨β,γ,H,ob,oβ,aβ,oγ,βγ,hf,ho⟩:=zhu_counted_rank_bound W ZE j real.1 oa small
  exact zhu_global_rank_forward W ZE j cf hw np ol ob oβ aβ fs tree yf real dc oγ βγ hf ho zw ne eqPack strictPack hit

#print axioms zhu_global_cert_rank_image
#print axioms zhu_global_counted_rank_forward
end UltimateL.RouteCol
