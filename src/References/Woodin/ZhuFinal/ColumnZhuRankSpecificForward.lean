import ColumnZhuMaskOrdinalRecode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

include Z ZE in
/-- Exact rank-specific forward p12 receiver for a genuine WF full
target. Both BAD exclusions are needed: one gives countability of
the bounded real projection; the other recovers the same rank from
the lower certificate, whose ordinal witness branch may differ.
The outer ordinal counting is an actual set function, not host
countability or an assumed covering of generic branch ranges. -/
theorem zhu_rank_specific_forward
    {w Λ P Q β A Y drop hmap dmap NP one o F T a₀:M.Domain}
    {R γ H r:E.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (hw:M.IsOmega w)(np:Npair_d J w NP)(ol:M.IsOrdinal Λ)
    (ob:M.IsOrdinal β)(oβ:M.mem o β)(aβ:M.MemberSubset a₀ β)
    (fs:Fseq_space_d J w Q F)(tree:Tree_d F T)
    (real:Baire_d JE (e.map w) R)(dc:Dc_d JE (e.map w))
    (oγ:E.IsOrdinal γ)(βγ:E.mem (e.map β) γ)
    (hf:E.IsSetFunctionFromTo JE H (e.map w) γ)
    (ho:E.IsSetSurjectiveOnto JE H (e.map w) γ)
    (badEq:∀r s a,ZhuCertRank ZE (e.map w) (e.map NP) (e.map one) (e.map Q) (e.map F) (e.map T) (e.map dmap) r a→
      ZhuCertRank ZE (e.map w) (e.map NP) (e.map one) (e.map Q) (e.map F) (e.map T) (e.map dmap) s a→r=s)
    (badStrict:∀r a b,ZhuCertRank ZE (e.map w) (e.map NP) (e.map one) (e.map Q) (e.map F) (e.map T) (e.map dmap) r a→
      ZhuCertRank ZE (e.map w) (e.map NP) (e.map one) (e.map Q) (e.map F) (e.map T) (e.map dmap) r b→a=b)
    (hit:ZhuCertRank ZE (e.map w) (e.map NP) (e.map one) (e.map Q) (e.map F) (e.map T) (e.map dmap) r (e.map a₀)):
    ∃y,e.map y=r∧ZhuCertRank Z w NP one Q F T dmap y a₀:=by
  obtain ⟨W,ws⟩:=ZF.fseq_space_exists_l J Z hw Y
  obtain ⟨U,ut,ur⟩:=zhu_rank_mask_tree Z frame (NP:=NP) (one:=one) fs ws tree
  obtain ⟨κ,f,Q',F',V,g,ok,qp',fs',vt,ci,vr,read⟩:=zhu_mask_ordinal_recode Z frame hw ol ob ws ut
  have he:=real.1
  have npE:=zhu_npair_image Z ZE e np
  have obE: E.IsOrdinal (e.map β):=(KP.kp_ord_image_l K KE e.map e.inj e.full).mp ob
  have fsE:=image_fseq_l Z ZE e.map e.inj e.full hw he fs
  have wsE:=image_fseq_l Z ZE e.map e.inj e.full hw he ws
  have frameE:=zhu_rank_track_frame_image Z ZE e frame
  have urE:=zhu_rank_mask_read_image Z ZE e frame ws ur
  have maskE x: (Tp_projection_d JE (e.map w) (e.map w) (e.map Y) (e.map W) (e.map U) x)↔
    (∃a,E.MemberSubset a (e.map β)∧
      ZhuCertRank ZE (e.map w) (e.map NP) (e.map one) (e.map Q) (e.map F) (e.map T) (e.map dmap) x a):=
    zhu_rank_mask_projection ZE frameE he npE obE (e.mem.mpr oβ) fsE wsE urE (r:=x)
  have recE x:=recode_projection_image Z ZE e hw ci ws fs' ut vr x
  obtain ⟨El,ef,er⟩:=zhu_rank_fiber_enumeration ZE real (zhu_rank_fiber_real ZE real hit) hf ho badEq
  have cover b x (bf:E.IsSetFunctionFromTo JE b (e.map w) (e.map Q'))
      (bt:Branch_d (e.map F') (e.map V) b)(xp:E.IsLeftFunctionProjection JE x b (e.map w) (e.map w)):
      ∃i,Rd_entry_d i x El:=by
    obtain ⟨a,aβ,cert⟩:=(maskE x).mp ((recE x).mp ⟨b,bf,bt,xp⟩)
    have oa:E.IsOrdinal a:=by obtain ⟨d,cert,rank⟩:=cert; exact rank.1
    have aγ:E.mem a γ:=ordinal_down_l KE oa oγ aβ βγ
    exact er x a aγ cert
  have projV:Tp_projection_d JE (e.map w) (e.map w) (e.map Q') (e.map F') (e.map V) r:=
    (recE r).mpr ((maskE r).mpr ⟨e.map a₀,(image_subset_iff_l e.map e.inj e.full).mpr aβ,hit⟩)
  obtain ⟨b,bf,bt,rp⟩:=projV
  obtain ⟨y,c,eq,cf,ct,yp⟩:=zhu_counted_projection_down Z ZE e hw ok qp' fs' vt real dc ef cover bf bt rp
  obtain ⟨a,ab,cert⟩:=(zhu_rank_mask_projection Z frame hw np ob oβ fs ws ur).mp
    ((read y).mp ⟨c,cf,ct,yp⟩)
  have certE:=zhu_cert_rank_image Z ZE e frame.diagFn cert
  have same:e.map a=e.map a₀:=badStrict r (e.map a) (e.map a₀) (eq▸certE) hit
  exact ⟨y,eq,e.inj same▸cert⟩

#print axioms zhu_rank_specific_forward
end UltimateL.RouteCol
