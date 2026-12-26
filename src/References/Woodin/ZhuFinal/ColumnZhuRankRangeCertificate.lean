import ColumnZhuRankRangeCapture
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 6000000

include Z ZE in
theorem zhu_rank_range_diagram {m V:E.Domain}(s:ZhuRankRange ZE j m V)
    {w NP one d a:M.Domain}
    (h:ZhuDiagramRank ZE (j.map w) (j.map NP) (j.map one) (j.map d) (j.map a)):
    ZhuDiagramRank Z w NP one d a:=by
  obtain ⟨oa,D,f,dr,fb,fr⟩:=h
  obtain ⟨D0,de⟩:=zhu_rank_range_subset ZE j s (fun i hi=>((dr i).mp hi).1)
  obtain ⟨f0,fe,fn⟩:=zhu_rank_range_fn Z ZE j s (de.symm ▸ fb.1.1)
  have en i v:Rd_entry_d i v f0↔Rd_entry_d (j.map i) (j.map v) f:=
    (image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) ZE.1 i v f0).trans (fe ▸ Iff.rfl)
  have bij:M.IsSetBijectionFromTo J f0 D0 a:=by
    refine ⟨⟨fn,?_⟩,?_⟩
    · intro i k v iv kv
      exact j.inj (fb.1.2 (j.map i) (j.map k) (j.map v) ((en i v).mp iv) ((en k v).mp kv))
    · intro v va
      obtain ⟨i,iD,iv⟩:=fb.2 (j.map v) (j.mem.mpr va)
      obtain ⟨i0,hi,rfl⟩:=(j.full D0 i).mp (de.symm ▸ iD)
      exact ⟨i0,hi,(en i0 v).mpr iv⟩
  refine ⟨(KP.kp_ord_image_l K KE j.map j.inj j.full).mpr oa,D0,f0,?_,bij,?_⟩
  · intro i
    have hm:M.mem i D0↔E.mem (j.map i) D:=by rw [←de];exact j.mem.symm
    exact hm.trans ((dr (j.map i)).trans (and_congr j.mem (zhu_diag_active_image Z ZE j ..).symm))
  · intro i k u v iu kv
    exact (zhu_diag_edge_image Z ZE j ..).trans
      ((fr (j.map i) (j.map k) (j.map u) (j.map v) ((en i u).mp iu) ((en k v).mp kv)).trans j.mem)

include Z ZE in
/-- All true witnesses of this PARTICULAR arithmetic order certificate
have type bounds in the rank window. No arbitrary formula reflection. -/
theorem zhu_rank_range_certificate {m V:E.Domain}(s:ZhuRankRange ZE j m V)
    (d:ZhuJointCertDeck M Z){a:M.Domain}{r:E.Domain}
    (hit:ZhuGlobalCertRank ZE (j.map d.w) (j.map d.NP) (j.map d.one) (j.map d.C)
      (j.map d.F) (j.map d.T) (j.map d.rmap) (j.map d.dmap) (j.map d.y) r (j.map a)):
    ∃r0,j.map r0=r∧ZhuJointCertDeck.Hit Z d r0 a:=by
  obtain ⟨u,⟨b,bf,bt,yp,rf,uf,br,bu⟩,rank⟩:=hit
  obtain ⟨b0,be,bfn⟩:=zhu_rank_range_fn Z ZE j s bf
  obtain ⟨r0,re,rfn⟩:=zhu_rank_range_fn Z ZE j s rf
  obtain ⟨u0,ue,ufn⟩:=zhu_rank_range_fn Z ZE j s uf
  have br0:Fseq_recode_d J d.rmap b0 r0:=by
    obtain ⟨q,_,qr⟩:=ZF.fseq_compose_l J Z d.frame.rFn bfn
    have qi:=image_fseq_recode_l Z ZE j.map j.inj j.full d.frame.rFn bfn qr
    have eq:j.map q=j.map r0:=qi.unique_l JE ZE.1 (be.symm ▸ re.symm ▸ br)
    exact j.inj eq ▸ qr
  have bu0:Fseq_recode_d J d.dmap b0 u0:=by
    obtain ⟨q,_,qr⟩:=ZF.fseq_compose_l J Z d.frame.dFn bfn
    have qi:=image_fseq_recode_l Z ZE j.map j.inj j.full d.frame.dFn bfn qr
    have eq:j.map q=j.map u0:=qi.unique_l JE ZE.1 (be.symm ▸ ue.symm ▸ bu)
    exact j.inj eq ▸ qr
  exact ⟨r0,re,u0,⟨b0,bfn,(vp_literal_branch_image j).mpr (be.symm ▸ bt),
    (vp_literal_left_projection_image Z ZE j).mpr (be.symm ▸ yp),rfn,ufn,br0,bu0⟩,
    zhu_rank_range_diagram Z ZE j s (ue.symm ▸ rank)⟩
#print axioms zhu_rank_range_diagram
#print axioms zhu_rank_range_certificate
end UltimateL.RouteCol
