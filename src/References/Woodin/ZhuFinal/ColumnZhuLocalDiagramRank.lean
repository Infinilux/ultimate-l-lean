import ColumnZhuLocalTwoBranch
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {N M:Structure.{0}}(W:N.Models ZF)(Z:M.Models ZF)(e:FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'
set_option maxHeartbeats 5000000

include W Z in
/-- A particular actual arithmetic diagram in the lower model is a
true wellorder if the outer certificate has a genuine ordinal rank.
The lower collapse is re-created, without assuming its bijection old. -/
theorem zhu_local_diagram_rank {w NP one d:N.Domain}{a:M.Domain}
    (rank:ZhuDiagramRank Z (e.map w) (e.map NP) (e.map one) (e.map d) a):
    ∃b,ZhuDiagramRank W w NP one d b∧e.map b=a:=by
  obtain ⟨oa,E,F,er,fb,fr⟩:=rank
  obtainₛ D,dr:=⟪i∈w | ZhuDiagActive(NP,one,d,i)⟫
  obtainₛ L,lr,read:=⟪i,j∈D | ZhuDiagEdge(NP,one,d,i,j)⟫ using I
  have Dread:ZhuDiagCarrier W w NP one d D:=dr
  have ee:E=e.map D:=by
    apply Z.1.eq_of_same_members
    intro i
    constructor
    · intro ie
      obtain ⟨iw,ia⟩:=(er i).mp ie
      obtain ⟨i₀,iw₀,rfl⟩:=(e.full w i).mp iw
      exact e.mem.mpr ((dr i₀).mpr ⟨iw₀,(zhu_diag_active_image W Z e ..).mpr ia⟩)
    · intro id
      obtain ⟨i₀,id₀,rfl⟩:=(e.full D i).mp id
      obtain ⟨iw,ia⟩:=(dr i₀).mp id₀
      exact (er _).mpr ⟨e.mem.mpr iw,(zhu_diag_active_image W Z e ..).mp ia⟩
  subst E
  have lookup i (id:N.mem i D):∃v,M.mem v a∧Rd_entry_d (e.map i) v F:=fb.1.1.2.2 _ (e.mem.mpr id)
  have cmp {i j:N.Domain} {u v:M.Domain}(id:N.mem i D)(jd:N.mem j D)
      (iu:Rd_entry_d (e.map i) u F)(jv:Rd_entry_d (e.map j) v F):
      Rd_entry_d i j L↔M.mem u v:=
    (read i j).trans ((and_iff_right id).trans ((and_iff_right jd).trans
      ((zhu_diag_edge_image W Z e ..).trans (fr _ _ _ _ iu jv))))
  have lin:N.IsSetCodedLinearOrder I L D:=by
    refine ⟨lr.1,⟨?_,?_⟩,?_⟩
    · intro i id edge
      obtain ⟨u,ua,iu⟩:=lookup i id
      exact KP.mem_irrefl_d K' u ((cmp id id iu iu).mp edge)
    · intro i id j jd k kd ij jk
      obtain ⟨u,ua,iu⟩:=lookup i id
      obtain ⟨v,va,jv⟩:=lookup j jd
      obtain ⟨t,ta,kt⟩:=lookup k kd
      exact (cmp id kd iu kt).mpr ((oa.mem ta).transitive v ((cmp jd kd jv kt).mp jk)
        u ((cmp id jd iu jv).mp ij))
    · intro i id j jd
      obtain ⟨u,ua,iu⟩:=lookup i id
      obtain ⟨v,va,jv⟩:=lookup j jd
      rcases KP.ordinal_trichotomy_l K' (oa.mem ua) (oa.mem va) with eq|uv|vu
      · have ei:=e.inj (fb.1.2 _ _ _ iu (eq.symm▸jv))
        exact .inl (fun t=>by rw [ei])
      · exact .inr (.inl ((cmp id jd iu jv).mpr uv))
      · exact .inr (.inr ((cmp jd id jv iu).mpr vu))
  have wo:N.IsSetCodedWellOrder I L D:=by
    refine ⟨lin,?_⟩
    rintro B bs ⟨i,ib⟩
    obtain ⟨u,ua,iu⟩:=lookup i (bs i ib)
    let B' := e.map B
    obtainₛ V,vr:=⟪v∈a |∃j∈B',rd_entry0_sat_l(j,v,F)⟫ using J
    have uv:M.mem u V:=(vr u).mpr ⟨ua,e.map i,e.mem.mpr ib,iu⟩
    obtain ⟨v,vv,min⟩:=oa.wellOrder.least V (fun x xv=>((vr x).mp xv).1) ⟨u,uv⟩
    obtain ⟨_,j,jb,jv⟩:=(vr v).mp vv
    obtain ⟨j₀,jb₀,rfl⟩:=(e.full B j).mp jb
    refine ⟨j₀,jb₀,?_⟩
    intro k kb
    obtain ⟨t,ta,kt⟩:=lookup k (bs k kb)
    have tv:M.mem t V:=(vr t).mpr ⟨ta,e.map k,e.mem.mpr kb,kt⟩
    rcases min t tv with eq|vt
    · have eSame:=Z.1.eq_of_same_members _ _ eq
      have same:=e.inj (fb.1.2 _ _ _ jv (eSame.symm▸kt))
      exact .inl (fun x=>by rw [same])
    · exact .inr ((cmp (bs j₀ jb₀) (bs k kb) jv kt).mpr vt)
  obtain ⟨b,bt,_⟩:=ZF.wellOrderType_existsUnique W I wo
  have ob:=bt.isOrdinal W I wo
  obtain ⟨G,g,ran⟩:=bt
  have gb:N.IsSetBijectionFromTo I G D b:=by
    refine ⟨⟨⟨g.1,g.2.1,?_⟩,g.isSetInjective W I wo⟩,?_⟩
    · intro i id
      obtain ⟨v,iv⟩:=(g.2.1 i).mp id
      exact ⟨v,(ran v).mpr ⟨i,iv⟩,iv⟩
    · intro v vb
      obtain ⟨i,iv⟩:=(ran v).mp vb
      exact ⟨i,(g.2.1 i).mpr ⟨v,iv⟩,iv⟩
  have out:ZhuDiagramRank W w NP one d b:=by
    refine ⟨ob,D,G,dr,gb,?_⟩
    intro i j u v iu jv
    have id:=gb.1.1.input_mem_of_pairMember iu
    have jd:=gb.1.1.input_mem_of_pairMember jv
    refine ((read i j).trans ((and_iff_right id).trans (and_iff_right jd))).symm.trans ⟨?_,?_⟩
    · intro ij
      exact (g.2.2.2 j jd v jv u).mpr ⟨i,id,ij,iu⟩
    · intro uv
      obtain ⟨t,td,tj,tu⟩:=(g.2.2.2 j jd v jv u).mp uv
      exact gb.1.2 t i u tu iu▸tj
  exact ⟨b,out,zhu_diagram_rank_unique Z (zhu_diagram_rank_image W Z e out) ⟨oa,e.map D,F,er,fb,fr⟩⟩

include W Z in
theorem zhu_local_cert_coverage {w NP one Λ P Q C F T cr cd y r:N.Domain}
    (hw:N.IsOmega w)(dc:Dc_d I w)(frame:ZhuGlobalCertFrame W w Λ P Q C cr cd)
    (fs:Fseq_space_d I w C F)(tree:Tree_d F T)
    (yf:N.IsSetFunctionFromTo I y w w)(rf:N.IsSetFunctionFromTo I r w w)
    (cover:∃d,ZhuGlobalCertAt Z (e.map w) (e.map C) (e.map F) (e.map T) (e.map cr) (e.map cd) (e.map y) (e.map r) d)
    (good:∀d,ZhuGlobalCertAt Z (e.map w) (e.map C) (e.map F) (e.map T) (e.map cr) (e.map cd) (e.map y) (e.map r) d→
      ∃a,ZhuDiagramRank Z (e.map w) (e.map NP) (e.map one) d a):
    ∃a,ZhuGlobalCertRank W w NP one C F T cr cd y r a:=by
  obtain ⟨d,hit⟩:=cover
  obtain ⟨d₀,hit₀⟩:=zhu_two_track_branch_down W Z e hw dc frame fs tree yf rf hit
  obtain ⟨a,rank⟩:=good _ (zhu_global_cert_at_image W Z e frame hit₀)
  obtain ⟨b,bh,_⟩:=zhu_local_diagram_rank W Z e rank
  exact ⟨b,d₀,hit₀,bh⟩

#print axioms zhu_local_diagram_rank
#print axioms zhu_local_cert_coverage
end UltimateL.RouteCol
