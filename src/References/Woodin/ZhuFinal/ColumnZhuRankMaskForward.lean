import ColumnZhuRankMaskTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem zhu_omega_pair_upper {w i j:M.Domain}(hw:M.IsOmega w)(iw:M.mem i w)(jw:M.mem j w):
    ∃n,M.mem n w∧M.mem i n∧M.mem j n:=by
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem jw) with eq|ij|ji
  · subst j
    obtain ⟨n,sn,nw⟩:=hw.1.2 i iw
    exact ⟨n,nw,sn.predecessor_mem,sn.predecessor_mem⟩
  · obtain ⟨n,sn,nw⟩:=hw.1.2 j jw
    exact ⟨n,nw,(sn i).mpr (.inl ij),sn.predecessor_mem⟩
  · obtain ⟨n,sn,nw⟩:=hw.1.2 i iw
    exact ⟨n,nw,sn.predecessor_mem,(sn j).mpr (.inl ji)⟩

include Z in
theorem zhu_subfunction_entry {n m X p q i v:M.Domain}
    (pf:M.IsSetFunctionFromTo J p n X)(qf:M.IsSetFunctionFromTo J q m X)
    (sub:M.MemberSubset p q)(in':M.mem i n)(iv:Rd_entry_d i v q):
    Rd_entry_d i v p:=by
  obtain ⟨u,_,⟨r,ru,rp⟩⟩:=pf.2.2 i in'
  have same:=qf.1.2 i u v ⟨r,ru,sub r rp⟩ iv
  exact ⟨r,same▸ru,rp⟩

include Z in
theorem zhu_rank_mask_prefix {w Λ P Q β A Y drop hmap dmap NP one W T U b q d h n:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (hw:M.IsOmega w)(ws:Fseq_space_d J w Y W)
    (ur:∀v,M.mem v U↔M.mem v W∧ZhuMaskNode Z NP one drop hmap dmap T v)
    (bf:M.IsSetFunctionFromTo J b w Y)(bt:Branch_d W U b)
    (bq:Fseq_recode_d J drop b q)(qd:Fseq_recode_d J dmap q d)(bh:Fseq_recode_d J hmap b h)
    (nw:M.mem n w):
    ∃p d' h',M.mem p T∧M.IsSetFunctionFromTo J p n Q∧
      M.IsSetFunctionFromTo J d' n w∧M.IsSetFunctionFromTo J h' n β∧
      M.MemberSubset p q∧M.MemberSubset d' d∧M.MemberSubset h' h∧ZhuDiagramGuard Z NP one d' h':=by
  obtain ⟨v,vf,vr,_⟩:=ds_prefix_l J Z hw bf nw
  have vb: M.MemberSubset v b:=(ds_restrict_iff_l J vf bf.1).mp vr
  have vu:=bt v ((ws v).mpr ⟨n,nw,vf⟩) vb
  obtain ⟨_,p,pt,d',h',vp,pd,vh,guard⟩:=(ur v).mp vu
  have pf:=vp.function_l J Z frame.dropFn vf
  exact ⟨p,d',h',pt,pf,pd.function_l J Z frame.diagFn pf,vh.function_l J Z frame.rankFn vf,
    vp.mono_l J bq vb,pd.mono_l J qd (vp.mono_l J bq vb),vh.mono_l J bh vb,guard⟩

include Z in
theorem zhu_rank_mask_branch_forward {w Λ P Q β A Y drop hmap dmap NP one F W T U b:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (hw:M.IsOmega w)(_np:Npair_d J w NP)(fs:Fseq_space_d J w Q F)(ws:Fseq_space_d J w Y W)
    (ur:∀v,M.mem v U↔M.mem v W∧ZhuMaskNode Z NP one drop hmap dmap T v)
    (bf:M.IsSetFunctionFromTo J b w Y)(bt:Branch_d W U b):
    ∃q d h,M.IsSetFunctionFromTo J q w Q∧M.IsSetFunctionFromTo J d w w∧M.IsSetFunctionFromTo J h w β∧
      Branch_d F T q∧Fseq_recode_d J drop b q∧Fseq_recode_d J dmap q d∧
      Fseq_recode_d J hmap b h∧ZhuDiagramGuard Z NP one d h:=by
  obtain ⟨q,qf,bq⟩:=ZF.fseq_compose_l J Z frame.dropFn bf
  obtain ⟨d,df,qd⟩:=ZF.fseq_compose_l J Z frame.diagFn qf
  obtain ⟨h,hf,bh⟩:=ZF.fseq_compose_l J Z frame.rankFn bf
  have pref n nw:=zhu_rank_mask_prefix Z frame hw ws ur bf bt bq qd bh (n:=n) nw
  refine ⟨q,d,h,qf,df,hf,?_,bq,qd,bh,?_⟩
  · intro p pf pq
    obtain ⟨n,nw,pfn⟩:=(fs p).mp pf
    obtain ⟨p',d',h',pt,pf',df',hf',subp,subd,subh,guard⟩:=pref n nw
    have same:p=p':=Z.1.eq_of_same_members _ _ (fun x=>⟨
      zhu_word_prefix Z pfn pf' qf.1 pq subp (fun _=>id) x,
      zhu_word_prefix Z pf' pfn qf.1 subp pq (fun _=>id) x⟩)
    exact same.symm▸pt
  · intro i j u v k c ai aj iu jv ij kc
    obtain ⟨l,il,lone⟩:=ai
    obtain ⟨m,jm,mone⟩:=aj
    have iw:=hf.input_mem_of_pairMember iu
    have jw:=hf.input_mem_of_pairMember jv
    have lw:=df.input_mem_of_pairMember lone
    have mw:=df.input_mem_of_pairMember mone
    have kw:=df.input_mem_of_pairMember kc
    obtain ⟨n₁,n₁w,in₁,jn₁⟩:=zhu_omega_pair_upper Z hw iw jw
    obtain ⟨n₂,n₂w,ln₂,mn₂⟩:=zhu_omega_pair_upper Z hw lw mw
    obtain ⟨n₃,n₃w,n₁n₃,n₂n₃⟩:=zhu_omega_pair_upper Z hw n₁w n₂w
    obtain ⟨n,nw,n₃n,kn⟩:=zhu_omega_pair_upper Z hw n₃w kw
    have on:= (hw.isOrdinal K).mem nw
    have step₁:=on.transitive n₃ n₃n n₁ n₁n₃
    have step₂:=on.transitive n₃ n₃n n₂ n₂n₃
    obtain ⟨p,d',h',pt,pf',df',hf',subp,subd,subh,guard⟩:=pref n nw
    exact guard i j u v k c
      ⟨l,il,zhu_subfunction_entry Z df' df subd (on.transitive n₂ step₂ l ln₂) lone⟩
      ⟨m,jm,zhu_subfunction_entry Z df' df subd (on.transitive n₂ step₂ m mn₂) mone⟩
      (zhu_subfunction_entry Z hf' hf subh (on.transitive n₁ step₁ i in₁) iu)
      (zhu_subfunction_entry Z hf' hf subh (on.transitive n₁ step₁ j jn₁) jv)
      ij (zhu_subfunction_entry Z df' df subd kn kc)

#print axioms zhu_rank_mask_prefix
#print axioms zhu_rank_mask_branch_forward
end UltimateL.RouteCol
