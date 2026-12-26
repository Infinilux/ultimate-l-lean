import ColumnZhuCertSectionMaps
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

set_predicate ZhuCertSectionNode / zhuCertSectionNode_m (l r T y q) in M using Z,J,Z.1 :=
  ⟪∃a∈T,∃s,Fseq_recode_d(r,a,q)∧Fseq_recode_d(l,a,s)∧s⊆y⟫

include Z in
theorem zhu_cert_section_cut {w Q C l r n m a b t:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (af:M.IsSetFunctionFromTo J a m C)(bf:M.IsSetFunctionFromTo J b m Q)
    (tf:M.IsSetFunctionFromTo J t n Q)(tb:M.MemberSubset t b)(ab:Fseq_recode_d J r a b):
    ∃a',M.IsSetFunctionFromTo J a' n C∧M.MemberSubset a' a∧Fseq_recode_d J r a' t:=by
  have nm:M.MemberSubset n m:=by
    intro i in'
    obtain ⟨v,vQ,iv⟩:=tf.2.2 i in'
    exact bf.input_mem_of_pairMember (zhu_entry_mono tb iv)
  obtainₛ a',ar:=⟪a ↾ n⟫ using J
  have af':=ar.isSetFunctionFromTo af nm
  have sub:M.MemberSubset a' a:=(ds_restrict_iff_l J af' af.1).mp ar
  obtain ⟨b',bf',ab'⟩:=ZF.fseq_compose_l J Z maps.rFn af'
  have bb:=ab'.mono_l J ab sub
  have eq:b'=t:=Z.1.eq_of_same_members _ _ (fun p=>⟨
    zhu_word_prefix Z bf' tf bf.1 bb tb (fun _=>id) p,
    zhu_word_prefix Z tf bf' bf.1 tb bb (fun _=>id) p⟩)
  exact ⟨a',af',sub,eq▸ab'⟩

include Z in
theorem zhu_cert_section_tree {w Q C l r F W T y:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Q W)(tree:Tree_d F T):
    ∃T',Tree_d W T'∧∀q,M.mem q T'↔M.mem q W∧ZhuCertSectionNode Z l r T y q:=by
  obtainₛ T',tr:=⟪q∈W | ZhuCertSectionNode(l,r,T,y,q)⟫ using J
  refine ⟨T',⟨fun q qt=>((tr q).mp qt).1,?_⟩,tr⟩
  intro b bt t tw tb
  obtain ⟨bw,a,aT,s,ab,as',sy⟩:=(tr b).mp bt
  obtain ⟨m,mw,af⟩:=(fs a).mp (tree.1 a aT)
  obtain ⟨n,nw,tf⟩:=(ws t).mp tw
  have bf:=ab.function_l J Z maps.rFn af
  obtain ⟨a',af',aa',a't⟩:=zhu_cert_section_cut Z maps af bf tf tb ab
  obtain ⟨s',sf',a's⟩:=ZF.fseq_compose_l J Z maps.lFn af'
  have ss:=a's.mono_l J as' aa'
  exact (tr t).mpr ⟨tw,a',tree.2 a aT a' ((fs a').mpr ⟨n,nw,af'⟩) aa',s',a't,a's,fun q h=>sy q (ss q h)⟩

include Z in
theorem zhu_cert_section_branch_back {w Q C l r F W T T' y a b:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Q W)(_tree:Tree_d F T)
    (tr:∀q,M.mem q T'↔M.mem q W∧ZhuCertSectionNode Z l r T y q)
    (af:M.IsSetFunctionFromTo J a w C)(ay:Fseq_recode_d J l a y)(ab:Fseq_recode_d J r a b)
    (aT:Branch_d F T a):Branch_d W T' b:=by
  intro t tw tb
  obtain ⟨n,nw,tf⟩:=(ws t).mp tw
  have bf:=ab.function_l J Z maps.rFn af
  obtain ⟨a',af',aa,a't⟩:=zhu_cert_section_cut Z maps af bf tf tb ab
  obtain ⟨s',sf',a's⟩:=ZF.fseq_compose_l J Z maps.lFn af'
  exact (tr t).mpr ⟨tw,a',aT a' ((fs a').mpr ⟨n,nw,af'⟩) aa,s',a't,a's,a's.mono_l J ay aa⟩

include Z in
theorem zhu_cert_section_branch_forward {w Q C l r F W T T' y a b:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Q W)(tree:Tree_d F T)
    (tr:∀q,M.mem q T'↔M.mem q W∧ZhuCertSectionNode Z l r T y q)
    (af:M.IsSetFunctionFromTo J a w C)(ay:Fseq_recode_d J l a y)(ab:Fseq_recode_d J r a b)
    (bt:Branch_d W T' b):Branch_d F T a:=by
  intro t tf ta
  obtain ⟨n,nw,tf'⟩:=(fs t).mp tf
  obtain ⟨q,qf,tq⟩:=ZF.fseq_compose_l J Z maps.rFn tf'
  obtain ⟨s,sf,ts⟩:=ZF.fseq_compose_l J Z maps.lFn tf'
  have qb:=tq.mono_l J ab ta
  have sy:=ts.mono_l J ay ta
  have qt:=bt q ((ws q).mpr ⟨n,nw,qf⟩) qb
  obtain ⟨_,v,vT,u,vq,vu,uy⟩:=(tr q).mp qt
  obtain ⟨m,mw,vf⟩:=(fs v).mp (tree.1 v vT)
  have qf':=vq.function_l J Z maps.rFn vf
  have same:n=m:=qf.2.1.eq Z.1 qf'.2.1
  subst m
  have uf:=vu.function_l J Z maps.lFn vf
  have yf:=ay.function_l J Z maps.lFn af
  have eq:u=s:=Z.1.eq_of_same_members _ _ (fun p=>⟨
    zhu_word_prefix Z uf sf yf.1 uy sy (fun _=>id) p,
    zhu_word_prefix Z sf uf yf.1 sy uy (fun _=>id) p⟩)
  subst u
  exact (zhu_cert_section_recode_unique Z maps tf' vf ts vu tq vq).symm▸vT

#print axioms zhu_cert_section_tree
#print axioms zhu_cert_section_branch_back
#print axioms zhu_cert_section_branch_forward
end UltimateL.RouteCol
