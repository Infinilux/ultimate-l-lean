import ColumnZhuSplitCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_branch_split_witness {w Q F s A b c x y:M.Domain}
    (hw:M.IsOmega w)(fs:Fseq_space_d J w Q F)(ss:M.mem s F)
    (bf:M.IsSetFunctionFromTo J b w Q)(cf:M.IsSetFunctionFromTo J c w Q)
    (bt:Branch_d F A b)(ct:Branch_d F A c)(sb:M.MemberSubset s b)(sc:M.MemberSubset s c)
    (xp:M.IsLeftFunctionProjection J x b w w)(yp:M.IsLeftFunctionProjection J y c w w)
    (ne:x≠y):∃u,M.mem u A∧∃v,M.mem v A∧ZhuGrowSplit s u v:=by
  obtain ⟨i,a,d,iw,ia,id,ad⟩:=ds_differ_l J Z.1 xp.1 yp.1 ne
  obtain ⟨n,nw,sf⟩:=(fs s).mp ss
  obtain ⟨k,kw,ik,nk⟩:∃k,M.mem k w∧M.mem i k∧M.mem n k:=by
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem nw) with eq|lt|gt
    · subst n
      obtain ⟨k,sk,kw⟩:=hw.1.2 i iw
      exact ⟨k,kw,sk.predecessor_mem,sk.predecessor_mem⟩
    · obtain ⟨k,sk,kw⟩:=hw.1.2 n nw
      exact ⟨k,kw,(sk i).mpr (.inl lt),sk.predecessor_mem⟩
    · obtain ⟨k,sk,kw⟩:=hw.1.2 i iw
      exact ⟨k,kw,sk.predecessor_mem,(sk n).mpr (.inl gt)⟩
  obtain ⟨u,uf,ur,_⟩:=ds_prefix_l J Z hw bf kw
  obtain ⟨v,vf,vr,_⟩:=ds_prefix_l J Z hw cf kw
  have ub: M.MemberSubset u b:=(ds_restrict_iff_l J uf bf.1).mp ur
  have vc: M.MemberSubset v c:=(ds_restrict_iff_l J vf cf.1).mp vr
  have su:=zhu_word_prefix Z sf uf bf.1 sb ub (((hw.isOrdinal K).mem kw).transitive.memberSubset nk)
  have sv:=zhu_word_prefix Z sf vf cf.1 sc vc (((hw.isOrdinal K).mem kw).transitive.memberSubset nk)
  have dis :ZhuRealDisagree u v:=by
    obtain ⟨a',e,ia',pa⟩:=(xp.2 i a).mp ia
    obtain ⟨d',f,id',pd⟩:=(yp.2 i d).mp id
    exact ⟨i,a',d',a,d,e,f,(ur.2 i a').mpr ⟨ik,ia'⟩,(vr.2 i d').mpr ⟨ik,id'⟩,
      pa,pd,fun eq=>ad (Z.1.eq_of_same_members _ _ eq)⟩
  refine ⟨u,bt u ((fs u).mpr ⟨k,kw,uf⟩) ub,v,ct v ((fs v).mpr ⟨k,kw,vf⟩) vc,
    su,sv,?_,?_,dis⟩
  · intro eq
    have nu: s=u:=Z.1.eq_of_same_members _ _ eq
    have kn: k=n:=uf.2.1.eq Z.1 (nu▸sf.2.1)
    exact KP.mem_irrefl_d K n (kn▸nk)
  · intro eq
    have nv: s=v:=Z.1.eq_of_same_members _ _ eq
    have kn: k=n:=vf.2.1.eq Z.1 (nv▸sf.2.1)
    exact KP.mem_irrefl_d K n (kn▸nk)

#print axioms zhu_branch_split_witness
end UltimateL.RouteCol
