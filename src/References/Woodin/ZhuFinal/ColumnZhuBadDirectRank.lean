import ColumnZhuBadOrdinalTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
/-- Rank the literal product-alphabet BAD tree directly. Its letters
are wellorderable finite products of ordinals; no extra recoding map
or external countable covering hypothesis is needed. -/
theorem zhu_bad_direct_rank {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap W B:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (hw:M.IsOmega w)(ol:M.IsOrdinal Λ)(ws:Fseq_space_d J w Y W)(tree:Tree_d W B)
    (no:∀b,M.IsSetFunctionFromTo J b w Y→¬Branch_d W B b):
    ∃α k,Cg_rank_d w Y B α k:=by
  obtain ⟨κ,ck,wκ,lκ⟩:=zhu_mask_cardinal_upper Z (hw.isOrdinal K) ol
  have inf:M.IsInfiniteCardinal J w κ:=⟨ck,ZF.exists_inclusionInjection Z J (ck.1.transitive.memberSubset wκ)⟩
  have prod {X Y A:M.Domain}(x:M.CardinalLessOrEqual J X κ)(y:M.CardinalLessOrEqual J Y κ)
      (p:M.IsCartesianProduct J A X Y):M.CardinalLessOrEqual J A κ:=
    ZF.infinite_product_l J Z hw inf x y p
  have psmall:=prod inf.2 (ZF.exists_inclusionInjection Z J (ck.1.transitive.memberSubset lκ)) cf.pairP
  have qsmall:=prod inf.2 psmall cf.pairQ
  have p0small:=prod qsmall qsmall bf.space.payload
  have gsmall:=prod inf.2 inf.2 bf.space.gm
  have hsmall:=prod inf.2 gsmall bf.space.fgm
  have asmall:=prod p0small hsmall bf.space.alphabetAux
  have ysmall:=prod inf.2 asmall bf.space.alphabet
  obtain ⟨f,fi⟩:=ZF.fseq_bound_l J Z hw inf ysmall ws
  obtain ⟨α,k,rank,_⟩:=gh_wellordered_tree_rank Z hw ck.1 fi ws tree no
  exact ⟨α,k,rank⟩

include Z in
theorem zhu_global_cert_maps_unique {w Λ P Q C cr cd cr' cd':M.Domain}
    (f:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(g:ZhuGlobalCertFrame Z w Λ P Q C cr' cd'):
    cr=cr'∧cd=cd':=by
  exact ⟨f.rFn.1.1.eq_of_pairMember_iff Z.1 g.rFn.1.1 (fun v r=>(f.rRead v r).trans (g.rRead v r).symm),
    f.dFn.1.1.eq_of_pairMember_iff Z.1 g.dFn.1.1 (fun v d=>(f.dRead v d).trans (g.dRead v d).symm)⟩

#print axioms zhu_bad_direct_rank
#print axioms zhu_global_cert_maps_unique
end UltimateL.RouteCol
