import ColumnZhuBadNodeImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_bad_ordinal_tree {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap W B:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (hw:M.IsOmega w)(ol:M.IsOrdinal Λ)(ws:Fseq_space_d J w Y W)(tree:Tree_d W B):
    ∃κ f Q' F' V g,M.IsOrdinal κ∧M.IsCartesianProduct J Q' w κ∧Fseq_space_d J w Q' F'∧
      Tree_d F' V∧CoordInj Z w A κ Y Q' f g∧
      (∀r,M.mem r V↔M.mem r F'∧∃s,M.mem s B∧Fseq_recode_d J g s r)∧
      ∀x,Tp_projection_d J w w Q' F' V x↔Tp_projection_d J w w Y W B x:=by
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
  obtain ⟨f,fi⟩:=prod p0small hsmall bf.space.alphabetAux
  obtain ⟨Q',qp'⟩:=ZF.exists_cartesianProduct Z J w κ
  obtain ⟨F',fs'⟩:=ZF.fseq_space_exists_l J Z hw Q'
  obtain ⟨g,ci⟩:=exists_coord_inj Z bf.space.alphabet qp' fi
  obtain ⟨V,vt,vr,read⟩:=recode_tree_of_inj Z hw ci ws fs' tree
  exact ⟨κ,f,Q',F',V,g,ck.1,qp',fs',vt,ci,vr,read⟩

include Z in
theorem zhu_bad_ordinal_branchless {w A κ Y Q' W F' B V:M.Domain}
    (_hw:M.IsOmega w)(_pair:M.IsCartesianProduct J Y w A)(pair':M.IsCartesianProduct J Q' w κ)
    (read:∀x,Tp_projection_d J w w Q' F' V x↔Tp_projection_d J w w Y W B x)
    (no:∀b,M.IsSetFunctionFromTo J b w Y→¬Branch_d W B b):
    ∀b,M.IsSetFunctionFromTo J b w Q'→¬Branch_d F' V b:=by
  intro b bf bt
  obtain ⟨x,xp⟩:=avg_branch_left_exists Z pair' bf
  obtain ⟨c,cf,ct,cp⟩:=(read x).mp ⟨b,bf,bt,xp⟩
  exact no c cf ct

#print axioms zhu_bad_ordinal_tree
#print axioms zhu_bad_ordinal_branchless
end UltimateL.RouteCol
