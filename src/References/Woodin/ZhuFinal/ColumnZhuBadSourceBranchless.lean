import ColumnZhuBadConflictBranch
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
/-- All genuine old canonical certificates are ordinal diagrams.
Their true wellorder uniqueness makes each fully explicit BAD tree
branchless. No definability of the old canonical family is required
by this receiver beyond the actual genuine source predicate. -/
theorem zhu_bad_source_branchless {w Λ P Q C cr cd P0 G H A Y lmap rmap fmap gmap mmap NP one full F W T B:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (bf:ZhuBadLetterFrame Z w Q C P0 G H A Y lmap rmap fmap gmap mmap)
    (hw:M.IsOmega w)(np:Npair_d J w NP)(fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Y W)
    (br:∀v,M.mem v B↔M.mem v W∧ZhuBadNode Z w NP one full lmap rmap fmap gmap mmap cr cd T v)
    (allrank:∀y r d,ZhuGlobalCertAt Z w C F T cr cd y r d→∃a,ZhuDiagramRank Z w NP one d a)
    (badEq:∀y r s a,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→ZhuGlobalCertRank Z w NP one C F T cr cd y s a→r=s)
    (badStrict:∀y r a b,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→ZhuGlobalCertRank Z w NP one C F T cr cd y r b→a=b):
    ∀v,M.IsSetFunctionFromTo J v w Y→¬Branch_d W B v:=by
  intro v vf vb
  obtain ⟨p,pa,pb,marker,mw,constant,guard⟩:=zhu_bad_tree_branch_forward Z cf bf hw fs ws br vf vb
  obtain ⟨y,yp⟩:=avg_branch_left_exists Z bf.space.alphabet vf
  have ya: M.IsLeftFunctionProjection J y p.a w w:=
    (avg_sync_left_iff Z bf.lFn vf p.read.1 (fun v a va=>zhu_bad_letter_common Z bf va)).mp yp
  have yb: M.IsLeftFunctionProjection J y p.b w w:=
    (avg_sync_left_iff Z bf.rFn vf p.read.2.1 (fun v b vb=>zhu_bad_letter_common_right Z bf vb)).mp yp
  have ca:ZhuGlobalCertAt Z w C F T cr cd y p.r p.d:=
    ⟨p.a,p.af,pa,ya,p.rf,p.df,p.read.2.2.2.2.2.2.1,p.read.2.2.1⟩
  have cb:ZhuGlobalCertAt Z w C F T cr cd y p.s p.e:=
    ⟨p.b,p.bf,pb,yb,p.sf,p.ef,p.read.2.2.2.2.2.2.2.1,p.read.2.2.2.1⟩
  obtain ⟨a,ar⟩:=allrank y p.r p.d ca
  obtain ⟨b,be⟩:=allrank y p.s p.e cb
  obtain ⟨iso,mk,root⟩:=zhu_bad_full_guard_read Z np mw p.df p.ef p.ff p.gf p.rf p.sf guard
  rcases zhu_bad_iso_rank Z np p.ff p.gf ar be iso mk with ⟨eq,rfl⟩|⟨ne,ab⟩
  · exact root.1 eq (badEq y p.r p.s a ⟨p.d,ca,ar⟩ ⟨p.e,cb,be⟩)
  · have same:p.r=p.s:=root.2 ne
    have aeq:=badStrict y p.r a b ⟨p.d,ca,ar⟩ ⟨p.e,same.symm▸cb,be⟩
    exact KP.mem_irrefl_d K b (aeq▸ab)

#print axioms zhu_bad_source_branchless
end UltimateL.RouteCol
