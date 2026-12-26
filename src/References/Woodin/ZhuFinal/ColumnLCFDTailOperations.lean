import ColumnLCFDTailProgram
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R Resp a b t u:M.Domain}
variable (real:Baire_d I w R) (tags:GhTags (M:=M) R a b t u)

include C real tags in
theorem tail_add_read {P Q p x s y:M.Domain} (pr:M.mem p R) (xr:M.mem x R)
    (sr:M.mem s R) (tag:GhTagPair Z w R a s x p) (yr:M.mem y R):
    LCTailEval C w R P Q Resp a b t u s y↔
      (y=x∧M.mem x Q)∨LCTailEval C w R P Q Resp a b t u p y:=by
  obtain ⟨U,ch,rows⟩:=tail_chart_exists C w R P Q Resp a b t u
  rw [tail_eval_read C ch,tail_eval_read C ch]
  refine (rows s y sr yr).trans ⟨?_,?_⟩
  · rintro (⟨yq,_,_,k⟩|⟨r,rr,go,ry⟩)
    · have eq: y=x:=(gh_tag_pair_eq Z real.1 k tag).2.1
      exact .inl ⟨eq,eq ▸ yq⟩
    rcases go with ⟨_,_,k⟩|⟨_,_,k,_⟩|⟨_,_,k,_,_⟩|⟨_,_,k,_⟩
    · exact .inr ((gh_tag_pair_eq Z real.1 k tag).2.2 ▸ ry)
    · exact (gh_tag_ne Z real.1 tags.ab tag k).elim
    · exact (tags.at' (gh_tag_pair_eq Z real.1 tag k).1).elim
    · exact (gh_tag_ne Z real.1 tags.au tag k).elim
  · rintro (⟨rfl,xq⟩|py)
    · exact .inl ⟨xq,p,pr,tag⟩
    · exact .inr ⟨p,pr,.inl ⟨x,xr,tag⟩,py⟩

include C real tags in
theorem tail_guard_read {P Q p x s y:M.Domain} (pr:M.mem p R) (xr:M.mem x R)
    (sr:M.mem s R) (tag:GhTagPair Z w R t s x p) (yr:M.mem y R):
    LCTailEval C w R P Q Resp a b t u s y↔
      ¬M.mem x P∧¬M.mem x Q∧LCTailEval C w R P Q Resp a b t u p y:=by
  obtain ⟨U,ch,rows⟩:=tail_chart_exists C w R P Q Resp a b t u
  rw [tail_eval_read C ch,tail_eval_read C ch]
  refine (rows s y sr yr).trans ⟨?_,?_⟩
  · rintro (⟨_,_,_,k⟩|⟨r,rr,go,ry⟩)
    · exact (tags.at' (gh_tag_pair_eq Z real.1 k tag).1).elim
    rcases go with ⟨_,_,k⟩|⟨_,_,k,_⟩|⟨x',_,k,np,nq⟩|⟨_,_,k,_⟩
    · exact (tags.at' (gh_tag_pair_eq Z real.1 k tag).1).elim
    · exact (gh_tag_ne Z real.1 (Ne.symm tags.bt) tag k).elim
    · obtain ⟨_,rfl,rfl⟩:=gh_tag_pair_eq Z real.1 tag k
      exact ⟨np,nq,ry⟩
    · exact (gh_tag_ne Z real.1 tags.tu tag k).elim
  · rintro ⟨np,nq,py⟩
    exact .inr ⟨p,pr,.inr (.inr (.inl ⟨x,xr,tag,np,nq⟩)),py⟩

include C real tags in
theorem tail_collect_read {P Q c s y:M.Domain} (cr:M.mem c R)
    (sr:M.mem s R) (tag:GhSplit Z w s b c) (yr:M.mem y R):
    LCTailEval C w R P Q Resp a b t u s y↔
      ∃x,M.mem x R∧∃p,M.mem p R∧GhRun (M:=M) Resp c x p∧LCTailEval C w R P Q Resp a b t u p y:=by
  obtain ⟨U,ch,rows⟩:=tail_chart_exists C w R P Q Resp a b t u
  rw [tail_eval_read C ch]
  refine (rows s y sr yr).trans ⟨?_,?_⟩
  · rintro (⟨_,_,_,k⟩|⟨p,pr,go,py⟩)
    · exact (gh_tag_ne Z real.1 tags.ab k tag).elim
    rcases go with ⟨_,_,k⟩|⟨c',_,k,x,xr,run⟩|⟨_,_,k,_,_⟩|⟨_,_,k,_⟩
    · exact (gh_tag_ne Z real.1 tags.ab k tag).elim
    · obtain rfl:=(gh_split_eq Z real.1 k tag).2
      exact ⟨x,xr,p,pr,run,(tail_eval_read C ch).mpr py⟩
    · exact (gh_tag_ne Z real.1 (Ne.symm tags.bt) k tag).elim
    · exact (tags.bu (gh_split_eq Z real.1 tag k).1).elim
  · rintro ⟨x,xr,p,pr,run,py⟩
    exact .inr ⟨p,pr,.inr (.inl ⟨c,cr,tag,x,xr,run⟩),(tail_eval_read C ch).mp py⟩

include C real tags in
theorem tail_final_read {P Q c s y:M.Domain} (cr:M.mem c R)
    (sr:M.mem s R) (tag:GhSplit Z w s u c) (yr:M.mem y R):
    LCTailEval C w R P Q Resp a b t u s y↔
      ∃x,M.mem x Q∧∃r,M.mem r R∧GhTagPair Z w R t r x s∧∃p,M.mem p R∧
        GhRun (M:=M) Resp c r p∧LCTailEval C w R P Q Resp a b t u p y:=by
  obtain ⟨U,ch,rows⟩:=tail_chart_exists C w R P Q Resp a b t u
  rw [tail_eval_read C ch]
  refine (rows s y sr yr).trans ⟨?_,?_⟩
  · rintro (⟨_,_,_,k⟩|⟨p,pr,go,py⟩)
    · exact (gh_tag_ne Z real.1 tags.au k tag).elim
    rcases go with ⟨_,_,k⟩|⟨_,_,k,_⟩|⟨_,_,k,_,_⟩|⟨c',_,k,x,xq,r,rr,pre,run⟩
    · exact (gh_tag_ne Z real.1 tags.au k tag).elim
    · exact (tags.bu (gh_split_eq Z real.1 k tag).1).elim
    · exact (gh_tag_ne Z real.1 tags.tu k tag).elim
    · obtain rfl:=(gh_split_eq Z real.1 k tag).2
      exact ⟨x,xq,r,rr,pre,p,pr,run,(tail_eval_read C ch).mpr py⟩
  · rintro ⟨x,xq,r,rr,pre,p,pr,run,py⟩
    exact .inr ⟨p,pr,.inr (.inr (.inr ⟨c,cr,tag,x,xq,r,rr,pre,run⟩)),(tail_eval_read C ch).mp py⟩

#print axioms tail_add_read
#print axioms tail_guard_read
#print axioms tail_collect_read
#print axioms tail_final_read
end UltimateL.RouteCol.LCFD
