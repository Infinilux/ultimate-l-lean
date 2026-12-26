import ColumnLCFDTailOperations
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R Resp a b t u:M.Domain}
variable (real:Baire_d I w R) (tags:GhTags (M:=M) R a b t u)

include C real tags in
theorem tail_hit_add {p x:M.Domain} (pr:M.mem p R) (xr:M.mem x R):
    ∃s,M.mem s R∧∀P Q,M.MemberSubset Q R→
    (LCTailHit C w R P Q Resp a b t u s↔M.mem x Q∨LCTailHit C w R P Q Resp a b t u p):=by
  obtain ⟨s,sr,tag⟩:=gh_tag_pair Z real tags.ar xr pr
  refine ⟨s,sr,fun P Q sub=>⟨?_,?_⟩⟩
  · rintro ⟨y,yq,hit⟩
    rcases (tail_add_read C real tags pr xr sr tag (sub y yq)).mp hit with h|h
    · exact .inl h.2
    · exact .inr ⟨y,yq,h⟩
  · rintro (xq|⟨y,yq,hit⟩)
    · exact ⟨x,xq,(tail_add_read C real tags pr xr sr tag xr).mpr (.inl ⟨rfl,xq⟩)⟩
    · exact ⟨y,yq,(tail_add_read C real tags pr xr sr tag (sub y yq)).mpr (.inr hit)⟩

include C real tags in
theorem tail_hit_guard {p x s:M.Domain} (pr:M.mem p R) (xr:M.mem x R)
    (sr:M.mem s R) (tag:GhTagPair Z w R t s x p) (P Q:M.Domain) (sub:M.MemberSubset Q R):
    LCTailHit C w R P Q Resp a b t u s↔¬M.mem x P∧¬M.mem x Q∧LCTailHit C w R P Q Resp a b t u p:=by
  refine ⟨?_,?_⟩
  · rintro ⟨y,yq,h⟩
    obtain ⟨np,nq,py⟩:=(tail_guard_read C real tags pr xr sr tag (sub y yq)).mp h
    exact ⟨np,nq,y,yq,py⟩
  · rintro ⟨np,nq,y,yq,py⟩
    exact ⟨y,yq,(tail_guard_read C real tags pr xr sr tag (sub y yq)).mpr ⟨np,nq,py⟩⟩

include C real tags in
theorem tail_hit_collect {f:M.Domain} (resp:GhResponses (M:=M) w R Resp) (map:Map (M:=M) w R f):
    ∃s,M.mem s R∧∀P Q,M.MemberSubset Q R→
      (LCTailHit C w R P Q Resp a b t u s↔∃x,M.mem x R∧∃p,M.mem p R∧
        Rd_entry_d x p f∧LCTailHit C w R P Q Resp a b t u p):=by
  obtain ⟨c,cr,read⟩:=resp f map
  obtain ⟨s,sr,tag⟩:=gh_split_pair Z real tags.br cr
  refine ⟨s,sr,fun P Q sub=>⟨?_,?_⟩⟩
  · rintro ⟨y,yq,hit⟩
    obtain ⟨x,xr,p,pr,run,py⟩:=(tail_collect_read C real tags cr sr tag (sub y yq)).mp hit
    exact ⟨x,xr,p,pr,(read x p xr pr).mp run,y,yq,py⟩
  · rintro ⟨x,xr,p,pr,xp,y,yq,py⟩
    exact ⟨y,yq,(tail_collect_read C real tags cr sr tag (sub y yq)).mpr ⟨x,xr,p,pr,(read x p xr pr).mpr xp,py⟩⟩

include C real tags in
theorem tail_hit_final {f:M.Domain} (resp:GhResponses (M:=M) w R Resp) (map:Map (M:=M) w R f):
    ∃s,M.mem s R∧∀P Q,M.MemberSubset Q R→
      (LCTailHit C w R P Q Resp a b t u s↔∃x,M.mem x Q∧∃r,M.mem r R∧GhTagPair Z w R t r x s∧
        ∃p,M.mem p R∧Rd_entry_d r p f∧LCTailHit C w R P Q Resp a b t u p):=by
  obtain ⟨c,cr,read⟩:=resp f map
  obtain ⟨s,sr,tag⟩:=gh_split_pair Z real tags.ur cr
  refine ⟨s,sr,fun P Q sub=>⟨?_,?_⟩⟩
  · rintro ⟨y,yq,hit⟩
    obtain ⟨x,xq,r,rr,guard,p,pr,run,py⟩:=(tail_final_read C real tags cr sr tag (sub y yq)).mp hit
    exact ⟨x,xq,r,rr,guard,p,pr,(read r p rr pr).mp run,y,yq,py⟩
  · rintro ⟨x,xq,r,rr,guard,p,pr,rp,y,yq,py⟩
    exact ⟨y,yq,(tail_final_read C real tags cr sr tag (sub y yq)).mpr
      ⟨x,xq,r,rr,guard,p,pr,(read r p rr pr).mpr rp,py⟩⟩

#print axioms tail_hit_add
#print axioms tail_hit_guard
#print axioms tail_hit_collect
#print axioms tail_hit_final
end UltimateL.RouteCol.LCFD
