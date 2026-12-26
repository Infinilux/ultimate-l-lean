import ColumnLCFDCoherentNorm
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem coherent_prefix_context {θ R P H a κ A L i k:M.Domain}
    (ctx:CoherentContext C θ R P H a κ A)
    (ii:M.mem i a) (kθ:M.mem k θ) (hr:M.IsRestrictionOf I L H i)
    (clk:LCClockLeast (M:=M) L k):CoherentContext C θ R P L i k A:=by
  have hf:M.IsSetFunctionFromTo I L i P:=by
    refine ⟨⟨hr.1,fun j u v ju jv=>ctx.hf.1.2 j u v ((hr.2 j u).mp ju).2 ((hr.2 j v).mp jv).2⟩,?_,?_⟩
    · intro j
      constructor
      · intro ji
        obtain ⟨u,_,ju⟩:=ctx.hf.2.2 j (ctx.oa.transitive i ii j ji)
        exact ⟨u,(hr.2 j u).mpr ⟨ji,ju⟩⟩
      · rintro ⟨u,ju⟩
        exact ((hr.2 j u).mp ju).1
    · intro j ji
      obtain ⟨u,up,ju⟩:=ctx.hf.2.2 j (ctx.oa.transitive i ii j ji)
      exact ⟨u,up,(hr.2 j u).mpr ⟨ji,ju⟩⟩
  refine ⟨ctx.oθ,kθ,ctx.oa.mem ii,ctx.space,hf,clk,?_,ctx.af,ctx.ad,ctx.rows⟩
  intro j ji
  obtain ⟨r,rr,first⟩:=ctx.first j (ctx.oa.transitive i ii j ji)
  exact ⟨r,rr,(first_restrict C (ctx.oa.mem ii) ji hr).mpr first⟩

include C in
theorem coherent_read_restrict {θ R P H a κ A L i k w r b:M.Domain}
    (ctx:CoherentContext C θ R P H a κ A)
    (ii:M.mem i a) (kθ:M.mem k θ) (hr:M.IsRestrictionOf I L H i)
    (clk:LCClockLeast (M:=M) L k):
    LCCoherentRead C w R A L r b↔LCCoherentRead C w R A H r b∧M.mem b k:=by
  have local':=coherent_prefix_context C ctx ii kθ hr clk
  constructor
  · intro h
    have bk:=(coherent_read_bound C local' h).2
    obtain ⟨rr,q,qr,y,yr,split,j,e,c,U,G,first,inter,at',eg,yb⟩:=h
    have atH:=(at_restrict C hr).mp at'
    exact ⟨⟨rr,q,qr,y,yr,split,j,e,c,U,G,
      (first_restrict C local'.oa atH.1 hr).mp first,
      (interval_restrict C local'.oa atH.1 hr).mp inter,atH.2,eg,yb⟩,bk⟩
  · rintro ⟨h,bk⟩
    obtain ⟨j,ji,own⟩:=interval_owner C local'.oθ local'.kθ local'.oa local'.space local'.hf local'.clock bk
    have jH:=ctx.oa.transitive i ii j ji
    have ownerH:=(interval_restrict C local'.oa ji hr).mp own
    obtain ⟨rr,q,qr,y,yr,split,j',e,c,U,G,first,inter,at',eg,yb⟩:=h
    have j'a:M.mem j' a:=by
      obtain ⟨t,jt,_⟩:=at'
      exact ctx.hf.input_mem_of_pairMember jt
    obtain rfl:=interval_unique C ctx.oa jH j'a ownerH inter
    exact ⟨rr,q,qr,y,yr,split,j,e,c,U,G,
      (first_restrict C local'.oa ji hr).mpr first,own,(at_restrict C hr).mpr ⟨ji,at'⟩,eg,yb⟩

#print axioms coherent_prefix_context
#print axioms coherent_read_restrict
end UltimateL.RouteCol.LCFD
