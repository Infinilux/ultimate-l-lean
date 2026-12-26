import ColumnVpHODCodingChart
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem reply_mono {w R F G P t c i p:M.Domain}
    (sub:∀x i,Rd_entry_d x i F→Rd_entry_d x i G)
    (h:GhReply Z w R F P t c i p):GhReply Z w R G P t c i p:=by
  obtain ⟨x,xr,xi,r,rr,tag,run⟩:=h
  exact ⟨x,xr,sub x i xi,r,rr,tag,run⟩

include Z in
theorem go_mono {w R a b t u η θ F G P p q:M.Domain}
    (below:M.MemberSubset η θ)
    (sub:∀x i,Rd_entry_d x i F→Rd_entry_d x i G)
    (h:GhGo Z w R η F P a b t u p q):GhGo Z w R θ G P a b t u p q:=by
  rcases h with h|h|⟨c,cr,x,xr,tag,i,ie,xi,j,ji,reply⟩|⟨c,cr,tag,i,ie,reply⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨c,cr,x,xr,tag,i,below i ie,sub x i xi,j,ji,reply_mono Z sub reply⟩))
  · exact .inr (.inr (.inr ⟨c,cr,tag,i,below i ie,reply_mono Z sub reply⟩))

include Z in
/-- The *actual least reachability* coding interpreter is monotone as
the literal norm is extended. No equality of global and local
arbitrary program truth is asserted. This is enough for safe local
decoding once the reflected query states genuine coverage of every
rank in its prefix. -/
theorem program_read_mono {w R η θ F G P a b t u U V:M.Domain}
    (below:M.MemberSubset η θ)
    (sub:∀x i,Rd_entry_d x i F→Rd_entry_d x i G)
    (old:VpProgramChart Z w R η F P a b t u U)
    (new:VpProgramChart Z w R θ G P a b t u V):
    ∀p y,Rd_entry_d p y U→Rd_entry_d p y V:=by
  obtain ⟨D,E,de,rows⟩:=old
  obtain ⟨D',E',de',rows'⟩:=new
  have ds p y (h:Rd_entry_d p y D):Rd_entry_d p y D':=
    (de'.2.2.1 p y).mpr ((de.2.2.1 p y).mp h)
  have es p q (h:Rd_entry_d p q E):Rd_entry_d p q E':=by
    obtain ⟨pr,qr,go⟩:=(de.2.2.2 p q).mp h
    exact (de'.2.2.2 p q).mpr ⟨pr,qr,go_mono Z below sub go⟩
  intro p y py
  obtain ⟨pr,yr,accept⟩:=(rows.2 p y).mp py
  apply (rows'.2 p y).mpr
  refine ⟨pr,yr,fun X base step=>accept X ?_ ?_⟩
  · intro r rr ry
    exact base r rr (ds r y ry)
  · intro r rr q qr rq qx
    exact step r rr q qr (es r q rq) qx

#print axioms program_read_mono
end UltimateL.RouteCol.LCFD
