import ColumnLCFDHistorySpace
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCAllTest / lcAllTest_m (w R P J B H c r) in M :=
  ⟪∀i∈w,∀y∈R,VpSequenceRead(w,P,J,r,i,y)→LCQuery(B,H,c,y)⟫
set_predicate LCConjRows / lcConjRows_m (w R P J B θ H V) in M :=
  ⟪(∀p∈V,∃c r,kpair0_sat_l(p,c,r))∧
    ∀c r,rd_entry0_sat_l(c,r,V)↔c∈θ∧r∈R∧LCAllTest(w,R,P,J,B,H,c,r)⟫

include Z in
theorem conj_rows_unique {w R P J B θ H V U:M.Domain}
    (v:LCConjRows (M:=M) w R P J B θ H V) (u:LCConjRows (M:=M) w R P J B θ H U):V=U:=by
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro pv
    obtain ⟨c,r,pair⟩:=v.1 p pv
    obtain ⟨p',pair',pu⟩:=(u.2 c r).mpr ((v.2 c r).mp ⟨p,pair,pv⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ pu
  · intro pu
    obtain ⟨c,r,pair⟩:=u.1 p pu
    obtain ⟨p',pair',pv⟩:=(v.2 c r).mpr ((u.2 c r).mp ⟨p,pair,pu⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ pv

theorem conj_rows_exists {w R P J B θ H X:M.Domain}
    (prod:M.IsCartesianProduct I X θ R):
    ∃V,M.MemberSubset V X∧LCConjRows (M:=M) w R P J B θ H V:=by
  obtainₛ V,vr:=⟪v∈X | ∃c r,kpair0_sat_l(v,c,r)∧LCAllTest(w,R,P,J,B,H,c,r)⟫
  refine ⟨V,fun p pv=>((vr p).mp pv).1,⟨?_,?_⟩⟩
  · intro p pv
    obtain ⟨_,c,r,pair,_⟩:=(vr p).mp pv
    exact ⟨c,r,pair⟩
  · intro c r
    constructor
    · rintro ⟨p,pair,pv⟩
      obtain ⟨px,c',r',pair',test⟩:=(vr p).mp pv
      obtain ⟨rfl,rfl⟩:=I.injective pair pair'
      obtain ⟨c',ct,r',rr,pair'⟩:=(prod p).mp px
      obtain ⟨rfl,rfl⟩:=I.injective pair pair'
      exact ⟨ct,rr,test⟩
    · rintro ⟨ct,rr,test⟩
      obtain ⟨p,pair⟩:=I.total c r
      exact ⟨p,pair,(vr p).mpr ⟨(prod p).mpr ⟨c,ct,r,rr,pair⟩,c,r,pair,test⟩⟩

theorem conjunction_table {w R P J B θ X:M.Domain}:
    ∃Q V,M.IsSetFunctionFromTo I Q X V∧
      ∀H c r,LCQuery (M:=M) Q H c r↔M.mem H X∧M.mem c θ∧M.mem r R∧LCAllTest (M:=M) w R P J B H c r:=by
  obtainₛ G,gp:=⟪θ × R⟫ using I
  obtainₛ V,vp:=⟪𝒫(G)⟫
  obtainₛ (point) Q,qf,qr:=⟪H∈X ↦ U∈V | LCConjRows(w,R,P,J,B,θ,H,U)⟫ using I
  case value =>
    intro H hx
    obtain ⟨U,sub,rows⟩:=conj_rows_exists Z (w:=w) (P:=P) (J:=J) (B:=B) (H:=H) gp
    exact ⟨U,(vp U).mpr sub,rows,fun U' h=>(conj_rows_unique Z rows h)⟩
  refine ⟨Q,V,qf,fun H c r=>?_⟩
  constructor
  · rintro ⟨U,hu,cr⟩
    have h:=((qr H U).mp hu)
    exact ⟨h.1,(h.2.2 c r).mp cr⟩
  · rintro ⟨hx,ct,rr,test⟩
    obtain ⟨U,_,hu⟩:=qf.2.2 H hx
    exact ⟨U,hu,(((qr H U).mp hu).2.2 c r).mpr ⟨ct,rr,test⟩⟩

#print axioms history_space
#print axioms conjunction_table
end UltimateL.RouteCol.LCFD
