import ColumnLCFDTailNormalizedOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem split_pair_unique {w R r r' x y:M.Domain}
    (real:Baire_d I w R) (rr:M.mem r R) (rr':M.mem r' R) (xr:M.mem x R) (yr:M.mem y R)
    (l:GhSplit Z w r x y) (r0:GhSplit Z w r' x y):r=r':=by
  obtain ⟨L,H,cl⟩:=gh_clock_exists Z real.1
  obtain ⟨L',H',digits,rx,ry⟩:=l
  obtain ⟨L'',H'',digits',r'x,r'y⟩:=r0
  have can:GhDigits Z w L H:=⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  obtain ⟨rfl,rfl⟩:=gh_digits_eq Z real.1 can digits
  obtain ⟨rfl,rfl⟩:=gh_digits_eq Z real.1 can digits'
  apply (fn0_of_function_l K ((real.2 r).mp rr)).ext_l Z.1 (fn0_of_function_l K ((real.2 r').mp rr'))
  intro n nw
  obtain ⟨i,iw,ni|ni⟩:=cl.turns.cover n nw
  · obtain ⟨v,_,iv⟩:=((real.2 x).mp xr).2.2 i iw
    obtain ⟨j,ij,jv⟩:=(rx.2 i v).mp iv
    obtain ⟨j',ij',j'v⟩:=(r'x.2 i v).mp iv
    have ej:=cl.turns.left.1.1.2 i n j ni ij
    have ej':=cl.turns.left.1.1.2 i n j' ni ij'
    exact ⟨v,ej.symm ▸ jv,ej'.symm ▸ j'v⟩
  · obtain ⟨v,_,iv⟩:=((real.2 y).mp yr).2.2 i iw
    obtain ⟨j,ij,jv⟩:=(ry.2 i v).mp iv
    obtain ⟨j',ij',j'v⟩:=(r'y.2 i v).mp iv
    have ej:=cl.turns.right.1.1.2 i n j ni ij
    have ej':=cl.turns.right.1.1.2 i n j' ni ij'
    exact ⟨v,ej.symm ▸ jv,ej'.symm ▸ j'v⟩

set_predicate LCEtaTag / lcEtaTag_m (w R m fc code) in M using Z,I,Z.1 :=
  ⟪code∈R∧∃k∈R,(∀i∈w,rd_entry0_sat_l(i,m,k))∧GhSplit(w,code,k,fc)⟫

theorem eta_tag_exists {w R m fc:M.Domain}
    (real:Baire_d I w R) (mw:M.mem m w) (fr:M.mem fc R):
    ∃code,LCEtaTag Z w R m fc code:=by
  obtain ⟨k,kf,kr⟩:=ZF.exists_constantFunction Z I (source:=w) mw
  have kR:M.mem k R:=(real.2 k).mpr kf
  obtain ⟨code,cr,sp⟩:=gh_split_pair Z real kR fr
  exact ⟨code,cr,k,kR,fun i iw=>(kr i m).mpr ⟨iw,rfl⟩,sp⟩

include Z in
theorem eta_tag_unique {w R m fc code code':M.Domain}
    (real:Baire_d I w R) (fr:M.mem fc R)
    (l:LCEtaTag Z w R m fc code) (r:LCEtaTag Z w R m fc code'):code=code':=by
  obtain ⟨cr,k,kr,cst,spl⟩:=l
  obtain ⟨cr',k',kr',cst',spl'⟩:=r
  have eq:k=k':=(fn0_of_function_l K ((real.2 k).mp kr)).ext_l Z.1
    (fn0_of_function_l K ((real.2 k').mp kr')) (fun i iw=>⟨m,cst i iw,cst' i iw⟩)
  subst k'
  exact split_pair_unique Z real cr cr' kr fr spl spl'

/-- Proper eta uses a literal tag 1 plus its actual selected 2-good
generator code. Full eta uses tag 0. Tagging is OD in the original
position, and needs no strategic move. -/
theorem local_eta_tag_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {v B m fc:(hb_model_l Z q).Domain}
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (mw:(hb_model_l Z q).mem m v) (fr:(hb_model_l Z q).mem fc B)
    (vo:Ob_d p v.val) (bo:Ob_d p B.val) (mo:Ob_d p m.val) (fo:Ob_d p fc.val):
    ∃code:(hb_model_l Z q).Domain,LCEtaTag (hb_model_zf_l Z q) v B m fc code∧Ob_d p code.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  obtain ⟨code,tag⟩:=eta_tag_exists W br mw fr
  let ψ:UnarySchema 4:=⟨closedₛ lcEtaTag_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ:Env L 4:=⟨fun i=>[v,B,m,fc].get i,fun _=>v⟩
  refine ⟨code,tag,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ
    (Fin.cases vo (Fin.cases bo (Fin.cases mo (Fin.cases fo (fun i=>i.elim0))))) code
  intro code'
  have sat:ψ.denote ρ code'↔LCEtaTag W v B m fc code':=by
    simp only [ψ,schema_eval,lcEtaTag_sat_l W];rfl
  exact sat.trans ⟨fun h=>eta_tag_unique W br fr h tag,fun eq=>eq.symm ▸ tag⟩

#print axioms split_pair_unique
#print axioms eta_tag_exists
#print axioms eta_tag_unique
#print axioms local_eta_tag_od
end UltimateL.RouteCol.LCFD
