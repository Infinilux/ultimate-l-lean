import ColumnLCFDCoherentRestriction
import ColumnVpRankRealChoice
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem query_real_column {w R Q J x i:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Q w w)
    (inj:M.IsSetInjectionFromTo I J Q w) (xr:M.mem x R) (iw:M.mem i w):
    ∃y,M.mem y R∧VpSequenceRead (M:=M) w Q J x i y∧
      ∀y',M.mem y' R→VpSequenceRead (M:=M) w Q J x i y'→y'=y:=by
  have xf:=(real.2 x).mp xr
  have hit j (jw:M.mem j w):∃m,M.mem m w∧VpDigitLookup (M:=M) w Q J x i j m:=by
    obtain ⟨p,pp⟩:=I.total i j
    obtain ⟨n,nw,pn⟩:=inj.1.2.2 p ((prod p).mpr ⟨i,iw,j,jw,pp⟩)
    obtain ⟨m,mw,nm⟩:=xf.2.2 n nw
    exact ⟨m,mw,p,(prod p).mpr ⟨i,iw,j,jw,pp⟩,n,nw,pp,pn,nm⟩
  have unique j m m' (l:VpDigitLookup (M:=M) w Q J x i j m) (r:VpDigitLookup (M:=M) w Q J x i j m'):m=m':=by
    obtain ⟨p,_,n,_,pp,pn,nm⟩:=l
    obtain ⟨p',_,n',_,pp',pn',nm'⟩:=r
    obtain rfl:=kpair_unique_l M Z.1 pp pp'
    obtain rfl:=inj.1.1.2 p n n' pn pn'
    exact xf.1.2 n m m' nm nm'
  obtainₛ (point) y,yf,yr:=⟪j∈w ↦ m∈w | VpDigitLookup(w,Q,J,x,i,j,m)⟫ using I
  case bound =>
    rintro j jw m ⟨p,pq,n,nw,pp,pn,nm⟩
    exact xf.output_mem_of_pairMember nm
  have read:VpSequenceRead (M:=M) w Q J x i y:=fun j jw m _=>(yr j m).trans (and_iff_right jw)
  refine ⟨y,(real.2 y).mpr yf,read,?_⟩
  intro y' y'r h
  have y'f:=(real.2 y').mp y'r
  exact y'f.1.1.eq_of_pairMember_iff Z.1 yf.1.1 fun j m=>by
    constructor
    · intro jm
      have jw:=y'f.input_mem_of_pairMember jm
      have mw:=y'f.output_mem_of_pairMember jm
      exact (read j jw m mw).mpr ((h j jw m mw).mp jm)
    · intro jm
      have jw:=yf.input_mem_of_pairMember jm
      have mw:=yf.output_mem_of_pairMember jm
      exact (h j jw m mw).mpr ((read j jw m mw).mp jm)

theorem query_real_columns {w R Q J x:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Q w w)
    (inj:M.IsSetInjectionFromTo I J Q w) (xr:M.mem x R):
    ∃F,M.IsSetFunctionFromTo I F w R∧∀i y,Rd_entry_d i y F↔
      M.mem i w∧M.mem y R∧VpSequenceRead (M:=M) w Q J x i y:=by
  obtainₛ (point) F,ff,fr:=⟪i∈w ↦ y∈R | y∈R∧VpSequenceRead(w,Q,J,x,i,y)⟫ using I
  case total =>
    intro i iw
    obtain ⟨y,yr,h,_⟩:=query_real_column Z real prod inj xr iw
    exact ⟨y,⟨yr,h⟩⟩
  case unique =>
    intro i iw y y' h h'
    obtain ⟨v,_,_,unique⟩:=query_real_column Z real prod inj xr iw
    exact (unique y h.1 h.2).trans (unique y' h'.1 h'.2).symm
  exact ⟨F,ff,fr⟩

#print axioms query_real_column
#print axioms query_real_columns
end UltimateL.RouteCol.LCFD
