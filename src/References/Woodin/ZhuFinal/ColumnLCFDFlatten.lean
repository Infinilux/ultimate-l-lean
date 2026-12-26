import ColumnLCFDBaseTable
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCNumberPair / lcNumberPair_m (w P J n i j) in M :=
  ⟪i∈w∧j∈w∧∃p∈P,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(p,n,J)⟫
set_predicate LCFlatRead / lcFlatRead_m (w R P J L z n y) in M :=
  ⟪y∈R∧
    ((∃i j,LCNumberPair(w,P,J,n,i,j)∧∃r∈R,rd_entry0_sat_l(i,r,L)∧VpSequenceRead(w,P,J,r,j,y))∨
    ((∀i j,¬LCNumberPair(w,P,J,n,i,j))∧∃r∈R,rd_entry0_sat_l(z,r,L)∧VpSequenceRead(w,P,J,r,z,y)))⟫

include Z in
theorem flatten_number_unique {w P J n i j i' j':M.Domain}
    (inj:M.IsSetInjectionFromTo I J P w)
    (l:LCNumberPair (M:=M) w P J n i j) (r:LCNumberPair (M:=M) w P J n i' j'):i=i'∧j=j':=by
  obtain ⟨_,_,p,_,pp,pn⟩:=l
  obtain ⟨_,_,p',_,pp',pn'⟩:=r
  obtain rfl:=inj.2 p p' n pn pn'
  exact I.injective pp pp'

theorem flatten_columns {w R P J L:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I P w w)
    (inj:M.IsSetInjectionFromTo I J P w) (ff:M.IsSetFunctionFromTo I L w R):
    ∃r,M.mem r R∧
      (∀i j x y,M.mem i w→M.mem j w→Rd_entry_d i x L→M.mem y R→
        VpSequenceRead (M:=M) w P J x j y→
        ∃n,M.mem n w∧VpSequenceRead (M:=M) w P J r n y)∧
      (∀n y,M.mem n w→M.mem y R→VpSequenceRead (M:=M) w P J r n y→
        ∃i j x,M.mem i w∧M.mem j w∧Rd_entry_d i x L∧M.mem x R∧VpSequenceRead (M:=M) w P J x j y):=by
  obtain ⟨z,_,zw⟩:=real.1.1.1
  have row i j (iw:M.mem i w) (jw:M.mem j w):
      ∃x y,M.mem x R∧Rd_entry_d i x L∧M.mem y R∧VpSequenceRead (M:=M) w P J x j y:=by
    obtain ⟨x,xr,ix⟩:=ff.2.2 i iw
    obtain ⟨y,yr,read,_⟩:=query_real_column Z real prod inj xr jw
    exact ⟨x,y,xr,ix,yr,read⟩
  have total n:∃y,LCFlatRead (M:=M) w R P J L z n y:=by
    by_cases h:∃i j,LCNumberPair (M:=M) w P J n i j
    · obtain ⟨i,j,pair⟩:=h
      obtain ⟨x,y,xr,ix,yr,read⟩:=row i j pair.1 pair.2.1
      exact ⟨y,yr,.inl ⟨i,j,pair,x,xr,ix,read⟩⟩
    · obtain ⟨x,y,xr,ix,yr,read⟩:=row z z zw zw
      exact ⟨y,yr,.inr ⟨fun i j h'=>h ⟨i,j,h'⟩,x,xr,ix,read⟩⟩
  have uniq n y y' (l:LCFlatRead (M:=M) w R P J L z n y)
      (r:LCFlatRead (M:=M) w R P J L z n y'):y=y':=by
    have column i j x x' (jw:M.mem j w) (ix:Rd_entry_d i x L) (ix':Rd_entry_d i x' L)
        (xr:M.mem x R) (a:VpSequenceRead (M:=M) w P J x j y)
        (b:VpSequenceRead (M:=M) w P J x' j y'):y=y':=by
      obtain rfl:=ff.1.2 i x x' ix ix'
      obtain ⟨v,_,_,u⟩:=query_real_column Z real prod inj xr jw
      exact (u y l.1 a).trans (u y' r.1 b).symm
    rcases l.2 with ⟨i,j,pair,x,xr,ix,read⟩|⟨no,x,xr,ix,read⟩
    · rcases r.2 with ⟨i',j',pair',x',xr',ix',read'⟩|⟨no,_,_,_,_⟩
      · obtain ⟨rfl,rfl⟩:=flatten_number_unique Z inj pair pair'
        exact column i j x x' pair.2.1 ix ix' xr read read'
      · exact (no i j pair).elim
    · rcases r.2 with ⟨i,j,pair,_,_,_,_⟩|⟨_,x',_,ix',read'⟩
      · exact (no i j pair).elim
      · exact column z z x x' zw ix ix' xr read read'
  let φ:BinarySchema 6:=⟨closedₛ lcFlatRead_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest⟩
  let ρ:Env M 6:=⟨fun i=>[w,R,P,J,L,z].get i,fun _=>z⟩
  have sat n y:φ.denote ρ n y↔LCFlatRead (M:=M) w R P J L z n y:=by
    simp only [φ,ρ,schema_eval,lcFlatRead_sat_l Z.1];rfl
  obtain ⟨F,Ff,Fr⟩:=ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=w) (target:=R)
    (fun n _=>by obtain ⟨y,h⟩:=total n;exact ⟨y,(sat ..).mpr h⟩)
    (fun n _ y y' h h'=>uniq n y y' ((sat ..).mp h) ((sat ..).mp h'))
    (fun n y _ h=>((sat ..).mp h).1)
  obtain ⟨r,rr,read⟩:=vp_real_sequence_code Z real prod inj Ff
  refine ⟨r,rr,?_,?_⟩
  · intro i j x y iw jw ix yr xy
    obtain ⟨p,pp⟩:=I.total i j
    have pq: M.mem p P:=(prod p).mpr ⟨i,iw,j,jw,pp⟩
    obtain ⟨n,nw,pn⟩:=inj.1.2.2 p pq
    have pr:LCNumberPair (M:=M) w P J n i j:=⟨iw,jw,p,pq,pp,pn⟩
    have fl:LCFlatRead (M:=M) w R P J L z n y:=⟨yr,.inl ⟨i,j,pr,x,ff.output_mem_of_pairMember ix,ix,xy⟩⟩
    exact ⟨n,nw,(read n y nw yr).mp ((Fr n y).mpr ⟨nw,(sat ..).mpr fl⟩)⟩
  · intro n y nw yr h
    have fy:=(read n y nw yr).mpr h
    rcases ((sat ..).mp ((Fr n y).mp fy).2).2 with ⟨i,j,pair,x,xr,ix,h⟩|⟨_,x,xr,ix,h⟩
    · exact ⟨i,j,x,pair.1,pair.2.1,ix,xr,h⟩
    · exact ⟨z,z,x,zw,zw,ix,xr,h⟩

#print axioms flatten_columns
end UltimateL.RouteCol.LCFD
