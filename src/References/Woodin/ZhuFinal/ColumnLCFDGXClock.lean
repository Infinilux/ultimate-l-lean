import ColumnLCFDLocalAtomReflection
import ColumnLCFDGame
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCBinaryTrack / lcBinaryTrack_m (w z x y F) in M :=
  ⟪∀i∈w,((i=z→rd_entry0_sat_l(i,x,F))∧(i≠z→rd_entry0_sat_l(i,y,F)))⟫

theorem binary_track_exists {w R x y:M.Domain} (hw:M.IsOmega w)
    (xr:M.mem x R) (yr:M.mem y R):
    ∃F,M.IsSetFunctionFromTo I F w R∧
      (∀i u,Rd_entry_d i u F→u=x∨u=y)∧
      (∃i,M.mem i w∧Rd_entry_d i x F)∧(∃i,M.mem i w∧Rd_entry_d i y F):=by
  obtain ⟨z,ze,zw⟩:=hw.1.1
  obtain ⟨o,so,ow⟩:=hw.1.2 z zw
  have ne:o≠z:=fun eq=>KP.mem_irrefl_d K z (eq ▸ so.predecessor_mem)
  obtainₛ (point) F,ff,fr:=⟪i∈w ↦ u∈R | (i=z∧u=x)∨(i≠z∧u=y)⟫ using I
  case value =>
    intro i iw
    by_cases iz:i=z
    · exact ⟨x,xr,.inl ⟨iz,rfl⟩,fun u h=>h.elim (fun h=>h.2.symm) (fun h=>(h.1 iz).elim)⟩
    · exact ⟨y,yr,.inr ⟨iz,rfl⟩,fun u h=>h.elim (fun h=>(iz h.1).elim) (fun h=>h.2.symm)⟩
  exact ⟨F,ff,fun i u iu=>((fr i u).mp iu).2.imp And.right And.right,
    ⟨z,zw,(fr z x).mpr ⟨zw,.inl ⟨rfl,rfl⟩⟩⟩,
    ⟨o,ow,(fr o y).mpr ⟨ow,.inr ⟨ne,rfl⟩⟩⟩⟩

theorem binary_query_conjunction {w R Ar J x y:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (xr:M.mem x R) (yr:M.mem y R):
    ∃r,M.mem r R∧∀B H c,
      LCAllTest (M:=M) w R Ar J B H c r↔LCAllTest (M:=M) w R Ar J B H c x∧
        LCAllTest (M:=M) w R Ar J B H c y:=by
  obtain ⟨F,ff,fr,⟨i,iw,ix⟩,⟨j,jw,jy⟩⟩:=binary_track_exists Z real.1 xr yr
  obtain ⟨r,rr,conj⟩:=all_query_conjunction Z real prod inj ff
  exact ⟨r,rr,fun B H c=>(conj B H c).trans ⟨fun h=>⟨h i iw x ix,h j jw y jy⟩,
    fun h k kw u ku=>(fr k u ku).elim (fun e=>e.symm ▸ h.1) (fun e=>e.symm ▸ h.2)⟩⟩

set_predicate LCGXTrack / lcGXTrack_m (w R Ar J Q H c x) in M :=
  ⟪x∈R∧∀i∈w,∀y∈R,VpSequenceRead(w,Ar,J,x,i,y)→LCQuery(Q,H,c,y)⟫
set_predicate LCGXTrackIn / lcGXTrackIn_m (w R Ar J U x) in M :=
  ⟪x∈R∧∀i∈w,∀y∈R,VpSequenceRead(w,Ar,J,x,i,y)→y∈U⟫
set_predicate LCGXStage / lcGXStage_m (w R Ar J Hist len x y i) in M :=
  ⟪i∈len∧∃e c U,LCAt(Hist,i,e,c,U)∧LCGXTrackIn(w,R,Ar,J,U,x)∧LCGXTrackIn(w,R,Ar,J,U,y)⟫
set_predicate LCGXOutput / lcGXOutput_m (w R Ar J Hist len x y i) in M :=
  ⟪LCGXStage(w,R,Ar,J,Hist,len,x,y,i)∧∀j∈i,¬LCGXStage(w,R,Ar,J,Hist,len,x,y,j)⟫

variable (C:M.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "L" => kp_pair_l (ZF.modelsKP W)

include C in
theorem gx_track_conjunction {φ:UnarySchema 3} {D θ R w Ar J x:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J)
    (real:Baire_d L w R) (prod:M.IsCartesianProduct L Ar w w)
    (inj:M.IsSetInjectionFromTo L J Ar w) (xr:M.mem x R):
    ∃r,M.mem r R∧∀H c,M.mem H S.X→M.mem c θ→
      (LCQuery (M:=M) S.Q H c r↔LCGXTrack (M:=M) w R Ar J S.Q H c x):=by
  obtain ⟨F,ff,fr⟩:=query_real_columns W real prod inj xr
  obtain ⟨r,rr,conj⟩:=all_query_conjunction W real prod inj ff
  refine ⟨r,rr,fun H c hx ct=>⟨?_,?_⟩⟩
  · intro q
    have qt:=((S.query ..).mp q).2.2.2
    refine ⟨xr,fun i iw y yr read=>?_⟩
    exact (S.query ..).mpr ⟨hx,ct,yr,(conj ..).mp qt i iw y ((fr i y).mpr ⟨iw,yr,read⟩)⟩
  · intro h
    refine (S.query ..).mpr ⟨hx,ct,rr,(conj ..).mpr ?_⟩
    intro i iw y iy
    obtain ⟨_,yr,read⟩:=(fr i y).mp iy
    exact ((S.query ..).mp (h.2 i iw y yr read)).2.2.2

theorem gx_stage_exists {φ:UnarySchema 3} {D θ R w Ar J x y c:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J)
    (real:Baire_d L w R) (prod:M.IsCartesianProduct L Ar w w)
    (inj:M.IsSetInjectionFromTo L J Ar w) (ct:M.mem c θ)
    (xq:LCGXTrack (M:=M) w R Ar J S.Q S.H c x)
    (yq:LCGXTrack (M:=M) w R Ar J S.Q S.H c y):
    ∃i,LCGXStage (M:=M) w R Ar J S.H S.len x y i:=by
  obtain ⟨r,rr,rx⟩:=gx_track_conjunction C S real prod inj xq.1
  obtain ⟨s,sr,sy⟩:=gx_track_conjunction C S real prod inj yq.1
  obtain ⟨u,ur,conj⟩:=binary_query_conjunction W real prod inj rr sr
  have hx:M.mem S.H S.X:=(S.hspace S.H).mpr ⟨S.len,S.lt,S.hf⟩
  have rq:LCQuery (M:=M) S.Q S.H c r:=(rx _ _ hx ct).mpr xq
  have sq:LCQuery (M:=M) S.Q S.H c s:=(sy _ _ hx ct).mpr yq
  have uq:LCQuery (M:=M) S.Q S.H c u:=(S.query ..).mpr ⟨hx,ct,ur,(conj ..).mpr
    ⟨((S.query ..).mp rq).2.2.2,((S.query ..).mp sq).2.2.2⟩⟩
  obtain ⟨i,ii,t,ut⟩:=S.reflect c ct u ur uq
  have tu:=((t.query u).mp ut).2
  have tests:=(conj ..).mp ((S.query ..).mp tu).2.2.2
  have hp:=fixed_prefix_in C S ii t
  have xt:=(rx _ _ hp t.cθ).mp ((S.query ..).mpr ⟨hp,t.cθ,rr,tests.1⟩)
  have yt:=(sy _ _ hp t.cθ).mp ((S.query ..).mpr ⟨hp,t.cθ,sr,tests.2⟩)
  exact ⟨i,ii,t.e,t.c,t.U,t.at',⟨xq.1,fun j jw v vr read=>(t.query v).mpr ⟨vr,xt.2 j jw v vr read⟩⟩,
    ⟨yq.1,fun j jw v vr read=>(t.query v).mpr ⟨vr,yt.2 j jw v vr read⟩⟩⟩

include C in
theorem gx_output_exists {φ:UnarySchema 3} {D θ R w Ar J x y c:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J)
    (real:Baire_d L w R) (prod:M.IsCartesianProduct L Ar w w)
    (inj:M.IsSetInjectionFromTo L J Ar w) (ct:M.mem c θ)
    (xq:LCGXTrack (M:=M) w R Ar J S.Q S.H c x)
    (yq:LCGXTrack (M:=M) w R Ar J S.Q S.H c y):
    ∃i,LCGXOutput (M:=M) w R Ar J S.H S.len x y i:=by
  obtain ⟨j,js⟩:=gx_stage_exists C S real prod inj ct xq yq
  let Hist:=S.H
  let len:=S.len
  obtainₛ B,br:=⟪i∈len | LCGXStage(w,R,Ar,J,Hist,len,x,y,i)⟫
  obtain ⟨i,ib,min⟩:=(S.oθ.mem S.lt).wellOrder.least B (fun i ib=>((br i).mp ib).1)
    ⟨j,(br j).mpr ⟨js.1,js⟩⟩
  refine ⟨i,((br i).mp ib).2,?_⟩
  intro j ji js
  rcases min j ((br j).mpr ⟨js.1,js⟩) with eq|ij
  · exact KP.mem_irrefl_d (ZF.modelsKP W) i ((W.1.eq_of_same_members _ _ eq) ▸ ji)
  · exact KP.mem_irrefl_d (ZF.modelsKP W) i (((S.oθ.mem S.lt).mem ((br i).mp ib).1).transitive _ ji _ ij)

include C in
theorem gx_output_unique {φ:UnarySchema 3} {D θ R w Ar J x y i j:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J)
    (a:LCGXOutput (M:=M) w R Ar J S.H S.len x y i)
    (b:LCGXOutput (M:=M) w R Ar J S.H S.len x y j):i=j:=by
  rcases (S.oθ.mem S.lt).wellOrder.linear.compare i a.1.1 j b.1.1 with eq|ij|ji
  · exact W.1.eq_of_same_members _ _ eq
  · exact (b.2 i ij a.1).elim
  · exact (a.2 j ji b.1).elim

#print axioms gx_stage_exists
#print axioms gx_output_exists
#print axioms gx_output_unique
end UltimateL.RouteCol.LCFD
