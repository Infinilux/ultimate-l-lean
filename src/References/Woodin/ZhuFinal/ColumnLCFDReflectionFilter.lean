import ColumnLCFDFixedReflection
import YesMetaZFC.SetTheory.Filter.Countable
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCRefWitness / lcRefWitness_m (Q H c len R A r) in M :=
  ⟪r∈R∧LCQuery(Q,H,c,r)∧
    ∀i∈len,∀e b U,LCAt(H,i,e,b,U)→r∈U→i∈A⟫
set_predicate LCRefLarge / lcRefLarge_m (Q H c len R A) in M :=
  ⟪∃r,LCRefWitness(Q,H,c,len,R,A,r)⟫
set_predicate LCRefChoose / lcRefChoose_m (Q H c len R F n r) in M :=
  ⟪∃A,rd_entry0_sat_l(n,A,F)∧LCRefWitness(Q,H,c,len,R,A,r)⟫

theorem reflection_filter_set {φ:UnarySchema 3} {D θ R w Ar J c:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J):
    ∃U,∀A,M.mem A U↔M.MemberSubset A S.len∧LCRefLarge (M:=M) S.Q S.H c S.len R A:=by
  obtainₛ P,pr:=⟪𝒫(S.len)⟫
  -- Keep the actual data as named local objects for the object-logic compiler.
  let Q:=S.Q;let H:=S.H;let len:=S.len
  obtainₛ U,ur:=⟪A∈P | LCRefLarge(Q,H,c,len,R,A)⟫
  exact ⟨U,fun A=>(ur A).trans (and_congr (pr A) Iff.rfl)⟩

include C in
theorem reflection_filter_proper {φ:UnarySchema 3} {D θ R w Ar J c A:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J)
    (cθ:M.mem c θ) (large:LCRefLarge (M:=M) S.Q S.H c S.len R A):
    ∃i,M.mem i S.len∧M.mem i A:=by
  obtain ⟨r,rr,q,read⟩:=large
  obtain ⟨i,ii,s,ru⟩:=S.reflect c cθ r rr q
  exact ⟨i,ii,read i ii s.e s.c s.U s.at' ru⟩

theorem reflection_filter_countable {φ:UnarySchema 3} {D θ R w Ar J c U F:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J) (real:Baire_d I w R)
    (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (cθ:M.mem c θ)
    (ur:∀A,M.mem A U↔M.MemberSubset A S.len∧LCRefLarge (M:=M) S.Q S.H c S.len R A)
    (ff:M.IsSetFunctionFromTo I F w U):
    ∃A,M.mem A U∧∀i,M.mem i A↔M.mem i S.len∧
      ∀n B,M.mem n w→Rd_entry_d n B F→M.mem i B:=by
  let ρ:Env M 6:=⟨fun i=>[S.Q,S.H,c,S.len,R,F].get i,fun _=>c⟩
  let ψ:BinarySchema 6:=⟨closedₛ lcRefChoose_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest⟩
  have sat n r:ψ.denote ρ n r↔LCRefChoose (M:=M) S.Q S.H c S.len R F n r:=by
    simp only [ψ,ρ,schema_eval,lcRefChoose_sat_l Z.1];rfl
  obtain ⟨V,L,Lf,Lr⟩:=ZFC.collect_choice_l I C ψ ρ w (fun n nw=>by
    obtain ⟨A,au,na⟩:=ff.2.2 n nw
    obtain ⟨r,read⟩:=((ur A).mp au).2
    exact ⟨r,(sat ..).mpr ⟨A,na,read⟩⟩)
  have LfR:M.IsSetFunctionFromTo I L w R:=⟨Lf.1,Lf.2.1,fun n nw=>by
    obtain ⟨r,_,nr⟩:=Lf.2.2 n nw
    obtain ⟨A,na,rr,_,_⟩:=(sat ..).mp (Lr n r nr)
    exact ⟨r,rr,nr⟩⟩
  obtain ⟨r,rr,conj⟩:=all_query_conjunction Z real prod inj LfR
  have hx:M.mem S.H S.X:=(S.hspace S.H).mpr ⟨S.len,S.lt,S.hf⟩
  have term:LCAllTest (M:=M) w R Ar J S.B S.H c r:=(conj ..).mpr (fun n _ y ny=>by
    obtain ⟨A,na,_,q,_⟩:=(sat ..).mp (Lr n y ny)
    exact ((S.query ..).mp q).2.2.2)
  have q:LCQuery (M:=M) S.Q S.H c r:=(S.query ..).mpr ⟨hx,cθ,rr,term⟩
  let len:=S.len
  obtainₛ A,ar:=⟪i∈len | ∀n B,n∈w→rd_entry0_sat_l(n,B,F)→i∈B⟫
  refine ⟨A,(ur A).mpr ⟨fun i ia=>((ar i).mp ia).1,r,rr,q,?_⟩,ar⟩
  intro i ii e b V at' rv
  obtain ⟨s⟩:=S.stage i ii
  obtain ⟨_,_,eq⟩:=stamped_at_unique C S.hf.1 at' s.at'
  have sq:=((s.query r).mp (eq ▸ rv)).2
  have st:=((S.query ..).mp sq).2.2.2
  refine (ar i).mpr ⟨ii,?_⟩
  intro n B nw nb
  obtain ⟨y,yr,ny⟩:=LfR.2.2 n nw
  obtain ⟨A,na,_,_,read⟩:=(sat ..).mp (Lr n y ny)
  obtain rfl:=ff.1.2 n B A nb na
  have yt:LCAllTest (M:=M) w R Ar J S.B s.pre s.c y:=(conj ..).mp st n nw y ny
  have yq:LCQuery (M:=M) S.Q s.pre s.c y:=(S.query ..).mpr ⟨fixed_prefix_in C S ii s,s.cθ,yr,yt⟩
  exact read i ii s.e s.c s.U s.at' ((s.query y).mpr ⟨yr,yq⟩)

theorem reflection_filter_cc {φ:UnarySchema 3} {D θ R w Ar J c U:M.Domain}
    (S:FixedReflection C φ D θ R w Ar J) (real:Baire_d I w R)
    (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (cθ:M.mem c θ)
    (ur:∀A,M.mem A U↔M.MemberSubset A S.len∧LCRefLarge (M:=M) S.Q S.H c S.len R A):
    Cc_d w S.len U:=by
  intro F fn
  obtain ⟨A,au,ar⟩:=reflection_filter_countable C S real prod inj cθ ur (fn0_function_l K fn)
  obtain ⟨i,ii,ia⟩:=reflection_filter_proper C S cθ ((ur A).mp au).2
  exact ⟨i,ii,((ar i).mp ia).2⟩

#print axioms reflection_filter_set
#print axioms reflection_filter_countable
#print axioms reflection_filter_cc
end UltimateL.RouteCol.LCFD
