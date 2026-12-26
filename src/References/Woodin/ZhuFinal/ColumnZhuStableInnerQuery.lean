import ColumnZhuUpperOriginalStable
import ColumnZhuStableQuery
import UBEffectiveNamedSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

/-- Canonical analytic forcing on the LITERAL old real universe,
not the ambient model's possibly larger real universe. -/
set_predicate ZhuStablePosetRead / zhuStablePosetRead_m (w R H F NP idx one Q V τ) in M using Z,J,Z.1 :=
  ⟪(∀T,T∈Q↔EffAnalyticOnly(w,R,H,F,NP,T)∧EffOldTreeCode(w,R,F,idx,one,T))∧
    Formula.satisfies_isRelation_iff(V)∧
    (∀T U,rd_entry0_sat_l(T,U,V)↔T∈Q∧U∈Q∧EffAnalyticIncl(R,F,NP,T,U))∧
    name_sat_l(Q,τ)∧
    (∀s T,entry_sat_l(s,T,τ)↔T∈Q∧∃n v k,kpair0_sat_l(k,n,v)∧check_sat_l(F,k,s)∧EffDigitVote(w,R,F,NP,T,n,v))⟫

def zhuStableTraceSlots (a:Fin 18→M.Domain)(R:M.Domain):Fin 11→M.Domain:=
  fun i=>[a 0,a 1,a 2,R,a 7,a 8,a 9,a 10,a 11,a 12,a 13].get i

def zhuInnerTraceTerms:Fin 11→Term 25:=fun i=>
  ([.bound 0,.bound 1,.bound 2,.bound 22,.bound 7,.bound 8,.bound 9,.bound 10,
    .bound 11,.bound 12,.bound 13]:List (Term 25)).get i

def zhuInnerQueryTerms:Fin 11→Term 25:=fun i=>
  ([.bound 18,.bound 19,.bound 3,.bound 14,.bound 20,.bound 21,.bound 22,.bound 15,.bound 16,.bound 17,.bound 24]:List (Term 25)).get i

theorem zhuInnerTraceTerms_closed:∀i,(zhuInnerTraceTerms i).freeSupport=[]:=by decide
theorem zhuInnerQueryTerms_closed:∀i,(zhuInnerQueryTerms i).freeSupport=[]:=by decide

/-- Actual continuation-inner query: R*, fixed eighteen-field
deck and queried real u. The name and all analytic conditions are
recomputed from the literal R*, while p0 and cert data are checked. -/
noncomputable def zhuStableInnerFormula:Formula 1 3:=
  rt_exists_m 22 (.conj
    (rt_tuple0_m (fun i:Fin 18=>.bound ⟨i.val,by omega⟩) (.bound 23))
    (.conj (zhuStablePosetRead_m (.bound 0) (.bound 22) (.bound 1) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 18) (.bound 19) (.bound 20))
      (.conj (rt_tuple0_m zhuInnerTraceTerms (.bound 21))
        ((zhuStableQueryFormula zhuCertTraceFormula).bind zhuInnerQueryTerms))))

theorem zhuStableInnerFormula_closed:zhuStableInnerFormula.FreeClosed:=
  (rt_exists_closed_l _).mpr
    ⟨rt_tuple0_closed_l _ _ (fun _=>rfl) rfl,
      zhuStablePosetRead_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      rt_tuple0_closed_l _ _ zhuInnerTraceTerms_closed rfl,
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ zhuInnerQueryTerms_closed _).mpr
        (zhuStableQueryFormula_closed _ zhuCertTraceFormula_closed)⟩

def zhuInnerRead (a:Fin 18→M.Domain)(R Q V τ pack u:M.Domain):Prop:=
  ZhuStablePosetRead Z (a 0) R (a 1) (a 3) (a 4) (a 5) (a 6) Q V τ∧
  Rt_tuple_d (zhuStableTraceSlots a R) pack∧
  Formula.satisfies (⟨fun i=>[Q,V,a 3,a 14,τ,pack,R,a 15,a 16,a 17,u].get i,fun _=>Q⟩:Env M 11)
    (zhuStableQueryFormula zhuCertTraceFormula)

include Z in
theorem zhuStableInnerFormula_read (ρ:Env M 3):
    Formula.satisfies ρ zhuStableInnerFormula↔
      ∃a:Fin 18→M.Domain, Rt_tuple_d a (ρ.bound 1)∧
        ∃Q V τ pack,zhuInnerRead Z a (ρ.bound 0) Q V τ pack (ρ.bound 2):=by
  rw [zhuStableInnerFormula,rt_exists_sat_l]
  constructor
  · rintro ⟨a,yes⟩
    let η:=rt_push_d ρ 22 a
    let v:Fin 18→M.Domain:=fun i=>a ⟨i.val,by omega⟩
    have new (i:Fin 22):(.bound ⟨i.val,by omega⟩:Term 25).eval η=a i:=rt_push_new_l ρ a i
    have old (i:Fin 3):(.bound ⟨22+i.val,by omega⟩:Term 25).eval η=ρ.bound i:=rt_push_old_l ρ a i
    have o0:(.bound 22:Term 25).eval η=ρ.bound 0:=old 0
    have o1:(.bound 23:Term 25).eval η=ρ.bound 1:=old 1
    have o2:(.bound 24:Term 25).eval η=ρ.bound 2:=old 2
    have n0:(.bound 0:Term 25).eval η=a 0:=new 0
    have n1:(.bound 1:Term 25).eval η=a 1:=new 1
    have n3:(.bound 3:Term 25).eval η=a 3:=new 3
    have n4:(.bound 4:Term 25).eval η=a 4:=new 4
    have n5:(.bound 5:Term 25).eval η=a 5:=new 5
    have n6:(.bound 6:Term 25).eval η=a 6:=new 6
    have n18:(.bound 18:Term 25).eval η=a 18:=new 18
    have n19:(.bound 19:Term 25).eval η=a 19:=new 19
    have n20:(.bound 20:Term 25).eval η=a 20:=new 20
    have n21:(.bound 21:Term 25).eval η=a 21:=new 21
    have deck : (fun i:Fin 18=>(.bound ⟨i.val,by omega⟩:Term 25).eval η)=v:=funext fun i=>new ⟨i.val,by omega⟩
    change Formula.satisfies η _ at yes
    rw [Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,deck,o1,Formula.satisfies_conj_iff] at yes
    refine ⟨v,yes.1,a 18,a 19,a 20,a 21,?_⟩
    unfold zhuInnerRead
    have h:=yes.2
    rw [zhuStablePosetRead_sat_l Z,Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,Formula.satisfies_bind] at h
    -- All finite parameter reads are literal in the same environment.
    have tr : (fun i=>(zhuInnerTraceTerms i).eval η)=zhuStableTraceSlots v (ρ.bound 0):=by
      funext i
      -- literal finite trace packet read
      exact Fin.cases (motive:=fun k:Fin 11=>(zhuInnerTraceTerms k).eval η=zhuStableTraceSlots v (ρ.bound 0) k) (new (0:Fin 22)) (Fin.cases (new (1:Fin 22)) (Fin.cases (new (2:Fin 22)) (Fin.cases (o0) (Fin.cases (new (7:Fin 22)) (Fin.cases (new (8:Fin 22)) (Fin.cases (new (9:Fin 22)) (Fin.cases (new (10:Fin 22)) (Fin.cases (new (11:Fin 22)) (Fin.cases (new (12:Fin 22)) (Fin.cases (new (13:Fin 22)) (fun i=>i.elim0))))))))))) i
    have qo:(Definitional.Env.substitute η zhuInnerQueryTerms).bound=
        (fun i:Fin 11=>[a 18,a 19,v 3,v 14,a 20,a 21,ρ.bound 0,v 15,v 16,v 17,ρ.bound 2].get i):=by
      funext i
      -- literal finite query deck read
      exact Fin.cases (motive:=fun k:Fin 11=>(Definitional.Env.substitute η zhuInnerQueryTerms).bound k=([a 18,a 19,v 3,v 14,a 20,a 21,ρ.bound 0,v 15,v 16,v 17,ρ.bound 2]:List M.Domain).get k) (new (18:Fin 22)) (Fin.cases (new (19:Fin 22)) (Fin.cases (new (3:Fin 22)) (Fin.cases (new (14:Fin 22)) (Fin.cases (new (20:Fin 22)) (Fin.cases (new (21:Fin 22)) (Fin.cases (o0) (Fin.cases (new (15:Fin 22)) (Fin.cases (new (16:Fin 22)) (Fin.cases (new (17:Fin 22)) (Fin.cases (o2) (fun i=>i.elim0))))))))))) i
    rw [tr,n21] at h
    refine ⟨?_,h.2.1,(Formula.closed_env_l _ (zhuStableQueryFormula_closed _ zhuCertTraceFormula_closed) qo).mp h.2.2⟩
    change ZhuStablePosetRead Z (a 0) (ρ.bound 0) (a 1) (a 3) (a 4) (a 5) (a 6) (a 18) (a 19) (a 20)
    rw [n0,o0,n1,n3,n4,n5,n6,n18,n19,n20] at h
    exact h.1
  · rintro ⟨v,pack,Q,V,τ,trace,law⟩
    let a:Fin 22→M.Domain:=fun i=>if hi:i.val<18 then v ⟨i.val,hi⟩ else
      ([Q,V,τ,trace]:List M.Domain).get ⟨i.val-18,by change i.val-18<4; omega⟩
    let η:=rt_push_d ρ 22 a
    have new (i:Fin 22):(.bound ⟨i.val,by omega⟩:Term 25).eval η=a i:=rt_push_new_l ρ a i
    have old (i:Fin 3):(.bound ⟨22+i.val,by omega⟩:Term 25).eval η=ρ.bound i:=rt_push_old_l ρ a i
    have va (i:Fin 18):a ⟨i.val,by omega⟩=v i:=dite_eq_left i.isLt
    have a18:a 18=Q:=rfl
    have a19:a 19=V:=rfl
    have a20:a 20=τ:=rfl
    have a21:a 21=trace:=rfl
    have o0:(.bound 22:Term 25).eval η=ρ.bound 0:=old 0
    have o1:(.bound 23:Term 25).eval η=ρ.bound 1:=old 1
    have o2:(.bound 24:Term 25).eval η=ρ.bound 2:=old 2
    have n0:(.bound 0:Term 25).eval η=a 0:=new 0
    have n1:(.bound 1:Term 25).eval η=a 1:=new 1
    have n3:(.bound 3:Term 25).eval η=a 3:=new 3
    have n4:(.bound 4:Term 25).eval η=a 4:=new 4
    have n5:(.bound 5:Term 25).eval η=a 5:=new 5
    have n6:(.bound 6:Term 25).eval η=a 6:=new 6
    have n18:(.bound 18:Term 25).eval η=a 18:=new 18
    have n19:(.bound 19:Term 25).eval η=a 19:=new 19
    have n20:(.bound 20:Term 25).eval η=a 20:=new 20
    have n21:(.bound 21:Term 25).eval η=a 21:=new 21
    have deck:(fun i:Fin 18=>(.bound ⟨i.val,by omega⟩:Term 25).eval η)=v:=funext fun i=>(new ⟨i.val,by omega⟩).trans (va i)
    refine ⟨a,?_⟩
    change Formula.satisfies η _
    rw [Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,deck,o1,Formula.satisfies_conj_iff]
    refine ⟨pack,?_⟩
    rw [zhuStablePosetRead_sat_l Z,Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,Formula.satisfies_bind]
    have tr : (fun i=>(zhuInnerTraceTerms i).eval η)=zhuStableTraceSlots v (ρ.bound 0):=by
      funext i
      -- literal finite trace packet read
      exact Fin.cases (motive:=fun k:Fin 11=>(zhuInnerTraceTerms k).eval η=zhuStableTraceSlots v (ρ.bound 0) k) ((new (0:Fin 22)).trans (va (0:Fin 18))) (Fin.cases ((new (1:Fin 22)).trans (va (1:Fin 18))) (Fin.cases ((new (2:Fin 22)).trans (va (2:Fin 18))) (Fin.cases (o0) (Fin.cases ((new (7:Fin 22)).trans (va (7:Fin 18))) (Fin.cases ((new (8:Fin 22)).trans (va (8:Fin 18))) (Fin.cases ((new (9:Fin 22)).trans (va (9:Fin 18))) (Fin.cases ((new (10:Fin 22)).trans (va (10:Fin 18))) (Fin.cases ((new (11:Fin 22)).trans (va (11:Fin 18))) (Fin.cases ((new (12:Fin 22)).trans (va (12:Fin 18))) (Fin.cases ((new (13:Fin 22)).trans (va (13:Fin 18))) (fun i=>i.elim0))))))))))) i
    have qo:(Definitional.Env.substitute η zhuInnerQueryTerms).bound=
        (fun i:Fin 11=>[Q,V,v 3,v 14,τ,trace,ρ.bound 0,v 15,v 16,v 17,ρ.bound 2].get i):=by
      funext i
      -- literal finite query deck read
      exact Fin.cases (motive:=fun k:Fin 11=>(Definitional.Env.substitute η zhuInnerQueryTerms).bound k=([Q,V,v 3,v 14,τ,trace,ρ.bound 0,v 15,v 16,v 17,ρ.bound 2]:List M.Domain).get k) ((new (18:Fin 22)).trans a18) (Fin.cases ((new (19:Fin 22)).trans a19) (Fin.cases ((new (3:Fin 22)).trans (va (3:Fin 18))) (Fin.cases ((new (14:Fin 22)).trans (va (14:Fin 18))) (Fin.cases ((new (20:Fin 22)).trans a20) (Fin.cases ((new (21:Fin 22)).trans a21) (Fin.cases (o0) (Fin.cases ((new (15:Fin 22)).trans (va (15:Fin 18))) (Fin.cases ((new (16:Fin 22)).trans (va (16:Fin 18))) (Fin.cases ((new (17:Fin 22)).trans (va (17:Fin 18))) (Fin.cases (o2) (fun i=>i.elim0))))))))))) i
    rw [tr,n21,a21]
    refine ⟨?_,law.2.1,
      (Formula.closed_env_l _ (zhuStableQueryFormula_closed _ zhuCertTraceFormula_closed) qo).mpr law.2.2⟩
    have a0:a 0=v 0:=va 0
    have a1:a 1=v 1:=va 1
    have a3:a 3=v 3:=va 3
    have a4:a 4=v 4:=va 4
    have a5:a 5=v 5:=va 5
    have a6:a 6=v 6:=va 6
    rw [n0,o0,n1,n3,n4,n5,n6,n18,n19,n20,a0,a1,a3,a4,a5,a6,a18,a19,a20]
    exact law.1

#print axioms zhuStableInnerFormula_read
end UltimateL.RouteCol
