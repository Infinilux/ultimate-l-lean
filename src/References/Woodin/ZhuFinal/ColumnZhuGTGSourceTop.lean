import ColumnZhuGTGSourceInner
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 8500000
set_option maxRecDepth 6500

include Z in
theorem zhu_gtg_source_inner_actual {a:Fin 18→M.Domain}
    {deck U z Λ Pc Qc β R Q V τ packet X source:M.Domain}
    (dp:Rt_tuple_d a deck)
    (sp:Rt_tuple_d (fun i:Fin 7=>[deck,U,z,Λ,Pc,Qc,β].get i) source)
    (cl:ZhuGTGCertLaw Z U (a 0) z Λ Pc Qc (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13))
    (tl:ZhuGTGTraceLaw Z (a 0) (a 1) (a 2) R (a 3) (a 4) (a 5) (a 6) Q V τ (a 14))
    (pk:Rt_tuple_d (zhuStableTraceSlots a R) packet)
    (least:ZhuStableLeast zhuCertTraceFormula Q V (a 3) (a 14) τ packet R (a 15) (a 16) (a 17) β X)
    (earlier:ZhuEarlierForce Q V (a 3) (a 14) τ packet)
    (frame:EffQFrameLaw Z (a 0) z (a 1) (a 2) (a 3) (a 5) (a 4) (a 6))
    (tests:EffQDenseTests Z (a 0) R (a 1) (a 3) (a 4) Q V)
    (typed:ZhuGTGSourceReals (a 0) R)(free:M.Domain):
    Formula.satisfies (⟨fun i=>[R,source].get i,fun _=>free⟩:Env M 2) zhuGTGSourceInner:=by
  let v:Fin 30→M.Domain:=fun i=>if h:i.val<18 then a ⟨i.val,h⟩ else
    ([U,z,Λ,Pc,Qc,β,deck,Q,V,τ,packet,X]:List M.Domain).get ⟨i.val-18,by change i.val-18<12; omega⟩
  have ve (i:Fin 18):v ⟨i.val,by omega⟩=a i:=dite_eq_left i.isLt
  have dp':Rt_tuple_d (fun i:Fin 18=>v ⟨i.val,by omega⟩) (v 24):=by
    change Rt_tuple_d _ deck
    exact funext ve ▸ dp
  exact (zhuGTGSourceInner_read Z _).mpr ⟨v,dp',sp,cl,tl,pk,least,earlier,frame,tests,typed⟩

attribute [local simp] zhuGTGSourceInner_closed
set_predicate ZhuGTGSourceTop / zhuGTGSourceTop_m (w η packet) in M using Z,Z.1,
    (zhuGTGSourceInner:Formula 1 2),zhuGTGSourceInner_closed :=
  ⟪∃P Q r o s,fp_product_sat_l(w,η,P,Q)∧rp_name_sat_l(w,η,P,r)∧(∀x∈o,⊥)∧
    check_sat_l(o,packet,s)∧force_at_anchor_sat_l(rowₛ[r, s] , P,Q,P,o,r)⟫

include Z in
theorem zhu_gtg_source_top_read {w η packet P Q r o s:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (pr:Fp_product_d Z w η P Q)(rp:Rp_name_d Z w η P r)(ck:Check_d M o packet s):
    ZhuGTGSourceTop Z w η packet↔
      Forces_d M P Q P zhuGTGSourceInner (⟨fun i=>[r,s].get i,fun _=>r⟩:Env M 2) o:=by
  have rowEq:(fun i:Fin 2=>Surface.sp_cons r (Surface.sp_cons s Fin.elim0) i)=(fun i:Fin 2=>[r,s].get i):=
    funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  refine ⟨?_,fun h=>⟨P,Q,r,o,s,pr,rp,empty,ck,
    (forces_env_l Z.1 _ zhuGTGSourceInner_closed _ _ (fun i=>congrFun rowEq.symm i) o).mp h⟩⟩
  rintro ⟨P',Q',r',o',s',pr',rp',empty',ck',h⟩
  have eqP:P'=P:=Z.1.eq_of_same_members _ _ fun p=>(pr'.conditions p).trans (pr.conditions p).symm
  subst P'
  have eqr:r'=r:=rp'.unique_l Z rp
  subst r'
  have eqo:o'=o:=Z.1.eq_of_same_members _ _ fun x=>⟨fun h=>(empty' x h).elim,fun h=>(empty x h).elim⟩
  subst o'
  have eqs:s'=s:=check_unique_l M Z.1 (check_ind_l M Z) o packet s' s ck' ck
  subst s'
  obtain ⟨oP,_⟩:=pr.empty_top_l Z hw empty
  let ρ:Env M 2:=⟨fun i=>[r,s].get i,fun _=>r⟩
  have names (i:Fin 2):Name_d M P (ρ.bound i):=
    Fin.cases rp.name (Fin.cases (check_name_l M (check_range_l M Z) oP ck) (fun i=>i.elim0)) i
  have nt (t:Term 2):Name_d M P (t.eval ρ):=by
    cases t with
    | bound i=>exact names i
    | free i=>exact rp.name
  have order p q (_:M.mem p P) (_:M.mem q P):=(pr'.order p q).trans (pr.order p q).symm
  exact (forces_order_l order Z zhuGTGSourceInner ρ nt o oP).mp
    ((forces_env_l Z.1 _ zhuGTGSourceInner_closed _ _ (fun i=>congrFun rowEq i) o).mp h)

include Z in
/-- One actual continuation product generic with the genuine source
packet suffices for TOP forcing, by the existing canonical Rp
homogeneity theorem. No global preservation of arbitrary formulas
under rank restriction is invoked here. -/
theorem zhu_gtg_source_top_truth {w η U P L r o packet:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo J η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R):
    ZhuGTGSourceTop Z w η packet↔
      Formula.satisfies (⟨fun i=>[R,e.map packet].get i,fun _=>R⟩:
        Env (extension_l M Z P L P G) 2) zhuGTGSourceInner:=by
  obtain ⟨oP,otop⟩:=prod.empty_top_l Z hw empty
  obtain ⟨q,qg⟩:=gen.inhabited
  have og:=gen.upward q o qg oP (otop q (gen.proper q qg).1)
  obtain ⟨s,sc,_,_⟩:=zf_check_l M Z oP packet
  let ρ:Env M 2:=⟨fun i=>[r,s].get i,fun _=>r⟩
  let σ:Env (extension_l M Z P L P G) 2:=⟨fun i=>[R,e.map packet].get i,fun _=>R⟩
  have names i:ρ.bound i=r∨∃a,Check_d M o a (ρ.bound i):=
    Fin.cases (.inl rfl) (Fin.cases (.inr ⟨packet,sc⟩) (fun i=>i.elim0)) i
  have vals i:Qval_d M P L P G (ρ.bound i) (σ.bound i):=
    Fin.cases rv (Fin.cases (vp_checked_value Z (prod.order_l Z) gen og e ground sc) (fun i=>i.elim0)) i
  exact (zhu_gtg_source_top_read Z hw empty prod rp sc).trans
    (rp.top_truth_l Z hw heights.1 prod empty gen zhuGTGSourceInner zhuGTGSourceInner_closed ρ names σ vals)
#print axioms zhu_gtg_source_inner_actual
#print axioms zhu_gtg_source_top_read
#print axioms zhu_gtg_source_top_truth
end UltimateL.RouteCol
