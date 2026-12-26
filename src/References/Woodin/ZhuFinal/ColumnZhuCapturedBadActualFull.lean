import ColumnZhuEvalActualBad
import ColumnZhuActualRelationUnion

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The selected bad local generic and its named real both occur
literally in the actual well-founded evaluated model.  The old
source collapse is precisely the restriction of the capturing
hull's original collapse; no arbitrary generic covering is used. -/
theorem zhu_captured_bad_actual_full
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {φ : Formula 1 4} (hc : φ.FreeClosed)
    {χ V X Q T σ a D b HF : M.Domain}
    (inc : ∀q,q∈zhuBadQueries φ hc→q∈Φ)
    (xt : M.TransitiveSet X) (XX : M.mem X S.X)
    (bg : M.mem b S.G) (un : M.IsUnionOf X b)
    (bad : ∀t,M.mem t b→ZhuBadShell Z φ hc w χ V X Q T σ a D t)
    (pins : ∀i : Fin 9,M.mem (([w,χ,V,X,Q,T,σ,a,D]:List M.Domain).get i) S.X)
    (rankPins : ∀i : Fin 9,M.mem (([w,χ,V,X,Q,T,σ,a,D]:List M.Domain).get i) S.rankCarrier)
    (xrank : ∀t,M.MemberSubset t X→M.mem t S.rankCarrier)
    (hf : V_d I w HF) (hfX : M.mem HF S.X) :
    ∃ t B F w' k V' Q' T' σ' a' e L G x,
      M.mem t b∧Sp_inter_d X S.X t∧M.mem G S.U∧M.mem x S.U∧
      Rd_entry_d X B S.F0∧(∀u v,Rd_entry_d u v F↔M.mem u t∧Rd_entry_d u v S.F0)∧
      M.MemberSubset B S.E∧
      Rd_entry_d w w' F∧Rd_entry_d χ k F∧Rd_entry_d V V' F∧Rd_entry_d Q Q' F∧
      Rd_entry_d T T' F∧Rd_entry_d σ σ' F∧Rd_entry_d a a' F∧
      ZhuBadMarkedWitness Z φ hc B e L w' Q' T' σ' a' D G x∧M.mem G S.E∧M.mem x S.E∧
      M.CardinalLessOrEqual I B w∧M.TransitiveSet B∧M.MemberSubset G B := by
  obtain ⟨t,tb,tE,trace⟩ := S.captured_bad_point CM hw bg un
  let ρ : Env M 10 := ⟨fun i=>[w,χ,V,X,Q,T,σ,a,D,t].get i,fun _=>w⟩
  have rE : ∀i,M.mem (ρ.bound i) S.E := by
    intro i
    refine Fin.cases (S.XE _ (pins 0)) (fun i=>?_) i
    refine Fin.cases (S.XE _ (pins 1)) (fun i=>?_) i
    refine Fin.cases (S.XE _ (pins 2)) (fun i=>?_) i
    refine Fin.cases (S.XE _ (pins 3)) (fun i=>?_) i
    refine Fin.cases (S.XE _ (pins 4)) (fun i=>?_) i
    refine Fin.cases (S.XE _ (pins 5)) (fun i=>?_) i
    refine Fin.cases (S.XE _ (pins 6)) (fun i=>?_) i
    refine Fin.cases (S.XE _ (pins 7)) (fun i=>?_) i
    refine Fin.cases (S.XE _ (pins 8)) (fun i=>?_) i
    exact Fin.cases tE (fun i=>i.elim0) i
  have rV : ∀i,M.mem (ρ.bound i) S.rankCarrier := by
    intro i
    refine Fin.cases (rankPins 0) (fun i=>?_) i
    refine Fin.cases (rankPins 1) (fun i=>?_) i
    refine Fin.cases (rankPins 2) (fun i=>?_) i
    refine Fin.cases (rankPins 3) (fun i=>?_) i
    refine Fin.cases (rankPins 4) (fun i=>?_) i
    refine Fin.cases (rankPins 5) (fun i=>?_) i
    refine Fin.cases (rankPins 6) (fun i=>?_) i
    refine Fin.cases (rankPins 7) (fun i=>?_) i
    refine Fin.cases (rankPins 8) (fun i=>?_) i
    exact Fin.cases (xrank t (fun u ut=>((trace u).mp ut).2)) (fun i=>i.elim0) i
  obtain ⟨G,x,gE,xE,mark⟩ := zhu_eval_actual_bad CM S hc inc ρ rE rV (bad t tb)
  obtain ⟨_,count,B,F,w',k,V',Q',T',σ',a',e,L,⟨tr,iso⟩,ww,kk,vv,qq,tt,ss,aa,wit⟩ := mark
  obtain ⟨B0,_,edge⟩ := S.F0iso.function.2.1 X XX
  obtain ⟨F0,map,fr⟩ := zhu_old_rank_map CM xt trace S.F0iso S.W0tr edge
  obtain ⟨tr',iso'⟩ := zhu_old_map_iff.mp map
  obtain ⟨be,fe⟩ := mc_map_unique_l (ZF.models_kpi_l Z) iso.toMc_map_d iso' tr tr'
  subst B
  subst F
  let hn : Nonempty {x // M.mem x S.H} := ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩
  have ws : M.MemberSubset w S.E := fun n nw=>S.XE _ 
    (mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw)
  obtain ⟨bE,_,bcount⟩ := zhu_eval_old_map CM hw S.reg S.above S.hereditary hn S.EH S.witness tE count map
  have bs := zhu_eval_counted_members CM hw S.reg S.above S.hereditary hn S.EH S.witness
    (S.XE _ S.omegaIn) ws bE bcount
  have wit' := wit
  obtain ⟨_,_,_,qB,_,_,_,_,_,_,_,_,_,_,_,gg,_,_,rx,_,_⟩ := wit'
  have gs : M.MemberSubset G B0 := fun p hp=>tr' _ qB _ (gg.proper p hp).1
  obtain ⟨G0,GU,ge⟩ := S.FUiso.function.2.1 G gE
  have eqG := mc_fixed_subset_l (ZF.models_kpi_l Z) tr' bs gs ((S.FUread G G0).mp ge).2
  obtain ⟨v,_,wv⟩ := S.F0iso.function.2.1 w S.omegaIn
  have ordFix := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z))
    (fun n nw=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw)
    (fun _ h=>h) ((S.F0read w v).mp wv).2
  have wEq : w'=w := (S.F0iso.function.2.2 w S.omegaIn w' ((S.F0iso.function.bound_l ((fr w w').mp ww).2).2)
    v ((S.F0iso.function.bound_l wv).2) ((fr w w').mp ww).2 wv).trans ordFix.symm
  have xrel : ZhuNatRelation w x := by
    intro p hp
    obtain ⟨n,nw,m,mw,pp⟩ := (wEq ▸ rx : Fn0_d w w x).1 p hp
    exact ⟨n,nw,m,mw,pp⟩
  have xu := S.natural_relation_to_U CM hw hf hfX xE xrel
  exact ⟨t,B0,F0,w',k,V',Q',T',σ',a',e,L,G,x,tb,trace,eqG.symm▸GU,xu,edge,fr,
    bs,ww,kk,vv,qq,tt,ss,aa,wit,gE,xE,bcount,tr',gs⟩

#print axioms zhu_captured_bad_actual_full
end UltimateL.RouteCol
