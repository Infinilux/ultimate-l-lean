import ColumnZhuEarlierTraceFormula
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

def ZhuEarlierForce (P L b p τ a:M.Domain):Prop:=
  ZhuStableForce zhuEarlierTraceFormula P L b p τ a b b

include Z in
theorem zhu_stable_force_strengthen (φ:Formula 1 4)(cl:φ.FreeClosed)
    {P L b p τ a β X q:M.Domain}(O:Cond_order_d M P L P)(bp:M.mem b P)
    (pp:M.mem p P)(nt:Name_d M P τ)(qp:Below_d M P L P q p)
    (h:ZhuStableForce φ P L b p τ a β X):
    ZhuStableForce φ P L b q τ a β X:=by
  obtain ⟨nB,nX,nA,cB,cX,cA,force⟩:=h
  let ρ:Env M 4:=⟨fun i=>[nB,nX,nA,τ].get i,fun _=>τ⟩
  let η:Env M 4:=⟨ρ.bound,fun _=>P⟩
  have named i:Name_d M P (ρ.bound i):=Fin.cases (check_name_l M (check_range_l M Z) bp cB)
    (Fin.cases (check_name_l M (check_range_l M Z) bp cX) (Fin.cases
      (check_name_l M (check_range_l M Z) bp cA) (Fin.cases nt (fun i=>i.elim0)))) i
  have all (t:Term 4):Name_d M P (t.eval ρ):=by
    cases t with
    | free _=>exact nt
    | bound i=>exact named i
  have f:Forces_d M P L P φ ρ p:=(forces_env_l Z.1 φ cl η ρ (fun _=>rfl) p).mp force
  have l:Forces_d M P L P φ ρ q:=(forces_regular_l O Z φ ρ all).1 p q pp qp f
  exact ⟨nB,nX,nA,cB,cX,cA,(forces_env_l Z.1 φ cl ρ η (fun _=>rfl) q).mp l⟩

include Z in
/-- Refine BEFORE minimizing: one genuine original good-order
generic is sufficient. It gives an actual condition forcing the
earlier-coverage formula. Its common strengthening with the actual
successful condition becomes the fixed p0 of the continuation. -/
theorem zhu_stable_earlier_refine (d:ZhuStableDeck M){G:M.Domain→Prop}
    (s:ZhuTraceGenericDeck Z d G){p β X:M.Domain}
    (pp:M.mem p d.P)(pg:G p)
    (least:ZhuStableLeast zhuCertTraceFormula d.P d.L d.b p d.τ d.a d.R d.x d.f d.g β X)
    (earlier:∀r a,ZhuJointCertDeck.Hit (preserves_zf_l d.order Z s.gen) s.cert r a→
      ∀b,(extension_l M Z d.P d.L d.P G).mem b a→
        ∃s0,ZhuJointCertDeck.Hit (preserves_zf_l d.order Z s.gen) s.cert s0 b):
    ∃p0 γ B,M.mem p0 d.P∧G p0∧
      ZhuStableLeast zhuCertTraceFormula d.P d.L d.b p0 d.τ d.a d.R d.x d.f d.g γ B∧
      ZhuEarlierForce d.P d.L d.b p0 d.τ d.a:=by
  let E:=extension_l M Z d.P d.L d.P G
  let ZE:=preserves_zf_l d.order Z s.gen
  have bg:=s.gen.upward p d.b pg d.bp (d.top p pp)
  obtain ⟨nb,bc,_,_⟩:=zf_check_l M Z d.bp d.b
  obtain ⟨na,ac,_,_⟩:=zf_check_l M Z d.bp d.a
  let ρ:Env M 4:=⟨fun i=>[nb,nb,na,d.τ].get i,fun _=>d.P⟩
  let η:Env E 4:=⟨fun i=>[s.e.map d.b,s.e.map d.b,s.e.map d.a,s.cert.y].get i,fun _=>s.e.map d.P⟩
  have vals i:Qval_d M d.P d.L d.P G (ρ.bound i) (η.bound i):=
    Fin.cases (vp_checked_value Z d.order s.gen bg s.e s.ground bc)
      (Fin.cases (vp_checked_value Z d.order s.gen bg s.e s.ground bc)
        (Fin.cases (vp_checked_value Z d.order s.gen bg s.e s.ground ac)
          (Fin.cases s.uv (fun i=>i.elim0)))) i
  have tr:Formula.satisfies η zhuEarlierTraceFormula:=(zhu_earlier_trace_frame_read ZE s.frame s.packet _).mpr earlier
  obtain ⟨q,qg,qf⟩:=(forcing_closed_truth_l Z d.order s.gen zhuEarlierTraceFormula zhuEarlierTraceFormula_closed ρ η vals).mpr tr
  have cov:ZhuEarlierForce d.P d.L d.b q d.τ d.a:=⟨nb,nb,na,bc,bc,ac,qf⟩
  obtain ⟨p0,p0g,p0p,p0q⟩:=s.gen.directed p q pg qg
  have p0P:=(s.gen.proper p0 p0g).1
  have ne: p0≠d.P:=(s.gen.proper p0 p0g).2
  have src:ZhuStableForce zhuCertTraceFormula d.P d.L d.b p0 d.τ d.a β X:=
    zhu_stable_force_strengthen Z _ zhuCertTraceFormula_closed d.order d.bp pp d.nt ⟨p0P,ne,p0p⟩ least.1.2.2
  obtain ⟨γ,B,l⟩:=zhu_stable_min_exists Z zhuCertTraceFormula zhuCertTraceFormula_closed
    (show ZhuStableCandidate zhuCertTraceFormula d.P d.L d.b p0 d.τ d.a d.R d.x d.f d.g β X from
      ⟨least.1.1,least.1.2.1,src⟩)
  exact ⟨p0,γ,B,p0P,p0g,l,zhu_stable_force_strengthen Z _ zhuEarlierTraceFormula_closed d.order d.bp
    (s.gen.proper q qg).1 d.nt ⟨p0P,ne,p0q⟩ cov⟩

#print axioms zhu_stable_force_strengthen
#print axioms zhu_stable_earlier_refine
end UltimateL.RouteCol
