import ColumnZhuActualTraceBody

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
/-- One actual successful query in one genuine generic extension
supplies a fixed old condition p0 and checked ordinal β. Minimizing
only after p0 is fixed gives the true stable named source. -/
theorem zhu_actual_stable_start (d:ZhuStableDeck M){G:M.Domain→Prop}
    (s:ZhuTraceGenericDeck Z d G){X:M.Domain}
    (fixed:ZhuFixedWitness X d.R d.x d.f d.g)
    (hit:∃a,(extension_l M Z d.P d.L d.P G).IsOrdinal a∧
      ZhuTraceFrame.Body (preserves_zf_l d.order Z s.gen) s.frame a (s.e.map X)):
    ∃p β B,M.mem p d.P∧G p∧ZhuStableLeast zhuCertTraceFormula d.P d.L d.b p d.τ d.a d.R d.x d.f d.g β B:=by
  let N:=extension_l M Z d.P d.L d.P G
  let V:=preserves_zf_l d.order Z s.gen
  obtain ⟨q,qg⟩:=s.gen.inhabited
  have bg:=s.gen.upward q d.b qg d.bp (d.top q (s.gen.proper q qg).1)
  obtain ⟨a,oa,hit⟩:=hit
  obtain ⟨h,hc,_,_,ho⟩:=check_map_ordinals_l d.order Z s.gen qg
  obtain ⟨β,ob,hβ⟩:=(ho a).mp oa
  have vg: Gval_d M d.P d.L d.P G β (h β):=(gval_check_map_l d.order Z s.gen qg h hc β (h β)).mpr rfl
  have be:s.e.map β=a:=((s.ground β).unique_l d.order Z s.gen vg).trans hβ
  obtain ⟨nb,nbc,_,_⟩:=zf_check_l M Z d.bp β
  obtain ⟨nx,nxc,_,_⟩:=zf_check_l M Z d.bp X
  obtain ⟨na,nac,_,_⟩:=zf_check_l M Z d.bp d.a
  let ρ:Env M 4:=⟨fun i=>[nb,nx,na,d.τ].get i,fun _=>d.P⟩
  let η:Env N 4:=⟨fun i=>[s.e.map β,s.e.map X,s.e.map d.a,s.cert.y].get i,fun _=>s.e.map d.P⟩
  have vals i:Qval_d M d.P d.L d.P G (ρ.bound i) (η.bound i):=
    Fin.cases (vp_checked_value Z d.order s.gen bg s.e s.ground nbc)
      (Fin.cases (vp_checked_value Z d.order s.gen bg s.e s.ground nxc)
        (Fin.cases (vp_checked_value Z d.order s.gen bg s.e s.ground nac)
          (Fin.cases s.uv (fun i=>i.elim0)))) i
  have truth:Formula.satisfies η zhuCertTraceFormula:=(zhu_trace_frame_read V s.frame s.packet _).mpr (be.symm▸hit)
  obtain ⟨p,pg,force⟩:=(forcing_closed_truth_l Z d.order s.gen zhuCertTraceFormula zhuCertTraceFormula_closed ρ η vals).mpr truth
  have stable:ZhuStableForce zhuCertTraceFormula d.P d.L d.b p d.τ d.a β X:=⟨nb,nx,na,nbc,nxc,nac,force⟩
  have start:ZhuStableCandidate zhuCertTraceFormula d.P d.L d.b p d.τ d.a d.R d.x d.f d.g β X:=⟨ob,fixed,stable⟩
  obtain ⟨γ,B,least⟩:=zhu_stable_min_exists Z zhuCertTraceFormula zhuCertTraceFormula_closed start
  exact ⟨p,γ,B,(s.gen.proper p pg).1,pg,least⟩

#print axioms zhu_actual_stable_start
end UltimateL.RouteCol
