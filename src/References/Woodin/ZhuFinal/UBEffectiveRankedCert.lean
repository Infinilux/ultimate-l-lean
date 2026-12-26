import UBEffectiveRankedIterRow
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable (op:S1_binary 1) in
set_predicate EffIterPick / eff_iter_pick_m (e:assign[1] w V B F a p) in M using op, Z.1 satisfies eff_iter_pick_read :=
  ⟪∃ G∈V, ∃ W∈V, kpair0_sat_l(p,G,W) ∧ HCActual(w,G) ∧ HCActual(w,W) ∧
    res0_sat_l(G,F,a,B) ∧ ∃Y∈B, rd_entry0_sat_l(a,Y,F) ∧ S1_binary.matrix_sat_l(e,G,Y,W)⟫

include Z in
/-- A SINGLE actual countable transitive container of all the rows of the
same iteration graph, bounded by the prescribed fixed native rank. -/
theorem eff_counted_rank_certificate (AC:M.Models ZFC) {w A S C δ V B F:M.Domain}
    (hw:M.IsOmega w)(ordA:M.IsOrdinal A)(ca:M.CardinalLessOrEqual J A w)
    (trC:M.TransitiveSet C)(cc:M.CardinalLessOrEqual J C w)(ss:M.MemberSubset S C)
    (pow:M.IsPowerSetOf B C)(ff:M.IsSetFunctionFromTo J F A B)(fh:HCActual w F)
    (fr:∀a Y,Rd_entry_d a Y F↔M.mem a A∧Rd_iter_d S a Y)
    (lim:M.IsLimitOrdinal δ)(vr:V_d J δ V)(av:M.mem A V)(fv:M.mem F V)(cv:M.mem C V):
    ∃ T,M.MemberSubset T V ∧ M.CardinalLessOrEqual J T w ∧ M.mem S T ∧ M.mem C T ∧
      Rc_cert_d rd_iter_op_s (rd_seed_env_l S) A F T:=by
  let op:=rd_iter_op_s
  let φ:BinarySchema 5:=⟨closedₛ eff_iter_pick_m op (fun _=>.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ:Env M 5:=⟨fun i=>[F,B,V,w,S].get i,fun _=>S⟩
  have reads a p : φ.denote ρ a p ↔ ∃ G,M.mem G V∧∃ W,M.mem W V∧KPair_d M p G W∧
      HCActual w G∧HCActual w W∧Res0_d G F a B∧∃Y,M.mem Y B∧Rd_entry_d a Y F∧
        rd_iter_op_s.matrix_binary.toBinarySchema.denote ((rd_seed_env_l S).push G) Y W:=by
    change Formula.satisfies ((ρ.push a).push p) (eff_iter_pick_m op (fun _=>.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)↔_
    exact (eff_iter_pick_read Z op ((ρ.push a).push p) (fun _=>.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans Iff.rfl
  have total a (aa:M.mem a A):∃p,M.mem p V∧φ.denote ρ a p:=by
    obtain ⟨Y,yb,ay⟩:=ff.2.2 a aa
    obtain ⟨G,W,gh,wh,gv,wv,restr,matrix⟩:=eff_iter_row_packet Z hw ordA.transitive trC cc ss pow ff fh fr lim vr fv cv ay
    obtain ⟨p,pair⟩:=J.total G W
    exact ⟨p,ZF.v_kpair_mem_l Z lim vr gv wv pair,(reads a p).mpr
      ⟨G,gv,W,wv,pair,gh,wh,res0_of_restriction_l K (fn0_of_function_l K ff) restr,Y,yb,ay,matrix⟩⟩
  obtain ⟨h,hf,hr⟩:=ZFC.uniformize_formula_l J AC φ ρ (X:=A) (Y:=V) total
  have ah:HCActual w A:=gh_counted_subset Z hw ordA.transitive ca (fun _ h=>h)
  have ch:HCActual w C:=gh_counted_subset Z hw trC cc (fun _ h=>h)
  have sh:HCActual w S:=gh_counted_subset Z hw trC cc ss
  have hh:HCActual w h:=hc_actual_function AC hw ca hf
    (fun a aa=>gh_counted_subset Z hw ordA.transitive ca (ordA.transitive.memberSubset aa))
    (fun a p ap=>by
      obtain ⟨G,_,W,_,pair,gh,wh,_,_,_,_,_⟩:=(reads a p).mp (hr a p ap)
      exact vp_hc_pair_zf Z hw gh wh pair)
  obtainₛ Q,qp:=⟪{A,F}⟫
  have qh:=vp_hc_unordered_pair_zf Z hw ah fh qp
  obtainₛ Q',qr:=⟪{S,C}⟫
  have q'h:=vp_hc_unordered_pair_zf Z hw sh ch qr
  obtainₛ U,up:=⟪{Q,Q'}⟫
  have uh:=vp_hc_unordered_pair_zf Z hw qh q'h up
  obtainₛ U',ur:=⟪{U,h}⟫
  obtain ⟨T₀,k,tr,ut,kf,ki⟩:=vp_hc_unordered_pair_zf Z hw uh hh ur
  have uT:=tr U' ut U ((ur U).mpr (.inl rfl))
  have hT:=tr U' ut h ((ur h).mpr (.inr rfl))
  have qT:=tr U uT Q ((up Q).mpr (.inl rfl))
  have q'T:=tr U uT Q' ((up Q').mpr (.inr rfl))
  have aT:=tr Q qT A ((qp A).mpr (.inl rfl))
  have fT:=tr Q qT F ((qp F).mpr (.inr rfl))
  have sT:=tr Q' q'T S ((qr S).mpr (.inl rfl))
  have cT:=tr Q' q'T C ((qr C).mpr (.inr rfl))
  obtainₛ T,tt:=⟪x∈T₀ | x∈V⟫
  have vt:=v_transitive_l J vr
  have trT:M.TransitiveSet T:=fun a at' b ba=>(tt b).mpr
    ⟨tr a ((tt a).mp at').1 b ba,vt a ((tt a).mp at').2 b ba⟩
  have small₀:M.IsSetInjectionFromTo J k T₀ w:=⟨fn0_function_l K kf,fun a b i ai bi=>ki a
    (kf.bound_l ai).1 b (kf.bound_l bi).1 i (kf.bound_l ai).2 ai bi⟩
  obtain ⟨i,ii⟩:=ZF.exists_inclusionInjection Z J (fun x xt=>((tt x).mp xt).1)
  have small:=ZF.exists_compositionInjection Z J ii small₀
  have aT':M.mem A T:=(tt A).mpr ⟨aT,av⟩
  have fT':M.mem F T:=(tt F).mpr ⟨fT,fv⟩
  have fnT:Fn0_d A T F:=(fn0_of_function_l K ff).retarget_l (fun a y ay=>(rd_entry_transitive_l trT fT' ay).2)
  refine ⟨T,fun x xt=>((tt x).mp xt).2,small,(tt S).mpr ⟨sT,v_subset_mem_l J vr cv ss⟩,
    (tt C).mpr ⟨cT,cv⟩,trT,aT',fT',ordA.transitive,fnT,?_⟩
  intro a aa
  obtain ⟨p,pv,ap⟩:=hf.2.2 a aa
  obtain ⟨G,gv,W,wv,pair,_,_,res,Y,yb,ay,matrix⟩:=(reads a p).mp (hr a p ap)
  have pt: M.mem p T₀:=(rd_entry_transitive_l tr hT ap).2
  obtain ⟨s,t,hs,ht,hst⟩:=pair
  have st:=tr p pt s ((hst s).mpr (.inl rfl))
  have tT:=tr p pt t ((hst t).mpr (.inr rfl))
  have gt:=tr s st G ((hs G).mpr rfl)
  have wt:=tr t tT W ((ht W).mpr (.inr rfl))
  refine ⟨G,(tt G).mpr ⟨gt,gv⟩,res0_of_restriction_l K fnT (res0_restriction_l K (fn0_of_function_l K ff) res),fun y _ ey=>?_⟩
  have eq:=ff.1.2 a Y y ay ey
  exact ⟨W,(tt W).mpr ⟨wt,wv⟩,eq▸matrix⟩

#print axioms eff_counted_rank_certificate
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
