import UBEffectiveRankedIteration
import UBDerivedHCPair
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 3500000

include Z in
/-- The literal row certificate can be chosen HC and inside the same fixed
rank as the complete iteration table; no variable high rank enters. -/
theorem eff_iter_row_packet {w A S C δ V B F a Y:M.Domain}
    (hw:M.IsOmega w)(trA:M.TransitiveSet A)(trC:M.TransitiveSet C)
    (cc:M.CardinalLessOrEqual J C w)(ss:M.MemberSubset S C)
    (pow:M.IsPowerSetOf B C)(ff:M.IsSetFunctionFromTo J F A B)(fh:HCActual w F)
    (fr:∀a Y,Rd_entry_d a Y F↔M.mem a A∧Rd_iter_d S a Y)
    (lim:M.IsLimitOrdinal δ)(vr:V_d J δ V)(fv:M.mem F V)(cv:M.mem C V)
    (ay:Rd_entry_d a Y F):
    ∃ G W,HCActual w G ∧ HCActual w W ∧ M.mem G V ∧ M.mem W V ∧
      M.IsRestrictionOf J G F a ∧
      rd_iter_op_s.matrix_binary.toBinarySchema.denote ((rd_seed_env_l S).push G) Y W:=by
  have aa:=ff.input_mem_of_pairMember ay
  obtain ⟨G,grel,op,gread⟩:=rc_value_equation_l P rd_iter_op_s (rd_seed_env_l S)
    (rd_iter_op_unique_l K S) ((fr a Y).mp ay).2
  have restr : M.IsRestrictionOf J G F a:=⟨grel,fun i b=> (gread i b).trans
    ⟨fun ⟨ia,le⟩=>⟨ia,(fr i b).mpr ⟨trA a aa i ia,le⟩⟩,
      fun ⟨ia,ib⟩=>⟨ia,((fr i b).mp ib).2⟩⟩⟩
  have gs:M.MemberSubset G F:=by
    intro p pg
    obtain ⟨i,b,pair⟩:=grel p pg
    obtain ⟨q,qpr,qF⟩:=((restr.2 i b).mp ⟨p,pair,pg⟩).2
    exact (kpair_unique_l M Z.1 qpr pair) ▸ qF
  have gh:=vp_hc_subset Z hw fh gs
  have gv:=v_subset_mem_l J vr fv gs
  obtain ⟨R,U,H,rr,uu,hs,step⟩:=(rd_iter_op_sat_l K S G Y).mp op
  have rud:=rd_v_limit_closed_l Z lim vr
  have rv:=rud .range G G G gv gv gv R rr
  have uv:=rud .union R R R rv rv rv U uu
  have us:M.MemberSubset U C:=by
    intro x xu
    obtain ⟨b,br,xb⟩:=(uu x).mp xu
    obtain ⟨i,ib⟩:=(rr b).mp br
    exact (pow b).mp (ff.output_mem_of_pairMember ((restr.2 i b).mp ib).2) x xb
  have hsub:M.MemberSubset H C:=fun x xh=>((hs x).mp xh).elim (ss x) (us x)
  have hv:=v_subset_mem_l J vr cv hsub
  have rh:HCActual w R:=by
    obtain ⟨T,h,tr,gt,hf,inj⟩:=gh
    have fI:M.IsSetInjectionFromTo J h T w:=⟨fn0_function_l K hf,fun x y n xn yn=>inj x
      (hf.bound_l xn).1 y (hf.bound_l yn).1 n (hf.bound_l xn).2 xn yn⟩
    exact gh_counted_subset Z hw tr ⟨h,fI⟩ (fun b br=>by
      obtain ⟨i,ib⟩:=(rr b).mp br
      exact (rd_entry_transitive_l tr gt ib).2)
  have uh:HCActual w U:=gh_counted_subset Z hw trC cc us
  have hh:HCActual w H:=gh_counted_subset Z hw trC cc hsub
  obtainₛ Q,qr:=⟪{R,U}⟫
  have qv:=ZF.v_doubleton_mem_l Z J lim vr rv uv qr
  have qh:=vp_hc_unordered_pair_zf Z hw rh uh qr
  obtain ⟨W,wv,wr⟩:=rd_insert_closed_l K rud qv hv
  obtainₛ B',bp:=⟪{Q,H}⟫
  have bh:=vp_hc_unordered_pair_zf Z hw qh hh bp
  have wh:HCActual w W:=by
    obtain ⟨T,h,tr,bt,hf,inj⟩:=bh
    have fI:M.IsSetInjectionFromTo J h T w:=⟨fn0_function_l K hf,fun x y n xn yn=>inj x
      (hf.bound_l xn).1 y (hf.bound_l yn).1 n (hf.bound_l xn).2 xn yn⟩
    have qt:=tr B' bt Q ((bp Q).mpr (.inl rfl))
    have ht:=tr B' bt H ((bp H).mpr (.inr rfl))
    exact gh_counted_subset Z hw tr ⟨h,fI⟩ (fun x xw=>((wr x).mp xw).elim (tr Q qt x) (fun e=>e.symm▸ht))
  refine ⟨G,W,gh,wh,gv,wv,restr,?_⟩
  change rd_iter_op_s.matrix.toUnarySchema.denote (((rd_seed_env_l S).push G).push Y) W
  apply (UnarySchema.denote_iff rd_iter_op_s.matrix.toUnarySchema _ _).mpr
  change Formula.satisfies _ (Formula.existsMem .newest (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (rd_graph_m .range (.bound 5) (.bound 5) (.bound 5) (.bound 2))
        (.conj (rd_graph_m .union (.bound 2) (.bound 2) (.bound 2) (.bound 1))
          (.conj (join0_m .newest (.bound 6) (.bound 1)) (rd_step_m .newest (.bound 4))))))))
  simp only [Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    rd_graph_sat_l K,join0_sat_l,rd_step_sat_l K]
  exact ⟨R,(wr R).mpr (.inl ((qr R).mpr (.inl rfl))),U,(wr U).mpr (.inl ((qr U).mpr (.inr rfl))),
    H,(wr H).mpr (.inr rfl),rr,uu,hs,step⟩

#print axioms eff_iter_row_packet
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
