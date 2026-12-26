import ColumnZhuRankWindowEarlierSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

/-- The genuine rank-adequacy assertion in every countable actual
ZFC model, expressed as a finite formula in the same marked
environment. The lower model is an ACTUAL inaccessible rank. -/
theorem zhu_rank_window_earlier_countable (ρ:Env M 32)
    (cnt:∃f:Nat→M.Domain,Function.Surjective f)
    (hw:M.IsOmega (ρ.bound 0))(wm:M.mem (ρ.bound 0) (ρ.bound 30))
    (reg:M.IsRegularCardinal I (ρ.bound 30))(str:M.IsStrongLimitCardinal I (ρ.bound 30))
    (rank:V_d I (ρ.bound 30) (ρ.bound 31))
    (pins:∀i:Fin 30,M.mem (ρ.bound ⟨i.val,by omega⟩) (ρ.bound 31))
    (hc:Formula.satisfies ρ zhuWinCert)(ht:Formula.satisfies ρ zhuWinTrace)
    (hp:Formula.satisfies ρ zhuWinPack)(hl:Formula.satisfies ρ zhuWinUpperLeast)
    (hEarlier:Formula.satisfies ρ zhuWinUpperEarlier):
    Formula.satisfies ρ zhuWinEarlier:=by
  obtain ⟨c,R,s,zc⟩:=zc_inaccessible_l CM hw wm reg str rank
  let N:=smdl_structure_l I (R:=R) s.1.2.1
  let NC:N.Models ZFC:=zc.native_l I Z hw
  let NZ:=ZFC.models_zf_l NC
  let j:=zhu_rank_include CM rank s
  let b:Fin 30→N.Domain:=fun i=>⟨ρ.bound ⟨i.val,by omega⟩,pins i⟩
  let a:Fin 18→N.Domain:=fun i=>b ⟨i.val,by omega⟩
  let cb:Env N 13:=⟨fun i=>b (zhuWinCertSlots i),fun _=>b 0⟩
  let tb:Env N 12:=⟨fun i=>b (zhuWinTraceSlots i),fun _=>b 0⟩
  have cLaw:ZhuGTGCertLaw NZ (b 18) (a 0) (b 19) (b 20) (b 21) (b 22)
    (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13):=
    (zhuGTGCertFormula_read NZ cb).mp ((zhu_win_relative_read Z ρ s (v_transitive_l I rank) pins
      zhuGTGCertFormula zhuGTGCertFormula_closed zhuWinCertSlots).mp hc)
  have tLaw:ZhuGTGTraceLaw NZ (a 0) (a 1) (a 2) (b 23) (a 3) (a 4) (a 5) (a 6)
    (b 24) (b 25) (b 26) (a 14):=
    (zhuGTGTraceFormula_read NZ tb).mp ((zhu_win_relative_read Z ρ s (v_transitive_l I rank) pins
      zhuGTGTraceFormula zhuGTGTraceFormula_closed zhuWinTraceSlots).mp ht)
  obtain ⟨d,_dw,_dU,_dz,_dl,_dp,_dq,_dc,_df,_dt,_dn,_do,_dr,_dd,_h,_h0,r,p,l,t,pn⟩:=
    zhu_gtg_ground_deck_read NZ cLaw tLaw
  have packLow:Rt_tuple_d (zhuStableTraceSlots a (b 23)) d.tr.packet:=r ▸ pn.trace
  have packHigh:Rt_tuple_d (fun i=>j.map (b (zhuWinPackSlots i))) (ρ.bound 27):=
    (rt_tuple0_sat_l Z.1 ρ (zhuWinTerm ∘ zhuWinPackSlots) (.bound 27)).mp hp
  have pkImage:Rt_tuple_d (fun i=>j.map (b (zhuWinPackSlots i))) (j.map d.tr.packet):=
    zhu_trace_tuple_image j packLow
  have packEq:j.map d.tr.packet=ρ.bound 27:=rt_tuple_unique_l Z.1 pkImage packHigh
  let ds:=d.stable
  let D:=ds.image NZ Z j
  let up:Env M 12:=⟨fun i=>[D.P,D.L,D.b,D.p,D.τ,D.a,D.R,D.x,D.f,D.g,ρ.bound 28,ρ.bound 29].get i,fun _=>D.P⟩
  have ep:D.P=ρ.bound 24:=congrArg j.map p
  have el:D.L=ρ.bound 25:=congrArg j.map l
  have eb:D.b=ρ.bound 3:=congrArg j.map pn.b
  have eqp:D.p=ρ.bound 14:=congrArg j.map pn.p
  have et:D.τ=ρ.bound 26:=congrArg j.map t
  have ea:D.a=ρ.bound 27:=packEq
  have er:D.R=ρ.bound 23:=congrArg j.map r
  have ex:D.x=ρ.bound 15:=congrArg j.map pn.x
  have ef:D.f=ρ.bound 16:=congrArg j.map pn.f
  have eg:D.g=ρ.bound 17:=congrArg j.map pn.g
  have ue:(Definitional.Env.substitute ρ (zhuWinTerm ∘ zhuWinLeastSlots)).bound=up.bound:=by
    funext i
    exact Fin.cases ep.symm (Fin.cases el.symm (Fin.cases eb.symm (Fin.cases eqp.symm
      (Fin.cases et.symm (Fin.cases ea.symm (Fin.cases er.symm (Fin.cases ex.symm
      (Fin.cases ef.symm (Fin.cases eg.symm (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))))))))) i
  have yes:Formula.satisfies up (zhuStableLeastFormula zhuCertTraceFormula):=
    (Formula.closed_env_l _ (zhuStableLeastFormula_closed _ zhuCertTraceFormula_closed) ue).mp
      ((Formula.satisfies_bind ρ _ _).mp hl)
  have least:ZhuDeckLeast zhuCertTraceFormula D (ρ.bound 28) (ρ.bound 29):=
    (zhuStableLeastFormula_read Z _ zhuCertTraceFormula_closed up).mp yes
  let up0:Env M 8:=⟨fun i=>[D.P,D.L,D.b,D.p,D.τ,D.a,D.b,D.b].get i,fun _=>D.P⟩
  have ue0:(Definitional.Env.substitute ρ (zhuWinTerm ∘ zhuWinEarlierSlots)).bound=up0.bound:=by
    funext i
    exact Fin.cases ep.symm (Fin.cases el.symm (Fin.cases eb.symm (Fin.cases eqp.symm
      (Fin.cases et.symm (Fin.cases ea.symm (Fin.cases eb.symm (Fin.cases eb.symm (fun i=>i.elim0)))))))) i
  have yes0:Formula.satisfies up0 (zhuStableForceFormula zhuEarlierTraceFormula):=
    (Formula.closed_env_l _ (zhuStableForceFormula_closed _ zhuEarlierTraceFormula_closed) ue0).mp
      ((Formula.satisfies_bind ρ _ _).mp hEarlier)
  have src:ZhuEarlierForce d.P.val d.L.val d.b.val d.p.val d.τ.val d.tr.packet.val:=
    (zhuStableForceFormula_read Z _ zhuEarlierTraceFormula_closed up0).mp yes0
  have low:=zhu_actual_rank_earlier CM hw wm reg str rank s NC d cnt least src
  have pkEq:d.tr.packet=b 27:=j.inj packEq
  let lowEnv:Env N 8:=⟨fun i=>[ds.P,ds.L,ds.b,ds.p,ds.τ,ds.a,ds.b,ds.b].get i,fun _=>b 0⟩
  have le:lowEnv.bound=(fun i=>b (zhuWinEarlierSlots i)):=by
    funext i
    exact Fin.cases p (Fin.cases l (Fin.cases pn.b (Fin.cases pn.p (Fin.cases t (Fin.cases pkEq
      (Fin.cases pn.b (Fin.cases pn.b (fun i=>i.elim0)))))))) i
  have lowTruth:Formula.satisfies lowEnv (zhuStableForceFormula zhuEarlierTraceFormula):=
    (zhuStableForceFormula_read NZ _ zhuEarlierTraceFormula_closed lowEnv).mpr low
  exact (zhu_win_relative_read Z ρ s (v_transitive_l I rank) pins (zhuStableForceFormula zhuEarlierTraceFormula)
    (zhuStableForceFormula_closed _ zhuEarlierTraceFormula_closed) zhuWinEarlierSlots).mpr
      ((Formula.closed_env_l _ (zhuStableForceFormula_closed _ zhuEarlierTraceFormula_closed) le).mp lowTruth)
#print axioms zhu_rank_window_earlier_countable
end UltimateL.RouteCol
