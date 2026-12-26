import UBEffectiveBoundedBadWitness
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree UltimateL.RouteA
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

include Z ZE in
/-- The original actual analytic counterexample test descends even
between different-height ZFC models. A counted shared ordinal
alphabet is chosen in the lower true constructible model, then
the actual outer negative certificate is built at that alphabet. -/
theorem eff_bad_down_at (e:FullMap M E)(AC:M.Models ZFC)(AE:E.Models ZFC)
    {w H F N L T c:M.Domain}{y x t:E.Domain}
    (hw:M.IsOmega w)(hw':E.IsOmega (e.map w))(dc:Dc_d J w)
    (tr:M.TransitiveSet H)(rud:Rd_closed_d H)(hc:M.CardinalLessOrEqual J H w)
    (wh:M.mem w H)(fh:M.mem F H)(nh:M.mem N H)
    (prod:M.IsCartesianProduct J L w w)(np:Npair_d J w N)
    (tree:Tree_d F T)(cf:Fn0_d w w c)
    (yf:E.IsSetFunctionFromTo JE y (e.map w) (e.map w))
    (xf:E.IsSetFunctionFromTo JE x (e.map w) (e.map w))
    (tf:E.IsSetFunctionFromTo JE t (e.map w) (e.map w))
    (rp:Rp_d JE (e.map N) y x t)(branch:Branch_d (e.map F) (e.map T) t)
    (bad:¬VpRudLe (e.map w) (e.map H) (e.map c) y):
    ∃y x t,Fn0_d w w y∧Fn0_d w w x∧Fn0_d w w t∧Rp_d J N y x t∧Branch_d F T t∧¬VpRudLe w H c y:=by
  obtain ⟨A,at',ac,wa,paramsA⟩:=eff_bad_marker Z hw tr rud hc wh fh nh prod tree cf
  let params:Fin 7→M.Domain:=fun i=>[c,T,L,N,F,H,w].get i
  have pt:∀i,M.mem (params i) A:=paramsA
  have prod':=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full prod
  have np':=vp_npair_image ZE Z e np
  have pair:Kq_pair_word_d (e.map w) (e.map L) (e.map N) (e.map w) y x t:=
    (kq_pair_word_iff_l ZE prod' np').mpr ⟨fn0_of_function_l KE yf,fn0_of_function_l KE xf,fn0_of_function_l KE tf,rp⟩
  obtain ⟨i,ii⟩:=hc
  have hc':E.CardinalLessOrEqual JE (e.map H) (e.map w):=
    ⟨e.map i,image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ii⟩
  obtain ⟨i,ii⟩:=ac
  have ac':E.CardinalLessOrEqual JE (e.map A) (e.map w):=
    ⟨e.map i,image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ii⟩
  obtain ⟨η,δ,U0,V0,le,ld,we,ed,ec,dc0,ur0,vr0,Am,uv⟩:=eff_fixed_counted_cuts Z hw at' ⟨i,ii⟩
  obtain ⟨ν,ln,dn,wn,nc⟩:=counted_limit_rank_above Z hw ld.1 dc0
  obtain ⟨κ,lk,nk,wk,kc⟩:=counted_limit_rank_above Z hw ln.1 nc
  have le':E.IsLimitOrdinal (e.map η):=(KP.kp_limit_image_l K KE e.map e.inj e.full).mp le
  have ld':E.IsLimitOrdinal (e.map δ):=(KP.kp_limit_image_l K KE e.map e.inj e.full).mp ld
  have ln':E.IsLimitOrdinal (e.map ν):=(KP.kp_limit_image_l K KE e.map e.inj e.full).mp ln
  have lk':E.IsLimitOrdinal (e.map κ):=(KP.kp_limit_image_l K KE e.map e.inj e.full).mp lk
  obtain ⟨U,ur⟩:=ZF.v_exists_l JE ZE le'.1
  obtain ⟨V1,vr1⟩:=ZF.v_exists_l JE ZE ld'.1
  obtain ⟨P0,pr0⟩:=ZF.v_exists_l JE ZE ln'.1
  obtain ⟨Q0,qr0⟩:=ZF.v_exists_l JE ZE lk'.1
  have Am':E.mem (e.map A) U:=(rk_image_mem_l Z ZE e.map e.inj e.full ur0 ur A).mp Am
  have hm:E.mem (e.map H) U:=v_transitive_l JE ur (e.map A) Am' (e.map H) (e.mem.mpr (paramsA 5))
  have uv':E.mem U V1:=ZF.v_mem_l JE ZE ur vr1 (e.mem.mpr ed)
  have vp':E.mem V1 P0:=ZF.v_mem_l JE ZE vr1 pr0 (e.mem.mpr dn)
  have pq':E.mem P0 Q0:=ZF.v_mem_l JE ZE pr0 qr0 (e.mem.mpr nk)
  obtain ⟨B,V,bt,bc,tb,bQ,vb,bs⟩:=eff_bad_witness_at ZE AE hw'
    (image_transitive_l e.map e.full tr) (eff_rud_closed_image ZE Z e rud) hc'
    (e.mem.mpr wh) prod' np' pair branch bad (image_transitive_l e.map e.full at') ac'
    le' ld' (e.mem.mpr we) ur vr1 pr0 qr0 hm Am' uv' vp' pq'
  have wb:E.mem (e.map w) B:=tb _ (e.mem.mpr wa)
  let X:=rt_model_l B ⟨⟨e.map w,wb⟩⟩
  let ρ:Env X 7:=⟨fun i=>⟨e.map (params i),tb _ (e.mem.mpr (pt i))⟩,fun _=>⟨e.map w,wb⟩⟩
  have yes:Formula.satisfies ρ effBadQuery:=by
    apply (Formula.satisfies_exists_iff (body:=effBadCore) ρ).mpr
    refine ⟨⟨V,vb⟩,?_⟩
    let ν:=ρ.push ⟨V,vb⟩
    apply (rt_model_delta_l bt _ effBadCore_delta ν).mpr
    apply (eff_bad_core_read ZE (image_env_l Subtype.val ν) ?_).mpr bs
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))))))
  obtain ⟨D,dt,dh,ad,wD,pD,hit⟩:=vp_hc_formula_down_at Z ZE e AC hw dc lk.1 wk at' ⟨i,ii⟩ wa pt bt bc tb qr0 bQ effBadQuery_closed yes
  let X0:=rt_model_l D ⟨⟨w,wD⟩⟩
  let ξ:Env X0 7:=⟨fun i=>⟨params i,pD i⟩,fun _=>⟨w,wD⟩⟩
  obtain ⟨V0,vs⟩:=(Formula.satisfies_exists_iff (body:=effBadCore) ξ).mp hit
  have actual:Formula.satisfies (image_env_l Subtype.val (ξ.push V0)) effBadCore:=
    (rt_model_delta_l dt _ effBadCore_delta (ξ.push V0)).mp vs
  have bad0:EffBadSpec w H F N L T c V0.val:=(eff_bad_core_read Z _ (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))))))).mp actual
  exact eff_bad_spec_sound Z prod np bad0

#print axioms eff_bad_down_at
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
