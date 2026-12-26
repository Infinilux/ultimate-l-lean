import ColumnZhuInitialReader
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
theorem zhu_bounded_good_payoff {w R C t x b α Q z f g:M.Domain}
    (real:Baire_d J w R) (tr:M.mem t R) (sp:GhSplit Z w t x b)
    (zero:∀a,¬M.mem a z) (idx:Kc_index_d J w f g) (packet:ZhuMarkedPrefix C α Q):
    Formula.satisfies (⟨fun i=>[C,t].get i,fun _=>C⟩:Env M 2) (vpPay_m zhuBoundedGoodForm)↔
      ZhuPredCodeAt Z Q w z f g x b α:=by
  obtain ⟨T,seed⟩:=seed_exists Z C t
  let L:=relativeModel Z T
  let W:=la_model_zf_l T Z seed.transitive
  let k:=ZF.modelsKP W
  let im:=la_inner_l Z seed.transitive
  let e:FullMap L M:=⟨Subtype.val,im.inj,im.full⟩
  let C0:L.Domain:=⟨C,seed.contains_left Z⟩
  let t0:L.Domain:=⟨t,seed.contains_right Z⟩
  let w0:L.Domain:=⟨w,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  have hw:=la_omega_l T Z seed.transitive real.1
  have allOrd:∀a,M.IsOrdinal a→∃b,L.IsOrdinal b∧e.map b=a:=by
    intro a oa
    obtain ⟨b,eb'⟩:=im.ord a oa
    have eb:e.map b=a:=eb'
    exact ⟨b,(KP.kp_ord_image_l k K e.map e.inj e.full).mpr (eb.symm ▸ oa),eb⟩
  have tf:Fn0_d w0 w0 t0:=(rq_fn_image_l W Z e.map e.inj e.full w0 w0 t0).mpr
    (fn0_of_function_l K ((real.2 t).mp tr))
  have read:=zhu_bounded_good_across Z W e allOrd (C:=C0) (t:=t0) (w:=w0) hw real tf sp zero idx packet
  let ρ:Env M 2:=⟨fun i=>[C,t].get i,fun _=>C⟩
  let η:Env L 2:=⟨fun i=>Fin.cases C0 (fun _=>t0) i,fun _=>C0⟩
  have pay:Formula.satisfies ρ (vpPay_m zhuBoundedGoodForm)↔Formula.satisfies η zhuBoundedGoodForm:=
    (vpPay_read Z zhuBoundedGoodForm zhu_bounded_good_closed ρ seed).trans
      (Formula.closed_env_l _ zhu_bounded_good_closed
        (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  have rd:Formula.satisfies η zhuBoundedGoodForm↔ZhuBoundedGood W C0 t0:=
    zhuBoundedGood_sat_l W η (.bound 0) (.bound 1)
  exact pay.trans (rd.trans read)

include Z in
theorem zhu_pred_code_prefix {A Q w z f g x b α:M.Domain}
    (pr:ZhuPrefix A α Q):
    ZhuPredCodeAt Z Q w z f g x b α→ZhuInitialCode Z A w z f g x b:=by
  rintro ⟨c,r,u,P,H,q,iso,cp,hp,rank,diag⟩
  have oa:=(zhu_rank_ord Z rank).1
  have rr:=(zhu_rank_prefix Z oa oa (.inl rfl) pr).mpr rank
  exact ⟨c,r,u,P,H,iso,cp,hp,(zhu_initial_prefix Z pr rr).mpr diag⟩

include Z in
theorem zhu_initial_code_bounded {w κ A z f g x b:M.Domain}
    (hw:M.IsOmega w) (wk:M.mem w κ) (reg:M.IsRegularCardinal J κ)
    (sub:M.MemberSubset A κ) (xf:Fn0_d w w x)
    (h:ZhuInitialCode Z A w z f g x b):
    ∃α Q,M.mem α κ∧ZhuPrefix A α Q∧ZhuPredCodeAt Z Q w z f g x b α:=by
  obtain ⟨c,r,u,P,H,iso,cp,hp,diag⟩:=h
  obtain ⟨U,seed⟩:=seed_exists Z A x
  obtain ⟨α,q,ak,hr⟩:=zhu_rank_exists Z hw wk reg sub xf diag.1 seed ((zhu_named_exact Z seed).mp diag.2.1)
  obtainₛ Q,pr:=⟪a∈A | a∈α⟫
  have oa:=(zhu_rank_ord Z hr).1
  exact ⟨α,Q,ak,pr,c,r,u,P,H,q,iso,cp,hp,(zhu_rank_prefix Z oa oa (.inl rfl) pr).mp hr,
    (zhu_initial_prefix Z pr hr).mp diag⟩

#print axioms zhu_bounded_good_payoff
#print axioms zhu_initial_code_bounded
end UltimateL.RouteCol
