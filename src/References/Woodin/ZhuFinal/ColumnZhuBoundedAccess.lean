import ColumnZhuRelativeBoundedSeed
import ColumnZhuPairPayAcross

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 4000000

set_predicate ZhuRelAccess / zhuRelAccess_m (Q t) in M using Z, Z.1, K, J :=
  ⟪∃w x y p U,Formula.satisfies_isOmega_iff(w)∧Fn0_d(w,w,t)∧Fn0_d(w,w,x)∧Fn0_d(w,w,y)∧
    GhSplit(w,t,x,y)∧pair0_sat_l(p,Q,x)∧tc_sat_l(p,U)∧la_sat_l(U,y)⟫

noncomputable def zhuRelAccessFormula:Formula 1 2:=zhuRelAccess_m (.bound 0) (.bound 1)
theorem zhu_rel_access_closed:zhuRelAccessFormula.FreeClosed:=zhuRelAccess_m_freeClosed _ _ rfl rfl

include Z W in
theorem zhu_la_full_exact (e:FullMap N M)
    (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {S y:N.Domain}:La_d S y↔La_d (e.map S) (e.map y):=by
  constructor
  · rintro ⟨a,D,⟨oa,lev⟩,yd⟩
    exact ⟨e.map a,e.map D,⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mp oa,
      ja_value_image_l e.map e.inj e.full lev⟩,e.mem.mpr yd⟩
  · rintro ⟨a,D,⟨oa,lev⟩,yd⟩
    obtain ⟨b,ob,rfl⟩:=allOrd a oa
    obtain ⟨U,lv⟩:=ja_value_exists_l S (ZF.models_kpi_l W) b
    have eq:=ja_value_unique_l (e.map S) (ZF.models_kpi_l Z)
      (ja_value_image_l e.map e.inj e.full lv) lev
    exact ⟨b,U,⟨ob,lv⟩,e.mem.mp (eq.symm ▸ yd)⟩

include Z W in
theorem zhu_rel_access_across (e:FullMap N M)
    (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {w Q t:N.Domain} {R x y:M.Domain}
    (hw:N.IsOmega w) (real:Baire_d J (e.map w) R)
    (tf:Fn0_d w w t) (sp:GhSplit Z (e.map w) (e.map t) x y):
    ZhuRelAccess W Q t↔∃U,Seed (M:=M) (e.map Q) x U∧La_d U y:=by
  let im:Im_d e.map:=⟨e.inj,e.full,fun a oa=>(allOrd a oa).imp fun b h=>h.2⟩
  obtain ⟨R0,rr⟩:=baire_exists_l I W hw
  have move u (ur:N.mem u R0):M.mem (e.map u) R:=
    (real.2 _).mpr (KP.kp_function_from_to_image_l k K e.map e.inj e.full ((rr.2 u).mp ur))
  have transSplit (w' a b:N.Domain) (hw':N.IsOmega w') (tf':Fn0_d w' w' t)
      (af:Fn0_d w' w' a) (bf:Fn0_d w' w' b) (sp':GhSplit W w' t a b):e.map a=x∧e.map b=y:=by
    obtain rfl:=hw'.eq_l W.1 hw
    have st:=bool_split_up W Z e rr real move ((rr.2 _).mpr (fn0_function_l k tf'))
      ((rr.2 _).mpr (fn0_function_l k af)) ((rr.2 _).mpr (fn0_function_l k bf)) sp'
    exact gh_split_eq Z real.1 st sp
  constructor
  · rintro ⟨w',a,b,p,U,hw',tf',af,bf,sp',pp,tc,lb⟩
    obtain ⟨ea,eb⟩:=transSplit w' a b hw' tf' af bf sp'
    have ss:Seed (M:=N) Q a U:=⟨p,pp,tc⟩
    exact ⟨e.map U,ea ▸ ss.image Z W im,eb ▸ (zhu_la_full_exact Z W e allOrd).mp lb⟩
  · rintro ⟨U,ss,lb⟩
    obtain ⟨a,b,ar,br,sp'⟩:=bool_split_decode W rr ((rr.2 _).mpr (fn0_function_l k tf))
    have af:=fn0_of_function_l k ((rr.2 a).mp ar)
    have bf:=fn0_of_function_l k ((rr.2 b).mp br)
    obtain ⟨ea,eb⟩:=transSplit w a b hw tf af bf sp'
    obtain ⟨V,seed⟩:=seed_exists W Q a
    have eq:e.map V=U:=(ea ▸ seed.image Z W im).unique Z ss
    obtain ⟨p,pp,tc⟩:=seed
    exact ⟨w,a,b,p,V,hw,tf,af,bf,sp',pp,tc,(zhu_la_full_exact Z W e allOrd).mpr (eq.symm ▸ eb.symm ▸ lb)⟩

include Z in
/-- Fixed pointwise code for the exact real-membership relation in
L(Q,x). This is true even though L(Q,split(x,y)) has fewer reals. -/
theorem zhu_rel_access_payoff {w R Q t x y:M.Domain} (real:Baire_d J w R)
    (tr:M.mem t R) (sp:GhSplit Z w t x y):
    Formula.satisfies (⟨fun i=>[Q,t].get i,fun _=>Q⟩:Env M 2) (vpPay_m zhuRelAccessFormula)↔
      ∃U,Seed (M:=M) Q x U∧La_d U y:=by
  obtain ⟨T,seed⟩:=seed_exists Z Q t
  let L:=relativeModel Z T
  let W:=la_model_zf_l T Z seed.transitive
  let k:=ZF.modelsKP W
  let im:=la_inner_l Z seed.transitive
  let e:FullMap L M:=⟨Subtype.val,im.inj,im.full⟩
  let Q0:L.Domain:=⟨Q,seed.contains_left Z⟩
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
  have read:=zhu_rel_access_across Z W e allOrd (w:=w0) (Q:=Q0) (t:=t0) hw real tf sp
  let ρ:Env M 2:=⟨fun i=>[Q,t].get i,fun _=>Q⟩
  let η:Env L 2:=⟨fun i=>Fin.cases Q0 (fun _=>t0) i,fun _=>Q0⟩
  have pay : Formula.satisfies ρ (vpPay_m zhuRelAccessFormula) ↔
      Formula.satisfies η zhuRelAccessFormula :=
    (vpPay_read Z zhuRelAccessFormula zhu_rel_access_closed ρ seed).trans
      (Formula.closed_env_l _ zhu_rel_access_closed
        (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  have rd : Formula.satisfies η zhuRelAccessFormula ↔ ZhuRelAccess W Q0 t0 :=
    zhuRelAccess_sat_l W η (.bound 0) (.bound 1)
  exact pay.trans (rd.trans read)
#print axioms zhu_rel_access_payoff
end UltimateL.RouteCol
