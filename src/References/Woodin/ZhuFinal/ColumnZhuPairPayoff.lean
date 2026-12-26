import ColumnZhuPairPayAcross
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 500000
set_option diagnostics true

include Z in
theorem vp_pair_payoff_exact {w R C S T t x y:M.Domain}
    (real:Baire_d I w R) (tr:M.mem t R)
    (sp:GhSplit Z w t x y) (packet:VpPairPacket Z C S T)
    (φ ψ:Formula 1 2) (cl:φ.FreeClosed) (cr:ψ.FreeClosed):
    Formula.satisfies (⟨fun i=>[C,t].get i,fun _=>C⟩:Env M 2) (vpPay_m (vpPairPay_m φ ψ)) ↔
    Formula.satisfies (⟨fun i=>[S,x].get i,fun _=>S⟩:Env M 2) (vpPay_m φ)∧
    Formula.satisfies (⟨fun i=>[T,y].get i,fun _=>T⟩:Env M 2) (vpPay_m ψ) := by
  obtain ⟨U,seed⟩:=seed_exists Z C t
  let L:=relativeModel Z U
  let W:=la_model_zf_l U Z seed.transitive
  let k:=ZF.modelsKP W
  let e:FullMap L M:=⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let C₀:L.Domain:=⟨C,seed.contains_left Z⟩
  let t₀:L.Domain:=⟨t,seed.contains_right Z⟩
  let w₀:L.Domain:=⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  have hw:L.IsOmega w₀:=la_omega_l U Z seed.transitive real.1
  have allOrd:∀a,M.IsOrdinal a→∃b,L.IsOrdinal b∧e.map b=a:=fun a oa=>
    ⟨⟨a,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive oa⟩,
      (KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa,rfl⟩
  have tf:Fn0_d w₀ w₀ t₀:=(rq_fn_image_l W Z e.map e.inj e.full w₀ w₀ t₀).mpr (fn0_of_function_l K ((real.2 t).mp tr))
  let ρ:Env M 2:=⟨fun i=>[C,t].get i,fun _=>C⟩
  let η:Env L 2:=⟨fun i=>[C₀,t₀].get i,fun _=>C₀⟩
  have P1 : Formula.satisfies ρ (vpPay_m (vpPairPay_m φ ψ)) ↔
      Formula.satisfies η (vpPairPay_m φ ψ) := by
    refine (vpPay_read Z (vpPairPay_m φ ψ) (vpPairPay_closed φ ψ cl cr) ρ seed).trans ?_
    apply Formula.closed_env_l _ (vpPairPay_closed φ ψ cl cr)
    exact funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  have er:Baire_d I (e.map w₀) R:=real
  have esp:GhSplit Z (e.map w₀) (e.map t₀) x y:=sp
  have ep:VpPairPacket Z (e.map C₀) S T:=packet
  have P2 : Formula.satisfies η (vpPairPay_m φ ψ) ↔
      Formula.satisfies (⟨fun i=>[S,x].get i,fun _=>S⟩:Env M 2) (vpPay_m φ)∧
      Formula.satisfies (⟨fun i=>[T,y].get i,fun _=>T⟩:Env M 2) (vpPay_m ψ) := by
    exact vp_pair_payoff_across Z W e allOrd (C:=C₀) (t:=t₀) (w:=w₀) hw er tf esp ep φ ψ cl cr
  exact P1.trans P2

#print axioms vp_pair_payoff_exact
end UltimateL.RouteCol
