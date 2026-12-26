import ColumnZhuPairPaySyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "J" => kp_pair_l k
set_option maxHeartbeats 1200000

include Z W in
theorem vp_pair_payoff_across (e:FullMap N M)
    (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {w C t:N.Domain} {R S T x y:M.Domain}
    (hw:N.IsOmega w) (real:Baire_d I (e.map w) R)
    (tf:Fn0_d w w t) (sp:GhSplit Z (e.map w) (e.map t) x y)
    (packet:VpPairPacket Z (e.map C) S T)
    (φ ψ:Formula 1 2) (cl:φ.FreeClosed) (cr:ψ.FreeClosed):
    Formula.satisfies (⟨fun i=>[C,t].get i,fun _=>C⟩:Env N 2) (vpPairPay_m φ ψ) ↔
    Formula.satisfies (⟨fun i=>[S,x].get i,fun _=>S⟩:Env M 2) (vpPay_m φ)∧
    Formula.satisfies (⟨fun i=>[T,y].get i,fun _=>T⟩:Env M 2) (vpPay_m ψ) := by
  have transport (p:Formula 1 2) (pc:p.FreeClosed) (A b:N.Domain):
      Formula.satisfies (⟨fun i=>[A,b].get i,fun _=>A⟩:Env N 2) (vpPay_m p)↔
      Formula.satisfies (⟨fun i=>[e.map A,e.map b].get i,fun _=>e.map A⟩:Env M 2) (vpPay_m p) :=
    (vpPay_image Z W e allOrd p pc _).trans (Formula.closed_env_l _ (vpPay_closed p pc)
      (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  obtain ⟨R₀,rr⟩:=baire_exists_l J W hw
  have im u (ur:N.mem u R₀):M.mem (e.map u) R:=
    (real.2 _).mpr (KP.kp_function_from_to_image_l k K e.map e.inj e.full ((rr.2 u).mp ur))
  have transSplit (w' a b:N.Domain) (hw':N.IsOmega w')
      (tf':Fn0_d w' w' t) (af:Fn0_d w' w' a) (bf:Fn0_d w' w' b)
      (sp':GhSplit W w' t a b): e.map a=x∧e.map b=y := by
    have eq:=hw'.eq_l W.1 hw
    subst w'
    have st:=bool_split_up W Z e rr real im ((rr.2 _).mpr (fn0_function_l k tf'))
      ((rr.2 _).mpr (fn0_function_l k af)) ((rr.2 _).mpr (fn0_function_l k bf)) sp'
    exact gh_split_eq Z real.1 st sp
  refine (vp_pair_pay_native_read W φ ψ cl cr C t).trans ⟨?_,?_⟩
  · rintro ⟨A,B,a,b,dec,ha,hb⟩
    obtain ⟨pack,w',hw',tf',af,bf,sp'⟩:=dec
    have ab:=transSplit w' a b hw' tf' af bf sp'
    have same:=vp_pair_packet_rows Z (vp_pair_packet_image Z W e pack) packet
    have ha':=(transport φ cl A a).mp ha
    have hb':=(transport ψ cr B b).mp hb
    rw [same.1,ab.1] at ha'
    rw [same.2,ab.2] at hb'
    exact ⟨ha',hb'⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨A,B,as,bt,pack⟩:=vp_pair_packet_down Z W e allOrd (C:=C) packet
    obtain ⟨a,b,ar,br,sp'⟩:=bool_split_decode W rr ((rr.2 _).mpr (fn0_function_l k tf))
    have af:=fn0_of_function_l k ((rr.2 a).mp ar)
    have bf:=fn0_of_function_l k ((rr.2 b).mp br)
    have ab:=transSplit w a b hw tf af bf sp'
    refine ⟨A,B,a,b,⟨pack,w,hw,tf,af,bf,sp'⟩,(transport φ cl A a).mpr ?_,(transport ψ cr B b).mpr ?_⟩
    · rwa [as,ab.1]
    · rwa [bt,ab.2]

#print axioms vp_pair_payoff_across
end UltimateL.RouteCol
