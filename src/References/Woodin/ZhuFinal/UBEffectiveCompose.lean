import UBEffectiveRudOps
import UBPointedOverwrite
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate EffComposeDigit / eff_compose_digit_m (D w E y a) in M satisfies eff_compose_digit_read :=
  ⟪∃s∈D,∃v∈w,kpair0_sat_l(a,s,v)∧∃i∈w,rd_entry0_sat_l(s,i,E)∧rd_entry0_sat_l(i,v,y)⟫
theorem eff_compose_digit_delta {n} (D w E y a:Term n):
    (eff_compose_digit_m D w E y a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

include Z in
theorem eff_compose_mem {w H y S C D E a b:M.Domain}(c:EffRudContext w H y S C)
    (dh:M.mem D H)(eh:M.mem E H)(af:M.IsSetFunctionFromTo J a w w)(ac:M.mem a C)
    (ef:M.IsSetFunctionFromTo J E D w)(bf:M.IsSetFunctionFromTo J b D w)
    (law:∀s v,Rd_entry_d s v b↔∃i,Rd_entry_d s i E∧Rd_entry_d i v a):
    M.mem b C:=by
  obtain ⟨X,xh,xlaw⟩:=c.rudH.exists_l K .prod dh c.wh dh
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ eff_compose_digit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ eff_compose_digit_delta ..}
  let ρ:Env M 4:=⟨fun i=>[D,w,E,a].get i,fun _=>D⟩
  apply c.sep Z φ ρ (Fin.cases (c.enclose_low Z dh) (Fin.cases (c.enclose_low Z c.wh)
    (Fin.cases (c.enclose_low Z eh) (Fin.cases (c.enclose Z ac (c.real_subset Z af)) (fun i=>i.elim0)))))
    (c.enclose_low Z xh)
  intro p
  have read : φ.toUnarySchema.denote ρ p ↔ EffComposeDigit D w E a p := by
    simp only [schema_read,φ];rw [eff_compose_digit_read Z.1];rfl
  rw [read]
  constructor
  · intro pb
    obtain ⟨s,sd,v,vw,sp⟩:=(fn0_of_function_l K bf).1 p pb
    obtain ⟨i,si,iv⟩:=(law s v).mp ⟨p,sp,pb⟩
    exact ⟨(xlaw p).mpr ⟨s,v,sd,vw,sp⟩,s,sd,v,vw,sp,
      i,ef.output_mem_of_pairMember si,si,iv⟩
  · rintro ⟨_,s,_,v,_,sp,i,_,si,iv⟩
    obtain ⟨q,sq,qb⟩:=(law s v).mpr ⟨i,si,iv⟩
    exact (kpair_unique_l M Z.1 sq sp) ▸ qb

include Z in
theorem eff_reindex {w H E y x:M.Domain}(hw:M.IsOmega w)(tr:M.TransitiveSet H)
    (rud:Rd_closed_d H)(wh:M.mem w H)(eh:M.mem E H)
    (ef:M.IsSetFunctionFromTo J E w w)(yf:M.IsSetFunctionFromTo J y w w)
    (xf:M.IsSetFunctionFromTo J x w w)(read:Re_d J E y x):
    VpRudLe w H x y:=by
  obtain ⟨S,C,c⟩:=eff_context_exists Z (y:=y) hw tr rud wh
  exact c.le Z (eff_compose_mem Z c wh eh yf (c.ymem Z) ef xf read.2)

include Z in
theorem eff_strategy_mem {w H y S C F E a σ:M.Domain}(c:EffRudContext w H y S C)
    (fh:M.mem F H)(eh:M.mem E H)(ef:M.IsSetFunctionFromTo J E F w)
    (af:M.IsSetFunctionFromTo J a w w)(ac:M.mem a C)(dec:Gs_decode_d J w F E a σ):
    M.mem σ C:=by
  exact eff_compose_mem Z c fh eh af ac ef dec.1 (fun s v=>⟨fun sv=>
    (dec.2 s v (dec.1.input_mem_of_pairMember sv)).mpr sv,
      fun h=>(dec.2 s v (ef.input_mem_of_pairMember h.choose_spec.1)).mp h⟩)

#print axioms eff_compose_mem
#print axioms eff_reindex
#print axioms eff_strategy_mem
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
