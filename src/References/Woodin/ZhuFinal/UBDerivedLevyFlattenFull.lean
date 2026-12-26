import UBDerivedLevyFlattenDense
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

include CW in
theorem vp_flatten_full_map {ω A T U Q S lam P R:W.Domain}
    (hw:W.IsOmega ω) (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (cover:∀ ξ,W.mem ξ lam↔∃ i,W.mem i ω∧VpLevyIndex T i ξ)
    (part:∀ ξ i j,W.mem i ω→W.mem j ω→VpLevyIndex T i ξ→VpLevyIndex T j ξ→i=j)
    (out:VpOuterProduct CW ω T Q S) (flat:VpFlatLevy CW ω lam P R) :
    ∃ G,Dmap_d Q S Q P R P G∧
      ∀ p q,Entry_d W p q G↔W.mem p Q∧W.mem q P∧VpFlatten p q := by
  let ρ : Env W 1 := ⟨fun _=>P,fun _=>P⟩
  let φ : BinarySchema 1 := {code:=closedₛ .conj (.mem .newest (.bound 2)) (vp_flatten_m (.bound 1) .newest)}
  have sat p q : φ.denote ρ p q↔W.mem q P∧VpFlatten p q := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_flatten_sat_l Z.1]
    rfl
  obtain ⟨G,gf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ (source:=Q) (target:=P)
    (fun p pQ=>by
      obtain ⟨q,qP,h⟩ := vp_flatten_total CW hw tf rows cover part out flat pQ
      exact ⟨q,(sat p q).mpr ⟨qP,h⟩⟩)
    (fun p pQ q r hq hr=>Z.1.eq_of_same_members q r fun a=>(((sat p q).mp hq).2 a).trans (((sat p r).mp hr).2 a).symm)
    (fun p q pQ hq=>((sat p q).mp hq).1)
  have spec p q := (read p q).trans (and_congr_right fun _=>sat p q)
  refine ⟨G,dmap_of_order_l (vp_flat_order CW flat)
    (fun p pQ _=>(gf.2.2 p pQ).imp fun _ h=>h.2) ?_ gf.1.2 ?_ ?_,spec⟩
  · intro p q pq
    obtain ⟨pQ,qP,h⟩ := (spec p q).mp pq
    exact ⟨⟨pQ,fun e=>KP.mem_irrefl_d K Q (e ▸ pQ)⟩,qP,fun e=>KP.mem_irrefl_d K P (e ▸ qP)⟩
  · intro p q x y px qy
    obtain ⟨pQ,xP,h⟩ := (spec p x).mp px
    obtain ⟨qQ,yP,k⟩ := (spec q y).mp qy
    exact vp_flatten_order CW hw tf rows part out flat pQ qQ xP yP h k
  · intro q qP _
    obtain ⟨p,pQ,below⟩ := vp_flatten_dense CW hw tf rows cover part out flat qP
    obtain ⟨x,xP,px⟩ := gf.2.2 p pQ
    exact ⟨p,x,px,below x xP ((spec p x).mp px).2.2⟩

#print axioms vp_flatten_full_map
end UltimateL.HODSeat.RelativeDegree.Vopenka
