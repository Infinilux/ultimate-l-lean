import UBDerivedBoundedReals
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2000000

include ZW ZE in
/-- The actual zero-prefix condition is a state. This is an
unconditional proof of nonemptiness of the auxiliary poset. -/
theorem vp_aux_initial (j : FullMap W E) {ω A A₀ P L F B : W.Domain} {Q : E.Domain}
    (hw : W.IsOmega ω) (fa : W.IsSetFunctionFromTo J A ω A₀) (prod : Fp_product_d ZW ω A P L)
    (table : W.IsSetFunctionFromTo J F ω B) (rows : ∀ n t,Entry_d W n t F→VpPrefixRow ZW ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState (j.map ω) (j.map F) p) : ∃ p,E.mem p Q := by
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨C,S,stage⟩ := prod.prefix_l ZW ow
  obtain ⟨b,hb,top⟩ := stage.top_l ZW hw ow fa
  have empty p (pC : W.mem p C) : ∀ a,¬W.mem a p := by
    intro a ap
    have fp := (stage.conditions p).mp pC
    obtain ⟨i,s,pair⟩ := fp.function.1 a ap
    exact oe i ((fp.domain i).mpr ⟨s,a,pair,ap⟩)
  have single p q (pC : W.mem p C) (qC : W.mem q C) : p=q :=
    ZW.1.eq_of_same_members p q fun a=>⟨fun h=>(empty p pC a h).elim,fun h=>(empty q qC a h).elim⟩
  have O := stage.order_l ZW
  have positive p (hp : E.mem (j.map p) (j.map C)) : p≠C := by
    have pc : W.mem p C := j.mem.mp hp
    intro eq
    subst p
    exact KP.mem_irrefl_d KW C pc
  have gen : Generic_d W C S C (fun p=>E.mem (j.map p) (j.map C)) := by
    refine ⟨fun p hp=>⟨j.mem.mp hp,positive p hp⟩,⟨b,j.mem.mpr hb⟩,
      fun p q hp qC rel=>j.mem.mpr qC,?_,?_⟩
    · intro p q hp hq
      have pC := j.mem.mp hp
      have qC := j.mem.mp hq
      obtain rfl := single p q pC qC
      exact ⟨p,hp,O.refl p pC,O.refl p pC⟩
    · intro p hp D dense
      obtain ⟨q,qp,qD⟩ := dense p (below_refl_l O (j.mem.mp hp) (positive p hp))
      exact ⟨q,j.mem.mpr qp.1,qD⟩
  obtain ⟨p,pt⟩ := I.total (j.map o) (j.map C)
  exact ⟨p,(qs p).mpr ((vp_aux_state_read ZW ZE j prod table rows).mpr ⟨o,j.map C,C,S,ow,pt,stage,fun _ h=>h,gen⟩)⟩

#print axioms vp_aux_initial
end UltimateL.HODSeat.RelativeDegree.Vopenka
