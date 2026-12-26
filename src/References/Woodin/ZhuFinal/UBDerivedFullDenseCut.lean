import UBDerivedPrefixHit
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (Z : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000
include Z in
/-- Any actual dense set in the full product has a condition whose
literal restriction is accepted by a given short-prefix generic.
The projected dense set is an actual set of the ground model. -/
theorem vp_full_dense_cut {ω A n C S P L D : W.Domain} {H : W.Domain→Prop}
    (short : Fp_prefix_d Z ω A n C S) (prod : Fp_product_d Z ω A P L)
    (dense : Dense_set_d W P L P D) (gen : Generic_d W C S C H) (hn : W.mem n ω) :
    ∃ p c m,W.mem p D∧H c∧W.mem m ω∧W.MemberSubset n m∧Fp_at_d J ω A m p∧W.IsRestrictionOf J c p n := by
  let ρ : Env W 2 := ⟨fun i=>[D,n].get i,fun _=>D⟩
  let φ : UnarySchema 2 := {code:=closedₛ Formula.existsMem (.bound 1) (Formula.isRestriction kpair_convention_l (.bound 1) .newest (.bound 3))}
  have sat c : φ.denote ρ c↔∃ p,W.mem p D∧W.IsRestrictionOf J c p n := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_isRestriction_iff J]
    rfl
  obtain ⟨D',read⟩ := ZF.separation_exists_d Z φ ρ C
  have rd c : W.mem c D'↔W.mem c C∧∃ p,W.mem p D∧W.IsRestrictionOf J c p n :=
    (read c).trans (and_congr_right fun _=>sat c)
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨c,hc,cd⟩ := gen.meets b hb D' (by
    intro a ha
    have aP := (prod.conditions a).mpr ⟨n,hn,(short.conditions a).mp ha.1⟩
    obtain ⟨q,qa,qD⟩ := dense.2 a aP (fun eq=>KP.mem_irrefl_d K P (eq ▸ aP))
    obtain ⟨m,hm,fp⟩ := (prod.conditions q).mp qa.1
    have le := ((prod.order q a).mp qa.2.2).2.2
    have nm := le.domain_l J fp ((short.conditions a).mp ha.1)
    obtain ⟨c,cut,fc⟩ := fp.restrict_l Z nm
    have cC := (short.conditions c).mpr fc
    have ca : Fp_le_d J c a := by
      intro i s is
      obtain ⟨t,it,st⟩ := le i s is
      exact ⟨t,(cut.2 i t).mpr ⟨(((short.conditions a).mp ha.1).domain i).mpr ⟨s,is⟩,it⟩,st⟩
    exact ⟨c,⟨cC,fun eq=>KP.mem_irrefl_d K C (eq ▸ cC),(short.order c a).mpr ⟨cC,ha.1,ca⟩⟩,(rd c).mpr ⟨cC,q,qD,cut⟩⟩)
  obtain ⟨cC,p,pD,cut⟩ := (rd c).mp cd
  obtain ⟨m,hm,fp⟩ := (prod.conditions p).mp (dense.1 p pD).1
  have nm : W.MemberSubset n m := by
    intro i iN
    obtain ⟨s,is⟩ := (((short.conditions c).mp cC).domain i).mp iN
    exact (fp.domain i).mpr ⟨s,((cut.2 i s).mp is).2⟩
  exact ⟨p,c,m,pD,hc,hm,nm,fp,cut⟩

#print axioms vp_full_dense_cut
end UltimateL.HODSeat.RelativeDegree.Vopenka
