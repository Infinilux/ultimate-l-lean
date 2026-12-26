import UBStrongCodePartialIso
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1600000

set_predicate VpPartialIso / vpPartialIso_m (U G d a Q u) in M :=
  ⟪(∀ t ∈ u,∃ i ∈ a,∃ q ∈ Q,kpair0_sat_l(t,i,q)) ∧
    (∀ i j q r,rd_entry0_sat_l(i,q,u) → rd_entry0_sat_l(j,r,u) →
      (Formula.satisfies_extensionalEq_iff_eq(i,j) ↔ Formula.satisfies_extensionalEq_iff_eq(q,r))) ∧
    (∀ k R i j q r,rd_entry0_sat_l(k,R,G) → rd_entry0_sat_l(i,q,u) → rd_entry0_sat_l(j,r,u) →
      (VpHere(R,d,i,j) ↔ VpClassLift(U,R,q,r)))⟫

/-- Actual partial isomorphisms, not just externally indexed finite
charts: all nodes are bounded by the local cutoff and quotient,
and preserve every atom of the actual countable signature. -/
theorem vp_actual_partial_iso_chart {w D F V U X Q p π C V₀ G B : M.Domain}
    (hw : M.IsOmega w) (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (secs : RelSectionSet D F V X) (quo : RelQuotient U X Q)
    (pf : M.IsSetFunctionFromTo J p w X) (πf : M.IsSetFunctionFromTo J π X Q)
    (classLaw : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q)
    (ct : M.CardinalLessOrEqual J C w) (Gf : M.IsSetFunctionFromTo J G C V₀)
    (Ff : M.IsSetFunctionFromTo J F D B) :
    ∃ A,M.mem A U ∧ ∀ d,M.mem d A → ∃ a u,Rd_entry_d d a F ∧
      VpChart w p π d u ∧ VpPartialIso U G d a Q u := by
  obtain ⟨A,au,eqs⟩ := vp_simultaneous_eq Z hw ultra cc secs pf πf classLaw
  obtain ⟨B',bu,atoms⟩ := vp_simultaneous_atoms Z hw ultra cc secs quo pf πf classLaw ct Gf
  obtain ⟨E,eu,ea,eb⟩ := ultra.1.2.2.2 A B' au bu
  refine ⟨E,eu,fun d de=>?_⟩
  have dd := ultra.1.1 E eu d de
  obtain ⟨a,_,da⟩ := Ff.2.2 d dd
  obtain ⟨u,chart,sub⟩ := vp_chart_exists Z secs pf πf da
  refine ⟨a,u,da,chart,?_,?_,?_⟩
  · intro t tu
    obtain ⟨i,q,ia,qq,ti⟩ := sub t tu
    exact ⟨i,ia,q,qq,ti⟩
  · intro i j q r iq jr
    obtain ⟨n,nw,ni⟩ := (chart i q).mp iq
    obtain ⟨m,mw,mj⟩ := (chart j r).mp jr
    exact eqs d (ea d de) n m nw mw i j q r ni mj
  · intro k R i j q r kr iq jr
    obtain ⟨n,nw,ni⟩ := (chart i q).mp iq
    obtain ⟨m,mw,mj⟩ := (chart j r).mp jr
    exact atoms d (eb d de) n m k R nw mw kr i j q r ni mj

include Z in
theorem vp_local_iso_space {U G d a Q : M.Domain} :
    ∃ T,∀ u,M.mem u T ↔ VpPartialIso U G d a Q u := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K a Q
  obtainₛ T,tl := ⟪u ∈ 𝒫(P) | VpPartialIso(U,G,d,a,Q,u)⟫
  exact ⟨T,fun u=>(tl u).trans ⟨And.right,fun h=>⟨fun t tu=>(prod t).mpr (h.1 t tu),h⟩⟩⟩

#print axioms vp_actual_partial_iso_chart
#print axioms vp_local_iso_space
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
