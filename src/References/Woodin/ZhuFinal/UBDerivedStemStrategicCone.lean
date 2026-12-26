import ColumnVpAmbientCone
import UBDerivedStemHODLocal
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
open UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2300000

include Z in
/-- The ambient parameter for strategic determinacy is one actual
degree-indexed graph, using the literal fixed prior stem and its
unique concatenation with each next degree. -/
theorem vp_stem_parameter_graph {w S D F s : M.Domain}
    (hw:M.IsOmega w) (space:Fseq_space_d J w D F) (sf:M.mem s F) :
    ∃ P Y,M.IsSetFunctionFromTo J P D Y∧
      ∀d p,Rd_entry_d d p P↔M.mem d D∧∃t,M.mem t F∧Fseq_end_d J w t s d∧KPair_d M p S t := by
  obtain ⟨B,bp⟩ := KP.exists_pair K S S
  obtain ⟨Y,yp⟩ := ZF.exists_cartesianProduct Z J B F
  obtain ⟨n,nw,sn⟩ := (space s).mp sf
  obtainₛ (point) P,pf,pr := ⟪d∈D ↦ p∈Y | ∃t∈F,fseq_end_sat_l(w,t,s,d)∧kpair0_sat_l(p,S,t)⟫ using J
  case value =>
    intro d dd
    obtain ⟨t,tf,ve⟩ := arena_move_exists Z hw space nw sn dd
    obtain ⟨p,pp⟩ := J.total S t
    refine ⟨p,(yp p).mpr ⟨S,(bp S).mpr (.inl rfl),t,tf,pp⟩,⟨t,tf,ve,pp⟩,?_⟩
    rintro q ⟨t',_,ve',qp⟩
    obtain rfl := fseq_end_rebuild_l J Z.1 ve ve'
    exact kpair_unique_l M Z.1 pp qp
  exact ⟨P,Y,pf,pr⟩

include Z in
theorem vp_stem_ambient_strategic_cone {w R S D F s T : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (space:Fseq_space_d J w D F)
    (degrees:RelDegreeSpace R S D) (sf:M.mem s F)
    (finite:Fseq_space_d J w w T) (n:Nat) :
    ∃ c,M.mem c R∧∀y,M.mem y R→RelLe S c y→∀d,RelDegree R S y d→
      ∀t,M.mem t F→Fseq_end_d J w t s d→∀p,KPair_d M p S t→
        ¬(vp_ambient_failure_at n).denote
          (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p := by
  obtain ⟨P,Y,pf,pr⟩ := vp_stem_parameter_graph Z (S:=S) real.1 space sf
  obtain ⟨c,cr,cone⟩ := vp_ambient_finite_strategic_cone Z real ad finite degrees pf n
  exact ⟨c,cr,fun y yr cy d deg t tf ve p pp=>cone y yr cy d deg p
    ((pr d p).mpr ⟨(degrees d).mpr ⟨y,yr,deg⟩,t,tf,ve,pp⟩)⟩

#print axioms vp_stem_parameter_graph
#print axioms vp_stem_ambient_strategic_cone
end UltimateL.HODSeat.RelativeDegree.Vopenka
