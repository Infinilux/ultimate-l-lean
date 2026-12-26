import UBDerivedJointMaster
import ColumnHCCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE

include Z ZE in
/-- Same reals imply no new hereditarily countable objects. This
uses actual rooted well-founded real codes, rather than assuming
arbitrary ordinal-definability or preservation of DC in the
Prikry extension. -/
theorem vp_no_new_hc (e : FullMap M E) {w R : M.Domain}
    (real : Baire_d J w R)
    (real' : Baire_d I (e.map w) (e.map R))
    {x : E.Domain} (hc : HCActual (M:=E) (e.map w) x) :
    ∃ a,e.map a=x := by
  exact hc_ground_reals_capture ZE Z ZE (FullMap.identity E) e real'.1 real.1
    (fun b bf=>by
      have br := (real'.2 b).mpr (fn0_function_l KE bf)
      obtain ⟨c,_,eq⟩ := (e.full R b).mp br
      exact ⟨c,eq⟩) hc

include Z ZE in
/-- Any final-HOD transitive coding carrier whose ordinal size is
countable in the original AD universe already belongs to that
original universe. The entire code can be new in the eventual HOD's
definition, but the object cannot be a new HC set. -/
theorem vp_bounded_carrier_descent (e : FullMap M E) {w R μ : M.Domain}
    (real : Baire_d J w R)
    (real' : Baire_d I (e.map w) (e.map R))
    (small : M.CardinalLessOrEqual J μ w)
    {T x : E.Domain} (tr : E.TransitiveSet T) (xt : E.mem x T)
    (ct : E.CardinalLessOrEqual I T (e.map μ)) :
    ∃ a,e.map a=x := by
  obtain ⟨f,fi⟩ := small
  have fn := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full fi.1
  have inj' : E.IsSetInjectionFromTo I (e.map f) (e.map μ) (e.map w) := by
    refine ⟨fn,?_⟩
    intro a b r ar br
    obtain ⟨a₀,r₀,ar₀,ea,er⟩ := image_entry_pull_l K ZE.1 e.map e.inj e.full ar
    obtain ⟨b₀,r₁,br₁,eb,er'⟩ := image_entry_pull_l K ZE.1 e.map e.inj e.full br
    have eq := e.inj (er.trans er'.symm)
    subst r₁
    exact ea.symm.trans ((congrArg e.map (fi.2 a₀ b₀ r₀ ar₀ br₁)).trans eb)
  obtain ⟨g,gi⟩ := ct
  obtain ⟨h,hi⟩ := ZF.exists_compositionInjection ZE I gi inj'
  exact vp_no_new_hc Z ZE e real real' ⟨T,h,tr,xt,fn0_of_function_l KE hi.1,
    fun a _ b _ i _ ai bi=>hi.2 a b i ai bi⟩

#print axioms vp_no_new_hc
#print axioms vp_bounded_carrier_descent
end UltimateL.HODSeat.RelativeDegree.Vopenka
