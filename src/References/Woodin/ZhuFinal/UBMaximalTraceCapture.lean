import RecoveryRouteColSolovayFull
import UBMaximalTraceGeneric
import ColumnLocalComparison
import UBRelativeDegreeFactor
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2500000

/-- Larson 9.3.8(1b), directly for the actual source formula and
the actual relative degree. Two true collapse generics over
L(S,x) enumerate its reals; Solovay descent removes both generics. -/
theorem vp_local_trace_capture {w R o S P c x U d A a : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sord : ∀ q,M.mem q S → M.IsOrdinal q)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R P S y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x)
    (su : Seed (M:=M) S x U) (deg : RelDegree R S x d)
    (sub : M.MemberSubset A R)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔ Formula.satisfies
      (⟨fun i=>[P,y].get i,fun _=>P⟩ : Env M 2) (vpPay_m φ)))
    (lawA : ∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y d) :
    La_d U a := by
  let W := relativeModel Z U
  let CW := ordinal_real_relative_zfc Z real.1 sord (fn0_of_function_l K ((real.2 x).mp xr)) su
  let V := ZFC.models_zf_l CW
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z su.transitive).inj,(la_inner_l Z su.transitive).full⟩
  let w0 : W.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive (real.1.isOrdinal K)⟩
  obtain ⟨u,B,uw,bd,br⟩ := relative_degree_is_inner_reals Z real su deg
  have eq : u=w0 := Subtype.ext uw
  subst u
  obtain ⟨f,ff,fo⟩ := ground_reals_enum Z CW e real ad dc br
  obtain ⟨j,ji,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (real.1.isOrdinal K) ff fo
  obtain ⟨Q,L,C,D,H,F,G,space,O,order,prod,subF,subG,genF,genG,genH,genFG⟩ :=
    countable_collapse_product CW Z e br.1 real ad dc ⟨j,ji⟩
  have law : ∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y B.val := fun y=>by rw [bd]; exact lawA y
  obtain ⟨b,j,u,bg,ue,align⟩ := vp_generic_trace_capture Z real cone xr cx su sub φ closed pay CW br law space order O subF genF
  obtain ⟨b',k,v,bg',ve,align'⟩ := vp_generic_trace_capture Z real cone xr cx su sub φ closed pay CW br law space order O subG genG
  have key : M.MemberSubset (j.map u) (e.map B) := ue.symm ▸ (fun z za=>((law z).mp za).2)
  obtain ⟨a₀,ae⟩ := actual_mutually_generic_subset_descends V Z O O prod genF genG genFG
    (genF.proper b bg).1 (genG.proper b' bg').1 e j k align align' (ue.trans ve.symm) key
  have h : a₀.val=a := ae.trans ue
  exact h ▸ a₀.property

#print axioms vp_local_trace_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
