import UBRelativeFirstHartogsRange
import UBDerivedHCCounted
import ColumnFixedHCSeed
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

/-- Every original countable ordinal is eventually below the first
local Hartogs cutoff, with one real cone base witnessed by an actual
rooted HC code. No choice of a degree representative is used. -/
theorem vp_counted_ordinal_first_cone {w R S D B F a:M.Domain}
    (real:Baire_d J w R) (graph:VpFirstGraph Z S D B F)
    (oa:M.IsOrdinal a) (small:M.CardinalLessOrEqual J a w) :
    ∃ c,M.mem c R∧∀ y,M.mem y R→RelLe S c y→∀ d h,RelDegree R S y d→
      Entry_d M d h F→M.mem a h := by
  have hc := vp_countable_ordinal_hc Z real.1 oa small
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨C,t,cov⟩ := hc
  obtain ⟨c,P,Q,cf,code⟩ := kc_object_encode_l Z real.1 ow idx cov
  have cr := (real.2 c).mpr (fn0_function_l K cf.1)
  refine ⟨c,cr,fun y yr cy d h degree dh=>?_⟩
  obtain ⟨T,su⟩ := seed_exists Z S y
  obtain ⟨V,sv⟩ := seed_exists Z S d
  let N := relativeModel Z V
  let W := la_model_zf_l V Z sv.transitive
  let K0 := ZF.modelsKP W
  let I := kp_pair_l K0
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z sv.transitive).inj,(la_inner_l Z sv.transitive).full⟩
  have cN := (relative_degree_factor Z real yr su degree sv c).mp ((rel_le_seed Z su).mp cy)
  let c' : N.Domain := ⟨c,cN⟩
  let w' : N.Domain := ⟨w,la_ordinal_l V (ZF.models_kpi_l Z) sv.transitive (real.1.isOrdinal K)⟩
  have hw' := la_omega_l V Z sv.transitive real.1
  obtain ⟨o',oe',ow'⟩ := hw'.1.1
  have ee:o'.val=o := Z.1.eq_of_same_members _ _ fun i=>⟨fun h=>by
    obtain ⟨j,hj,_⟩:=(e.full o' i).mp h; exact (oe' j hj).elim,fun h=>(oe i h).elim⟩
  obtain ⟨f',g',idx'⟩ := kc_index_exists_l W hw'
  have ixe := Kc_index_d.image_l W Z e.map e.inj e.full hw' idx'
  change Kc_index_d J w f'.val g'.val at ixe
  obtain ⟨fe,ge⟩ := kc_index_unique Z ixe idx
  have cf' : Fn0_d w' w' c' := (rq_fn_image_l W Z e.map e.inj e.full w' w' c').mpr cf.1
  have code' := code
  rw [←ee,←fe,←ge] at code'
  obtain ⟨a',hca,ea⟩ := hc_pull_code W Z e hw' idx' cf' code'
  obtain ⟨h',eh,_,u,hu,hh⟩ := graph.2 d h dh V sv
  have eo : N.IsOrdinal a' := (KP.kp_ord_image_l K0 K e.map e.inj e.full).mpr (ea.symm ▸ oa)
  have ue : u=w' := hu.eq_l W.1 hw'
  change HCActual (M:=N) w' a' at hca
  have low := (hh.2 a' eo).mpr (ue.symm ▸ vp_hc_actual_countable W hca)
  exact eh ▸ ea ▸ low

#print axioms vp_counted_ordinal_first_cone
end UltimateL.HODSeat.RelativeDegree.Vopenka
