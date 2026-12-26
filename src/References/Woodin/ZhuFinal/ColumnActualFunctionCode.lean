import ColumnDigitFunctionDown
import ColumnCollapseNameInLa
import ColumnComparisonCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

/-- Every already-existing real-valued function is pointwise
constructible from ONE ordinal set, by its digit payoff. Neither a
selector of arbitrary nonempty fibers nor a representative choice is
asserted. -/
theorem vp_actual_function_code {w R F:M.Domain}
    (real:Baire_d J w R) (fn:M.IsSetFunctionFromTo J F R R)
    (inf:LocalInfinityClause Z R):
    ∃S,(∀a,M.mem a S→M.IsOrdinal a)∧
      ∀x y,Rd_entry_d x y F→RelLe (M:=M) S y x := by
  obtain ⟨z,zero⟩:=KP.exists_empty K
  obtain ⟨S,so,φ,cl,read⟩:=vp_digit_local_code Z real zero fn inf
  refine ⟨S,so,?_⟩
  intro x y xy
  obtain ⟨T,seed⟩:=seed_exists Z S x
  let N:=relativeModel Z T
  let W:=la_model_zf_l T Z seed.transitive
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w₀:N.Domain:=⟨w,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  let z₀:N.Domain:=⟨z,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (Structure.IsOrdinal.of_no_members zero)⟩
  let S₀:N.Domain:=⟨S,seed.contains_left Z⟩
  let x₀:N.Domain:=⟨x,seed.contains_right Z⟩
  have ord a (oa:M.IsOrdinal a):∃b:N.Domain,N.IsOrdinal b∧e.map b=a:=by
    let b:N.Domain:=⟨a,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive oa⟩
    exact ⟨b,(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mpr oa,rfl⟩
  obtain ⟨t,eq⟩:=vp_digit_function_down Z W e (w:=w₀) (z:=z₀) (S:=S₀) (x:=x₀)
    ord (la_omega_l T Z seed.transitive real.1) (fun u=>zero u.val)
    real (fn.input_mem_of_pairMember xy) (fn.output_mem_of_pairMember xy) φ cl
    (fun n m p c nw mw pr cr mp px nc cp=>read x y n m p c
      (fn.input_mem_of_pairMember xy) xy nw mw pr cr mp px nc cp)
  exact (rel_le_seed Z seed).mpr (eq ▸ t.property)

/-- A maximal relative real-degree code captures each actual total
real-valued map on a true cone. -/
theorem vp_maximal_captures_function {w R F S o:M.Domain}
    (real:Baire_d J w R) (fn:M.IsSetFunctionFromTo J F R R)
    (inf:LocalInfinityClause Z R)
    (maximal:∀P,(∀a,M.mem a P→M.IsOrdinal a)→
      ∃c,M.mem c R∧∀x,M.mem x R→RelLe (M:=M) o c x→RelativeIncl R P S x) :
    ∃c,M.mem c R∧∀x y,Rd_entry_d x y F→RelLe (M:=M) o c x→RelLe (M:=M) S y x := by
  obtain ⟨P,po,read⟩:=vp_actual_function_code Z real fn inf
  obtain ⟨c,cr,cone⟩:=maximal P po
  exact ⟨c,cr,fun x y xy cx=>cone x (fn.input_mem_of_pairMember xy) cx y
    (fn.output_mem_of_pairMember xy) (read x y xy)⟩

#print axioms vp_actual_function_code
#print axioms vp_maximal_captures_function
end UltimateL.RouteCol
