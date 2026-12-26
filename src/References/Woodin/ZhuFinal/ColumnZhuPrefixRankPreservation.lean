import ColumnZhuGroundRankImage
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
local_alias "J"=>kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 4000000

/-- Every old object of the actual rank is in the corresponding
whole new rank under a full-member map. No equality of powersets
or rank levels is claimed. -/
theorem zhu_checked_rank_member (e:FullMap M E) {μ Vm:M.Domain}{V:E.Domain}
    (r:V_d I μ Vm)(r':V_d J (e.map μ) V) {a:M.Domain} (av:M.mem a Vm):E.mem (e.map a) V:=by
  obtain ⟨δ,dr⟩:=ZF.rk_exists_l I Z a
  have dμ: M.mem δ μ:=(ZF.rk_mem_l I Z dr r).mp av
  exact (ZF.rk_mem_l J ZE (zhu_ground_rank_image Z ZE e dr) r').mpr (e.mem.mpr dμ)

variable (CM:M.Models ZFC)
local_alias "Z0"=>ZFC.models_zf_l CM
local_alias "I0"=>kp_pair_l (ZF.modelsKP Z0)

/-- The fixed inaccessible comparison height remains inaccessible
in an actual bounded product birth extension. The true forcing
size is bounded by its last alphabet, below that height. -/
theorem zhu_prefix_inacc_preservation
    {w η n C R κ μ:M.Domain}
    (hw:M.IsOmega w)(wm:M.mem w μ)(κm:M.mem κ μ)
    (card:M.IsInfiniteCardinal I0 w κ)
    (reg:M.IsRegularCardinal I0 μ)(strong:M.IsStrongLimitCardinal I0 μ)
    (stage:Fp_prefix_d Z0 w η n C R)(nw:M.mem n w)
    (bound:∀i α,M.mem i n→Entry_d M i α η→M.MemberSubset α κ)
    {G:M.Domain→Prop}(g:Generic_d M C R C G)
    (j:FullMap M (extension_l M Z0 C R C G))
    (jg:∀a,Gval_d M C R C G a (j.map a)):
    let E:=extension_l M Z0 C R C G
    let EZ:=preserves_zf_l (stage.order_l Z0) Z0 g
    E.IsRegularCardinal (kp_pair_l (ZF.modelsKP EZ)) (j.map μ)∧
      E.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP EZ)) (j.map μ):=by
  let O:=stage.order_l Z0
  have size:=stage.bound_l Z0 hw nw card bound
  obtain ⟨b,bg⟩:=g.inhabited
  obtain ⟨e,ec,ef,ei⟩:=check_map_l O Z0 g bg
  have eq:e=j.map:=funext fun a=>(gval_check_map_l O Z0 g bg e ec a (j.map a)).mp (jg a)
  rw [←eq]
  exact ⟨small_regular_l O CM g hw wm κm size bg e ei ef ec reg,
    small_strong_limit_l O CM g hw wm κm size bg e ei ef ec strong⟩

#print axioms zhu_checked_rank_member
#print axioms zhu_prefix_inacc_preservation
end UltimateL.RouteCol
