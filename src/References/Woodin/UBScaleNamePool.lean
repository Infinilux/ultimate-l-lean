import UBScaleQueryFactor
import YesMetaZFC.Model.Forcing.Names.CheckPools
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {Q T w : M.Domain} (O : Cond_order_d M Q T Q)
variable {G : M.Domain → Prop} (gen : Generic_d M Q T Q G)
local_alias "E" => extension_l M Z Q T Q G
local_alias "ZE" => preserves_zf_l O Z gen
variable {b : M.Domain} (gb : G b)
variable (k : CheckedMap M E)
    (kc : ∀ a t, Check_d M b a t → Qval_d M Q T Q G t (k.map a))

include Z O gen gb k kc in
/-- One fixed ground set of normalized check-subset names suffices
for every actual real in this forcing's generic extension. -/
theorem normalized_name_pool_covers {D U : M.Domain}
    (product : M.IsCartesianProduct I D w w)
    (pools : ∀ t, M.mem t U ↔ ∃ b, M.mem b Q ∧ Ck_bound_d Q b D t)
    {x : E.Domain} (real : Fn0_d (k.map w) (k.map w) x) :
    ∃ τ, M.mem τ U ∧ Name_d M Q τ ∧ Qval_d M Q T Q G τ x := by
  have bQ := (gen.proper b gb).1
  obtain ⟨W,pool⟩ := ck_pool_exists_l Z bQ D
  obtain ⟨t,check,_,_⟩ := zf_check_l M Z bQ D
  have product' := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k.map k.inj k.full product
  have sub : E.MemberSubset x (k.map D) := by
    intro v hv
    obtain ⟨a,ha,c,hc,pair⟩ := real.1 v hv
    exact (product' v).mpr ⟨a,ha,c,hc,pair⟩
  obtain ⟨τ,hτ,val⟩ := pool.represent_l Z O bQ check gen (kc D t check) sub
  exact ⟨τ,(pools τ).mpr ⟨b,bQ,(pool τ).mp hτ⟩,pool.name_l Z bQ hτ,val⟩

include Z O gen gb k kc in
theorem fixed_real_name_pool_exists :
    ∃ D U, M.IsCartesianProduct I D w w ∧
      (∀ t, M.mem t U ↔ ∃ b, M.mem b Q ∧ Ck_bound_d Q b D t) ∧
      ∀ x, Fn0_d (k.map w) (k.map w) x →
        ∃ τ, M.mem τ U ∧ Name_d M Q τ ∧ Qval_d M Q T Q G τ x := by
  obtain ⟨D,product⟩ := ZF.exists_cartesianProduct Z I w w
  obtain ⟨U,pools⟩ := ck_pools_l Z Q D
  exact ⟨D,U,product,pools,fun _ real=>normalized_name_pool_covers Z O gen gb k kc product pools real⟩

#print axioms normalized_name_pool_covers
#print axioms fixed_real_name_pool_exists
end UltimateL.HODSeat.UBScaleSource
