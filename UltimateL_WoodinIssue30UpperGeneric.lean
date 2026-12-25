import UltimateL_WoodinIssue30TowerView
/-!
# In one higher extension, meet every dense set from the lower extension

Powers of all lower test rectangles are countable there. In particular
the conclusion is a set of the very same upper extension, not merely
a generic in some unrelated outer model.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
namespace TowerView
variable {Q : M.Domain} {g₀ g₁ : M.Domain → Prop}
    (u : TowerView C w δ V P g₀) (v : TowerView C w ε W Q g₁)
    (uv : M.mem δ ε) (cut : ∀ p, g₀ p ↔ g₁ p ∧ M.mem p P)


include u v uv in
theorem lower_poset : M.mem P W ∧ M.MemberSubset P Q := by
  have vm := ZF.v_mem_l I Z u.rank v.rank uv
  exact ⟨v_subset_mem_l I v.rank vm (fun p h => ((u.carrier p).mp h).1.1),
    Ct_carrier_d.mono_l I u.carrier v.carrier (v_transitive_l I v.rank V vm)⟩

include v cut in
theorem lower_filter :
    ∃ H, ∀ y, v.ext.mem y H ↔ ∃ p, g₀ p ∧ v.j.map p = y := by
  let z := ZFC.models_zf_l v.zfc
  obtain ⟨D,hit,_⟩ := v.generic.value_set_l Z v.po v.j.map v.ground
  obtainₛ F,read := ⟪p ∈ D | p ∈ ⌜(v.j.map P)⌝ₛ⟫
  refine ⟨F,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨p,hp,rfl⟩ := (hit y).mp ((read y).mp hy).1
    exact ⟨p,(cut p).mpr ⟨hp,v.j.mem.mp ((read _).mp hy).2⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hg,hq⟩ := (cut p).mp hp
    exact (read _).mpr ⟨(hit _).mpr ⟨p,hg,rfl⟩,v.j.mem.mpr hq⟩

include uv cut in
theorem generic_above (bv : M.mem B W) (O : Cond_order_d M B T B) (bB : M.mem b B) :
    ∃ H K, (∀ y, v.ext.mem y H ↔ ∃ p, g₀ p ∧ v.j.map p = y) ∧
      v.ext.MemberSubset K (v.j.map B) ∧ v.ext.mem (v.j.map b) K ∧
      Generic_d u.ext (u.j.map B) (u.j.map T) (u.j.map B)
        (Em_generic_d u.j.map (fun p => v.ext.mem (v.j.map p) K)) := by
  let z := ZFC.models_zf_l v.zfc
  obtain ⟨D,dv,prod⟩ := KP.v_product_exists_l k v.rank v.limit bv (u.lower_poset v uv).1
  obtainₛ L,pow := ⟪𝒫(D)⟫
  have count := v.count (v_power_mem_l I v.rank v.limit dv pow)
  have hwE := image_omega_kp_l v.j.map v.j.inj v.j.full Z (ZF.modelsKP z) u.omega
  obtain ⟨H,hit⟩ := v.lower_filter cut
  obtain ⟨K,sub,inc,gen⟩ := ct_countable_tables_generic_l Z z u.po O prod pow
    u.generic u.j.map u.j.inj u.j.full u.ground v.j.map v.j.inj v.j.full hit hwE
    (ZFDC.dc_l (ZFC.models_zfdc_l v.zfc) hwE) count bB
  exact ⟨H,K,hit,sub,inc,gen⟩

end TowerView
#print axioms TowerView.generic_above
end UltimateL.Intro.WeakCollapse.Steel66
