import UltimateL_WoodinIssue30PrefixTasks
/-!
# The upper tower can retain the old prefix and meet a prescribed tail condition

Both are realized in one fixed extension. Only the old prefix has to be
given, not a second filter or ambient countability assumptions.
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


include cut in
theorem realize_old {H : u.ext.Domain} (sub : u.ext.MemberSubset H (u.j.map A)) :
    Realized v.j (fun p => u.ext.mem (u.j.map p) H) := by
  obtain ⟨_,hit⟩ := v.lower_filter cut
  obtain ⟨L,ls,read⟩ := ct_subsets_lift_l Z (ZFC.models_zf_l v.zfc) u.po u.generic
    u.j.map u.ground v.j.map v.j.inj v.j.full hit sub
  have eq : (fun p => v.ext.mem (v.j.map p) L) = (fun p => u.ext.mem (u.j.map p) H) :=
    funext fun p => propext (read p)
  rw [← eq]
  exact Realized.bound ls

include cut in
theorem prescribe {h : M.Domain → Prop} {H : u.ext.Domain}
    (sub : u.ext.MemberSubset H (u.j.map A))
    (read : ∀ p, h p ↔ u.ext.mem (u.j.map p) H)
    (av : M.mem A W) (OA : Cond_order_d M A R A) (gen : Generic_d M A R A h)
    (bv : M.mem B W) (O : Cond_order_d M B T B) (bB : M.mem b B) :
    Realized v.j h ∧ ∃ (j : FullMap M (extension_l M Z A R A h)) (r : M.Domain → Prop),
      (∀ p, Gval_d M A R A h p (j.map p)) ∧ r b ∧ Realized v.j r ∧
        Generic_d (extension_l M Z A R A h) (j.map B) (j.map T) (j.map B) (Em_generic_d j.map r) := by
  have eq : h = (fun p => u.ext.mem (u.j.map p) H) := funext fun p => propext (read p)
  have lived : Realized v.j h := eq.symm ▸ u.realize_old v cut sub
  refine ⟨lived,?_⟩
  obtain ⟨_,hit⟩ := lived
  obtain ⟨a,ha⟩ := gen.inhabited
  obtain ⟨j,c,full,inj⟩ := check_map_l OA Z gen ha
  have ground p := (gval_check_map_l OA Z gen ha j c p (j p)).mpr rfl
  let z := ZFC.models_zf_l v.zfc
  obtain ⟨D,dv,prod⟩ := KP.v_product_exists_l k v.rank v.limit bv av
  obtainₛ L,pow := ⟪𝒫(D)⟫
  have count := v.count (v_power_mem_l I v.rank v.limit dv pow)
  have hwE := image_omega_kp_l v.j.map v.j.inj v.j.full Z (ZF.modelsKP z) v.omega
  obtain ⟨K,subK,inc,gK⟩ := ct_countable_tables_generic_l Z z OA O prod pow
    gen j inj full ground v.j.map v.j.inj v.j.full hit hwE
    (ZFDC.dc_l (ZFC.models_zfdc_l v.zfc) hwE) count bB
  exact ⟨⟨j,inj,full⟩,_,ground,inc,Realized.bound subK,gK⟩

end TowerView
#print axioms TowerView.prescribe
end UltimateL.Intro.WeakCollapse.Steel66
