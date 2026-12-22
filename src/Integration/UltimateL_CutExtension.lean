import UltimateL_TailAbsorption
import UltimateL_VisibleCollapse
import YesMetaZFC.Model.Forcing.Boolean.ExtensionRealization

/-! # A further checked forcing over a cut, realized inside the tower -/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
local_alias "Stage" => InitialGeneric c.C c.w c.δ
variable (u₀ : TowerCut c w)
local_alias "A" => u₀.extension c w
local_alias "oA" => ct_order_l Z u₀.carrier u₀.order
local_alias "ZA" => preserves_zf_l oA Z u₀.generic
local_alias "G" => (fun p => c.M.mem p u₀.Q ∧ w.J p)
variable (k : FullMap c.M A) (ck : ∀ x, Gval_d c.M u₀.Q u₀.S u₀.Q G x (k.map x))
    {B S : c.M.Domain} (o : Cond_order_d c.M B S B)

theorem tower_trace :
    ∃ Y : E.Domain, ∀ y, E.mem y Y ↔ ∃ p, (c.M.mem p u₀.Q ∧ w.J p) ∧ a.e.map p = y := by
  let zf := ZE
  obtain ⟨H,hH,_⟩ := w.generic.value_set_l Z O a.e.map a.ground
  let Q := a.e.map u₀.Q
  obtainₛ T,law := ⟪x ∈ Q | x ∈ H⟫
  refine ⟨T,fun x => (law x).trans ?_⟩
  constructor
  · rintro ⟨hx,xH⟩
    obtain ⟨p,gp,rfl⟩ := (hH _).mp xH
    exact ⟨p,⟨a.e.mem.mp hx,gp⟩,rfl⟩
  · exact fun ⟨p,⟨hp,gp⟩,eq⟩ => eq ▸ And.intro (a.e.mem.mpr hp) ((hH _).mpr ⟨p,gp,rfl⟩)

include ck o in
theorem cut_generic (smallB : c.M.mem B w.V) {b : c.M.Domain} (hb : c.M.mem b B) :
    ∃ K : E.Domain, E.MemberSubset K (a.e.map B) ∧
      Generic_d A (k.map B) (k.map S) (k.map B)
        (Em_generic_d k.map (fun p => E.mem (a.e.map p) K)) := by
  let zf := Z
  let Q := u₀.Q
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  have smallQ : c.M.mem Q w.V := v_subset_mem_l I w.rank
    (ZF.v_mem_l I Z u₀.rank w.rank u₀.lt) (fun p hp => ((u₀.carrier p).mp hp).1.1)
  obtainₛ D,prod := ⟪B × Q⟫ using I
  obtainₛ N,pow := ⟪𝒫(D)⟫
  have ns := v_power_mem_l I w.rank lim
    (ZF.v_product_mem_l I Z w.rank lim smallB smallQ prod) pow
  obtain ⟨β,W,bd,rW,NW⟩ := (ZF.v_limit_mem_l I Z w.rank lim.2.2 N).mp ns
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (v_transitive_l I rW N NW)
  have fE := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    a.e.map a.e.inj a.e.full fi
  obtain ⟨_,bound⟩ := tower_bounded_rank_countable c w a bd rW
  have count := ZF.exists_compositionInjection ZE J fE bound
  rw [(Measure.copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).1] at count
  have hw := image_omega_kp_l a.e.map a.e.inj a.e.full Z (ZF.modelsKP ZE) c.omega
  have CE := preserves_zfc_l O c.C w.generic
  obtain ⟨_,hit⟩ := tower_trace c w a u₀
  obtain ⟨K,sub,_,gen⟩ := ct_countable_tables_generic_l Z ZE oA o prod pow u₀.generic
    k.map k.inj k.full ck a.e.map a.e.inj a.e.full hit hw
    (ZFDC.dc_l (ZFC.models_zfdc_l CE) hw) count hb
  exact ⟨K,sub,gen⟩

include ck o in
theorem cut_extension (smallB : c.M.mem B w.V) {b : c.M.Domain} (hb : c.M.mem b B) :
    ∃ H : c.M.Domain → Prop, Generic_d A (k.map B) (k.map S) (k.map B) (Em_generic_d k.map H) ∧
      ∃ i : FullMap (extension_l A ZA (k.map B) (k.map S) (k.map B) (Em_generic_d k.map H)) E,
        ∀ x y, Gval_d A (k.map B) (k.map S) (k.map B) (Em_generic_d k.map H) (k.map x) y →
          i.map y = a.e.map x := by
  obtain ⟨K,sub,gen⟩ := cut_generic c w a u₀ k ck o smallB hb
  let H (p) := E.mem (a.e.map p) K
  let F := Em_generic_d k.map H
  have test (p) : F (k.map p) ↔ H p :=
    ⟨fun ⟨_,h,eq⟩ => k.inj eq ▸ h,fun h => ⟨p,h,rfl⟩⟩
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := u₀.wd
  obtain ⟨d,hd,top⟩ := ct_top_l c.C c.omega reg.isLimitOrdinal u₀.rank u₀.carrier u₀.order
  obtain ⟨r,gr⟩ := u₀.generic.inhabited
  have gd := u₀.generic.upward r d gr hd (top _ (u₀.generic.proper _ gr).1)
  have checks (x t) (h : Check_d c.M d x t) : Qval_d c.M u₀.Q u₀.S u₀.Q G t (k.map x) := by
    obtain ⟨y,hy⟩ := name_value_l (R := u₀.S) (z := u₀.Q) (U := G)
      (check_name_l c.M (check_range_l c.M Z) hd h)
    exact ((ck x).unique_l oA Z u₀.generic ⟨d,t,gd,h,hy⟩).symm ▸ hy
  obtain ⟨P,U,prod,ord⟩ := product_order_l Z oA o
  have order := image_cond_order_l (ZF.modelsKP Z) ZA.1 k.map k.inj k.full o
  obtain ⟨pg,iso⟩ := prod.extension_l Z oA o ord top u₀.generic gd k.map checks
    (fun _ _ _ _ => Iff.rfl) order gen
  let zf := ZE
  obtain ⟨Y,hit⟩ := tower_trace c w a u₀
  let cap := a.e.map P
  obtainₛ W,law := ⟪t ∈ cap | ∃ p ∈ Y, ∃ q ∈ K, kpair0_sat_l(t,p,q)⟫
  have seen (y) : E.mem y W ↔ ∃ t, Prod_generic_d Z P k.map F t ∧ a.e.map t = y := by
    rw [law]
    constructor
    · rintro ⟨yt,p,hp,q,hq,pair⟩
      obtain ⟨t,ht,rfl⟩ := (a.e.full _ _).mp yt
      obtain ⟨x,hx,rfl⟩ := (hit _).mp hp
      obtain ⟨z,_,rfl⟩ := (a.e.full _ _).mp (sub _ hq)
      obtain ⟨x',z',xz,ex,ez⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZE.1 a.e.map a.e.inj a.e.full pair
      obtain rfl := a.e.inj ex
      obtain rfl := a.e.inj ez
      exact ⟨t,⟨ht,_,_,xz,hx,(test _).mpr hq⟩,rfl⟩
    · rintro ⟨t,⟨ht,x,z,xz,hx,hz⟩,rfl⟩
      exact ⟨a.e.mem.mpr ht,_,(hit _).mpr ⟨_,hx,rfl⟩,_,(test _).mp hz,image_kpair_l a.e.map a.e.full xz⟩
  obtain ⟨j,cj,i,comm⟩ := visible_generic_full_map Z O ord w.generic pg a.e a.ground seen
  obtain ⟨m,mem,inj,onto,over⟩ := iso.symm_l
  let f := FullMap.mk m inj (fun x y => ⟨fun hy => by
    obtain ⟨z,hz⟩ := onto y
    exact ⟨z,(mem _ _).mpr (hz.symm ▸ hy),hz⟩,
    fun ⟨z,hz,eq⟩ => eq ▸ (mem _ _).mp hz⟩)
  refine ⟨H,gen,f.composed i,fun x y hy => ?_⟩
  exact (congrArg i.map (((over x y).mp hy).unique_l ord Z pg (cj x))).trans (comm x)

end UltimateL.Sealing.Levy
