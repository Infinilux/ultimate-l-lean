import UltimateL_WoodinCut
import UltimateL_Intro_Theta
import UltimateL_FullSealing
import YesMetaZFC.SetTheory.CumulativeOrdinalHeight

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)
local_alias "tr" => v_transitive_l I d.rank

/-! The ordinal bound in Goldberg–Hathaway §9. The source of the
surjections can be any set of the cut. Both models need only ZF. -/

include k in
theorem graph_low {r a : K.Domain} {f : M.Domain}
    (fn : M.IsSetFunctionFromTo I f r.val a.val) : M.mem f d.X := by
  obtain ⟨P,h⟩ := ZF.exists_cartesianProduct k J r a
  have prod := image_product_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z))
    (fun x : K.Domain => x.val) (fun _ _ e => Subtype.ext e) (rank_inclusion tr d.ne) h
  exact v_subset_mem_l I d.rank P.property
    (fun p hp => (prod p).mpr ((fn0_of_function_l (ZF.modelsKP Z) fn).1 p hp))

theorem cut_miss (r a : K.Domain) : Miss J r a ↔ Miss I r.val a.val := by
  constructor
  · rintro ⟨⟨b,hb⟩,no⟩
    refine ⟨⟨b.val,hb⟩,?_⟩
    rintro ⟨f,fn,onto⟩
    let t : K.Domain := ⟨f,graph_low Z d k fn⟩
    refine no ⟨t,fn0_function_l (ZF.modelsKP k) ((rt_fn_l tr d.ne Z.1 r a t).mpr
      (fn0_of_function_l (ZF.modelsKP Z) fn)),?_⟩
    intro y hy
    obtain ⟨x,hx,h⟩ := onto y.val hy
    let z : K.Domain := ⟨x,tr _ r.property _ hx⟩
    exact ⟨z,hx,(rt_entry_l tr d.ne Z.1 z y t).mpr h⟩
  · rintro ⟨⟨b,hb⟩,no⟩
    refine ⟨⟨⟨b,tr _ a.property _ hb⟩,hb⟩,?_⟩
    rintro ⟨f,fn,onto⟩
    refine no ⟨f.val,fn0_function_l (ZF.modelsKP Z) ((rt_fn_l tr d.ne Z.1 r a f).mp
      (fn0_of_function_l (ZF.modelsKP k) fn)),?_⟩
    intro y hy
    let z : K.Domain := ⟨y,tr _ a.property _ hy⟩
    obtain ⟨x,hx,h⟩ := onto z hy
    exact ⟨x.val,hx,(rt_entry_l tr d.ne Z.1 x z f).mp h⟩

theorem cut_theta (r a : K.Domain) : Theta J r a ↔ Theta I r.val a.val := by
  have ord := KP.kp_ord_image_l (ZF.modelsKP k) (ZF.modelsKP Z)
    (fun x : K.Domain => x.val) (fun _ _ e => Subtype.ext e) (rank_inclusion tr d.ne) (a := a)
  constructor
  · rintro ⟨o,m,h⟩
    refine ⟨ord.mp o,(cut_miss Z d k r a).mp m,?_⟩
    intro b hb mb
    let t : K.Domain := ⟨b,tr _ a.property _ hb⟩
    exact h t hb ((cut_miss Z d k r t).mpr mb)
  · rintro ⟨o,m,h⟩
    exact ⟨ord.mpr o,(cut_miss Z d k r a).mpr m,
      fun b hb mb => h b.val hb ((cut_miss Z d k r b).mp mb)⟩

include k in
theorem theta_below_cut {r : K.Domain} {θ : M.Domain}
    (h : Theta I r.val θ) : M.mem θ d.α := by
  obtain ⟨a,ha⟩ := theta_exists k r
  have eq := Theta.unique Z h ((cut_theta Z d k r a).mp ha)
  exact KP.v_ordinal_height_l (ZF.modelsKP Z) d.rank h.1 (eq.symm ▸ a.property)

#print axioms theta_below_cut
end UltimateL.Intro.RankMarker
