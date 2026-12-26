import UltimateL_WoodinSteelBuildNativeHeightChart
import UltimateL_NativeTrace

/-! # The actual tower reaches every prescribed collapse ordinal on demand

One ground Woodin sequence can be kept fixed. For each queried ordinal in
a specific Lévy extension, the old ordinal theorem and proper-class Woodins
give an appropriate measurable budget. The native chart is then constructed
with that budget. This does not identify its auxiliary generic with the
prescribed generic, or their real sets or pointclasses. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Relative Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable (c : Sealing.Context.{u})
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Bound both a fixed internal sequence and any requested old ordinal,
without an accessible-measurable assumption. -/
theorem steel_native_measurable_budget {η β : c.M.Domain}
    (seq : Wd_sequence_d I c.w η) (ord : c.M.IsOrdinal β) :
    ∃ m, Measurable_d I m ∧ c.M.mem β m ∧ ∀ i a, Rd_entry_d i a η → c.M.mem a m := by
  obtain ⟨pair,both⟩ := KP.exists_pair (ZF.modelsKP Z) β η
  obtain ⟨θ,V,rV,pV⟩ := ZF.v_cover_l I Z pair
  let tr := v_transitive_l I rV
  have βV := tr pair pV β ((both β).mpr (.inl rfl))
  have ηV := tr pair pV η ((both η).mpr (.inr rfl))
  obtain ⟨m,θm,meas⟩ := woodin_proper_measurables_l I Z c.pc θ (v_ordinal_l I rV)
  refine ⟨m,meas,meas.1.1.transitive θ θm β (ZF.v_ordinal_height_l Z rV ord βV),fun i a ia => ?_⟩
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := seq.woodin i a ia
  exact meas.1.1.transitive θ θm a (ZF.v_ordinal_height_l Z rV reg.isCardinal.1
    (rd_entry_transitive_l tr ηV ia).2)

set_option maxHeartbeats 1200000 in
theorem steel_tower_at_prescribed_collapse_ordinal
    (H : Collapse c) (k : FullMap c.M (Collapse.extension c H))
    (checked : ∀ x, Gval_d c.M H.P H.U H.P H.H x (k.map x))
    {η A : c.M.Domain} (seq : Wd_sequence_d I c.w η) (reals : Baire_d I c.w A)
    {β : (Collapse.extension c H).Domain} (ord : (Collapse.extension c H).IsOrdinal β) :
    ∃ β₀ m W B R a U K L ρ G, ∃ h : Cr_context_d c.C c.w m W B R a U K η L ρ G,
      let N := cr_structure_l c.C h
      let E := extension_l c.M Z B R B G
      ∃ j : c.M.Domain → N.Domain, ∃ e : FullMap c.M E, ∃ ne : ∃ x, N.mem x (j W),
      ∃ chart : SteelHCWindow (steelSetCut (j W) ne) N E,
      ∃ p : (steelSetCut (j W) ne).Domain,
        c.M.IsOrdinal β₀ ∧ k.map β₀ = β ∧ c.M.mem β₀ m ∧ Measurable_d I m ∧
        (∀ x, Cr_image_d c.C h x (j x)) ∧ (∀ x, Gval_d c.M B R B G x (e.map x)) ∧
        (∀ x, chart.inside.map x = x.val) ∧ chart.w.val = j c.w ∧ chart.R.val = j A ∧
        (steelSetCut (j W) ne).Models ZFC ∧ N.IsOrdinal p.val ∧ N.mem p.val (j m) ∧
        chart.out.map p = e.map β₀ ∧
        ∀ {F : Structure.{u}} (left : FullMap E F) (right : FullMap (Collapse.extension c H) F),
          (∀ x, c.M.IsOrdinal x → left.map (e.map x) = right.map (k.map x)) →
          left.map (chart.out.map p) = right.map β := by
  obtain ⟨β₀,o₀,bEq⟩ := every_ordinal_old Z (Levy.poset Z H.levy) H.generic k checked ord
  obtain ⟨m,meas,bm,under⟩ := steel_native_measurable_budget c seq o₀
  obtain ⟨W,rW⟩ := ZF.v_exists_l I Z meas.1.1
  obtain ⟨enum,onto⟩ := c.count
  obtain ⟨B,R,a,U,K,L,ρ,G,h,j,e,ne,chart,im,gval,inc,wEq,rEq,model,hit,_⟩ :=
    steel_build_native_height_chart c.C enum onto c.omega seq under meas rW reals
  obtain ⟨p,up,op,pEq⟩ := hit β₀ bm
  refine ⟨β₀,m,W,B,R,a,U,K,L,ρ,G,h,j,e,ne,chart,p,o₀,bEq,bm,meas,im,gval,inc,
    wEq,rEq,model,op,up,pEq,fun left right commute => ?_⟩
  exact (congrArg left.map pEq).trans ((commute β₀ o₀).trans (congrArg right.map bEq))

#print axioms steel_native_measurable_budget
#print axioms steel_tower_at_prescribed_collapse_ordinal
end UltimateL.Intro.WeakCollapse
