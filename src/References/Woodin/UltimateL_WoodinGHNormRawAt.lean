import UltimateL_WoodinGHNormPassingRow
import UltimateL_WoodinGHNormRawConeSyntax
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


noncomputable def ghNormRawAt {k} (eval : Rt_form_m 4) (a : Fin 3→Fin k) (p q : Fin k)
    (ns : Fin 10→Fin k) (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Rt_form_m k :=
  .conj (ghNormMainLaneAt (ghNormShapeAt p q ns) id p q)
    (.conj (ghNormChartConeAt (ns 1) (ns 2) p q ok ask) (ghNormPassingRow_t eval a p q ok ask))

/-- Genuine key-labelled raw validator, not just an implication from a
conditional decoder. The semantic row is tested in the whole model on
all signed predecessors, and the Jensen frame has its actual witnesses. -/
theorem gh_norm_raw_at_exact {k} {b : Basis M} {R f g H A : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (hr : M.MemberSubset H R) (ar : M.MemberSubset A R)
    (eval : Rt_form_m 4) (a : Fin 3→Fin k) (p q : Fin k) (ns : Fin 10→Fin k) (v : Fin k→M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z b.w R f g A) v ok ask) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R (ghNormRawAt eval a p q ns ok ask) v ↔
      ∃ T L G o, GhNormNamedShape (M:=M) b.w R f g H T L G ns v o ∧
        GhNormSeedDownset Z R b.T (o 1) (o 2) ∧ GhNormAdmittedPass Z eval b.w R b.T (v (a 0)) f g H := by
  let O := ghNormPackedLanes Z b.w R f g A H
  have hsub : M.MemberSubset O R := parser.packSubset H hr
  have fit := (gh_norm_main_lane_at Z bs.reals idx hsub (gh_norm_pack_main_lane Z bs.reals idx hr ar)
    (ghNormShapeAt p q ns) id p q v vf vg vr).trans (gh_norm_shape_at_exact Z bs.reals dc idx hr p q ns v vf vg vr)
  have pass := gh_norm_passing_row_exact Z bs idx ad hr ar eval a p q v vf vg vr slots parser
  constructor
  · rintro ⟨hs,hc,hp⟩
    obtain ⟨T,L,G,o,shape⟩ := fit.mp hs
    exact ⟨T,L,G,o,shape,(gh_norm_chart_cone_at_exact Z bs idx hr ar p q ns v vf vg vr shape parser).mp hc,pass.mp hp⟩
  · rintro ⟨T,L,G,o,shape,hc,hp⟩
    exact ⟨fit.mpr ⟨T,L,G,o,shape⟩,(gh_norm_chart_cone_at_exact Z bs idx hr ar p q ns v vf vg vr shape parser).mpr hc,
      pass.mpr hp⟩

/-- No abstract parser correctness hypothesis: the only additional
data is the actual arithmetic presentation shared by all competing H. -/
theorem gh_norm_concrete_raw_at {k} {b : Basis M} {R f g H A C I : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (hr : M.MemberSubset H R) (arith : GhNormArithmeticDiagram Z b b.w R f g C A I)
    (eval : Rt_form_m 4) (a : Fin 3→Fin k) (p q : Fin k) (ns : Fin 10→Fin k) (u : Fin 7→Fin k)
    (v : Fin k→M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    (names : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) I) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R
      (ghNormRawAt eval a p q ns (ghNormSignedGood_t p q u) (ghNormSignedAsk_t p q u)) v ↔
      ∃ T L G o, GhNormNamedShape (M:=M) b.w R f g H T L G ns v o ∧
        GhNormSeedDownset Z R b.T (o 1) (o 2) ∧ GhNormAdmittedPass Z eval b.w R b.T (v (a 0)) f g H := by
  exact gh_norm_raw_at_exact Z bs dc idx ad hr arith.chart.sub eval a p q ns v vf vg vr slots
    (gh_norm_concrete_cone_template Z arith bs.reals idx p q u v vf vg vr names)

#print axioms gh_norm_concrete_raw_at
end UltimateL.Intro.RankMarker