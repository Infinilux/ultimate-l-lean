import UltimateL_WoodinGHNormNamedLaneBits
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


noncomputable def ghNormChartConeAt {k} (nb np p q : Fin k)
    (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Rt_form_m k :=
  let row := ghNormNamedBit 0 nb.succ p.succ q.succ
  ghNormCoversCone (ghNormVirtualGood row p q ok) (ghNormNamedEdge 0 np.succ p.succ q.succ)
    (ghNormVirtualLiteralAsk row p q ask) (ghNormNamedBit 0 1 p.succ.succ q.succ.succ)

/-- The raw named set P must be exactly the *ambient* signed Wadge
downset of the raw named B; its countability or enumeration by a real
is not assumed. Includes coverage of every actual signed pullback. -/
theorem gh_norm_chart_cone_at_exact {k} {b : Basis M} {R f g A H T L G : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g) (hr : M.MemberSubset H R) (ar : M.MemberSubset A R)
    (p q : Fin k) (ns : Fin 10→Fin k) (v : Fin k→M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    {o : Fin 10→M.Domain} (shape : GhNormNamedShape (M:=M) b.w R f g H T L G ns v o)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z b.w R f g A) v ok ask) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R (ghNormChartConeAt (ns 1) (ns 2) p q ok ask) v ↔
      GhNormSeedDownset Z R b.T (o 1) (o 2) := by
  let O := ghNormPackedLanes Z b.w R f g A H
  let row : Rt_form_m (k+1) := ghNormNamedBit 0 (ns 1).succ p.succ q.succ
  obtain ⟨lane,chart,vals,full,core,_⟩ := shape
  rw [full] at core
  have gene : M.MemberSubset (o 1) R := core.1
  have fam : ∀ Y,M.mem Y (o 2) → M.MemberSubset Y R := core.2.1
  have rd (z : M.Domain) (zr : M.mem z R) : M.mem z (o 1) ↔ Rt_truth_d O R row (Fin.cases z v) :=
    by
    let s : Fin (k+1)→M.Domain := Fin.cases z v
    exact (gh_norm_named_bit Z bs.reals idx hr ar lane chart 0 (ns 1).succ p.succ q.succ
      s (by exact vf) (by exact vg) (Fin.cases zr vr) (vals 1)).symm
  have signed := gh_norm_virtual_signed_replies Z bs idx hr ar gene p q v vf vg vr parser row rd
  obtain ⟨_,tr,Q,wc,_,_⟩ := show GhNormChartBase (M:=M) b.w R f g T L G from chart
  apply gh_norm_covers_cone_exact Z bs idx v _ _ _ _ (fn0_function_l K wc.function) wc.onto tr
    (wc.function.bound_l (vals 2)).2 fam signed.1 signed.2
  · intro n N nr nN
    let s : Fin (k+1)→M.Domain := Fin.cases n v
    exact gh_norm_named_edge Z bs.reals idx hr ar lane chart 0 (ns 2).succ p.succ q.succ
      s (by exact vf) (by exact vg) (Fin.cases nr vr) nN (vals 2)
  · intro n N nr nN z zr
    let s : Fin (k+2)→M.Domain := Fin.cases z (Fin.cases n v)
    exact gh_norm_named_bit Z bs.reals idx hr ar lane chart 0 1 p.succ.succ q.succ.succ
      s (by exact vf) (by exact vg) (Fin.cases zr (Fin.cases nr vr)) nN

#print axioms gh_norm_chart_cone_at_exact
end UltimateL.Intro.RankMarker