import UltimateL_WoodinGHNormRival
import UltimateL_WoodinGHNormEarlierAt
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

attribute [local irreducible] ghNormEarlierAt_t ghNormKeyScan ghNormBadRival ghNormSignedGood_t ghNormSignedAsk_t ghNormRawAt ghNormBlockVals

/-- Closed real instruction for testing *every* represented key in the
genuine signed main window. Root identity h and all ten root names stay
at their original positions while ten fresh rival names are quantified. -/
noncomputable def ghNormKeyMinimumAt {k} (eval : Rt_form_m 4) (a : Fin 3→Fin k)
    (p q h : Fin k) (ns : Fin 10→Fin k) (u : Fin 7→Fin k) : Rt_form_m k :=
  let sh := ghNormRivalLift (k:=k)
  let cmp := ghNormEarlierAt_t p q sh (sh h) ghNormRivalCode (sh ∘ ns) ghNormRivalNames u
  ghNormKeyScan p q (ghNormSignedGood_t p q u) (ghNormSignedAsk_t p q u)
    (ghNormBadRival eval a p q u cmp)

set_option maxHeartbeats 1000000 in
theorem gh_norm_key_minimum_at_exact {k} {b : Basis M} {R f g H A Q C O AT AG T L G : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (arith : GhNormArithmeticDiagram Z b b.w R f g AT A AG)
    (lanes : GhNormThreeLanes (M:=M) b.w R f g H A Q O C)
    (eval : Rt_form_m 4) (a : Fin 3→Fin k) (p q h : Fin k) (ns : Fin 10→Fin k)
    (u : Fin 7→Fin k) (v : Fin k→M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    (slots : v ∘ a = fun i=>[v (a 0),f,g].get i)
    (names : ∀i,Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) AG)
    {o : Fin 10→M.Domain} (root : GhNormNamedShape (M:=M) b.w R f g H T L G ns v o)
    (same : GhNormSignedCodeCell (b:=b) R f g H (v h) H)
    (checked : Rt_truth_d C R (ghNormConcreteJCheck_t p q u) v) :
    Rt_truth_d C R (ghNormKeyMinimumAt eval a p q h ns u) v ↔
      ∀ r H' B' β' t', GhNormConeReal Z (b:=b) R H r H' → GhSignedReducible Z R b.T H H' →
        GhNormEligible Z R b.T (GhNormActualRaw Z eval b.w R b.T (v (a 0)) f g) H' B' β' t' →
        ¬ GhNormEarlierKey Z R b.T B' β' t' (o 1) (o 4) (o 6) := by
  have ot : GhNormTwoLanes b.w R f g (ghNormPackedLanes Z b.w R f g A H) Q C :=
    (gh_norm_three_lanes_ordinary Z lanes) ▸ lanes.outer
  let sh := ghNormRivalLift (k:=k)
  let cmp := ghNormEarlierAt_t p q sh (sh h) ghNormRivalCode (sh ∘ ns) ghNormRivalNames u
  apply gh_norm_key_minimum_exact Z bs dc idx ad lanes.mainSubset lanes.rankSubset ot arith
    eval a p q u v vf vg vr slots names cmp
  intro c Y cell n nr T' L' G' o'
  dsimp only
  intro rival
  let s := ghNormBlockVals 10 n (Fin.cases c v)
  have up (i : Fin k) : s (sh i) = v i := gh_norm_block_old n (Fin.cases c v) i.succ
  have cd : s (ghNormRivalCode (k:=k))=c := gh_norm_block_old n (Fin.cases c v) 0
  have su : ∀i,M.mem (s i) R := gh_norm_block_real n (Fin.cases c v) nr (Fin.cases cell.1 vr)
  have lifted : GhNormNamedShape (M:=M) b.w R f g H T L G (sh ∘ ns) s o :=
    gh_norm_named_shape_reindex (fun i=>(up (ns i)).symm) root
  have nc i : Rd_entry_d (s (sh (u i))) (ghNormArithmeticValues b R i) AG := (up (u i)).symm ▸ names i
  have env : s ∘ sh=v := funext up
  exact gh_norm_earlier_at_exact Z bs dc idx arith lanes p q sh (sh h) ghNormRivalCode
    (sh ∘ ns) ghNormRivalNames u s ((up p).trans vf) ((up q).trans vg) su nc lifted rival
    (cd.symm ▸ cell) ((up h).symm ▸ same) (env.symm ▸ checked)

#print axioms gh_norm_key_minimum_at_exact
end UltimateL.Intro.RankMarker