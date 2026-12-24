import UltimateL_WoodinGHNormCompetingB
import UltimateL_WoodinGHNormConcreteRank

/-! The complete native lexicographic comparison. The ordinal table
is checked in a fixed base real context. Candidate names enlarge only
the local comparison context, never the input to that table. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private def keyCmpSlots {k m} (shift : Fin k → Fin m) (l a r b : Fin m) : Fin (k+4) → Fin m :=
  Fin.cases l (Fin.cases a (Fin.cases r (Fin.cases b shift)))

/-- Relative to the original checked oracle, test whether the
competitor (signed code c at names nt) precedes the original candidate
(identity code c0 at names ns). -/
noncomputable def ghNormEarlierAt_t {k m} (p q : Fin k) (shift : Fin k → Fin m)
    (c0 c : Fin m) (ns nt : Fin 10 → Fin m) (u : Fin 7 → Fin k) : Rt_form_m m :=
  let f := shift p
  let g := shift q
  let nums := shift ∘ u
  let deg := ghNormCompetingB_t c (nt 1) (ns 1) f g
    (ghNormSignedGood_t f g nums) (ghNormSignedAsk_t f g nums)
  let cmp (l a r b : Fin m) :=
    kc_rt_rename_m (ghNormConcreteJCompare_t p q) (keyCmpSlots shift l a r b)
  ghNormEarlierSlots_t (ghNormMainLaneAt deg.1 id f g) (ghNormMainLaneAt deg.2 id f g)
    (cmp c (nt 4) c0 (ns 4)) (cmp c0 (ns 4) c (nt 4)) (cmp c (nt 6) c0 (ns 6))

set_option maxHeartbeats 1600000 in
theorem gh_norm_earlier_at_exact {b : Basis M}
    {R f g H A Y C O' Q T L G T' L' G' AT AG : M.Domain}
    (basis : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g)
    (arith : GhNormArithmeticDiagram Z b b.w R f g AT A AG)
    (lanes : GhNormThreeLanes (M:=M) b.w R f g H A Q O' C)
    {k m} (p q : Fin k) (shift : Fin k → Fin m) (c0 c : Fin m)
    (ns nt : Fin 10 → Fin m) (u : Fin 7 → Fin k) (s : Fin m → M.Domain)
    (vf : s (shift p)=f) (vg : s (shift q)=g) (vr : ∀i,M.mem (s i) R)
    (names : ∀ i, Rd_entry_d (s (shift (u i))) (ghNormArithmeticValues b R i) AG)
    {o o' : Fin 10 → M.Domain}
    (current : GhNormNamedShape (M:=M) b.w R f g H T L G ns s o)
    (rival : GhNormNamedShape (M:=M) b.w R f g Y T' L' G' nt s o')
    (cell : GhNormSignedCodeCell (b:=b) R f g H (s c) Y)
    (identity : GhNormSignedCodeCell (b:=b) R f g H (s c0) H)
    (checked : Rt_truth_d C R (ghNormConcreteJCheck_t p q u) (s ∘ shift)) :
    Rt_truth_d C R (ghNormEarlierAt_t p q shift c0 c ns nt u) s ↔
      GhNormEarlierKey Z R b.T (o' 1) (o' 4) (o' 6) (o 1) (o 4) (o 6) := by
  let f' := shift p
  let g' := shift q
  let nums := shift ∘ u
  let ok := ghNormSignedGood_t f' g' nums
  let ask := ghNormSignedAsk_t f' g' nums
  let deg := ghNormCompetingB_t c (nt 1) (ns 1) f' g' ok ask
  let cmp (l a r b : Fin m) :=
    kc_rt_rename_m (ghNormConcreteJCompare_t p q) (keyCmpSlots shift l a r b)
  let O := ghNormPackedLanes Z b.w R f g A H
  let v := s ∘ shift
  have ps := gh_norm_concrete_cone_template Z arith basis.reals idx f' g' nums s vf vg vr names
  obtain ⟨b₁,b₂⟩ := gh_norm_competing_b_exact Z basis idx lanes.mainSubset arith.chart.sub c f' g' ns nt s
    vf vg vr current rival cell ps
  have cr : M.MemberSubset C R := fun z h => ((lanes.outer z).mp h).1
  have or' : M.MemberSubset O' R := fun z h => ((lanes.inner z).mp h).1
  have outer : GhNormMainLane (M:=M) b.w R f g C O' := ⟨or',fun z zr =>
    ((gh_norm_lanes_read Z basis.reals idx or' lanes.rankSubset lanes.outer).1 z zr).trans
      ((gh_real_edge_truth Z basis.reals idx.fst cr).trans (exists_congr fun _=>and_comm))⟩
  have packed : GhNormMainLane (M:=M) b.w R f g C O := by
    change GhNormMainLane (M:=M) b.w R f g C (ghNormPackedLanes Z b.w R f g A H)
    rw [←gh_norm_three_lanes_ordinary Z lanes]
    exact outer
  have adapt (φ : Rt_form_m m) : Rt_truth_d C R (ghNormMainLaneAt φ id f' g') s ↔
      Rt_truth_d O R φ s := gh_norm_main_lane_at Z basis.reals idx cr packed φ id f' g' s vf vg vr
  have vv (i : Fin k) : M.mem (v i) R := vr (shift i)
  have realcmp {Y₁ Y₂ T₁ T₂ L₁ L₂ G₁ G₂ α β : M.Domain} (l a r b' : Fin m)
      (left : GhNormSignedCodeCell (b:=b) R f g H (s l) Y₁)
      (right : GhNormSignedCodeCell (b:=b) R f g H (s r) Y₂)
      (ll : GhNormMainLane (M:=M) b.w R f g Y₁ L₁)
      (lr : GhNormMainLane (M:=M) b.w R f g Y₂ L₂)
      (cl : GhNormChartBase (M:=M) b.w R f g T₁ L₁ G₁)
      (cu : GhNormChartBase (M:=M) b.w R f g T₂ L₂ G₂)
      (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
      (an : Rd_entry_d (s a) α G₁) (bn : Rd_entry_d (s b') β G₂) :
      Rt_truth_d C R (cmp l a r b') s ↔ M.mem α β := by
    have eq : s ∘ keyCmpSlots shift l a r b' =
      Fin.cases (s l) (Fin.cases (s a) (Fin.cases (s r) (Fin.cases (s b') v))) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))))
    refine (kc_rt_rename_truth_l _ _ C R s).trans ?_
    rw [eq]
    exact gh_norm_concrete_j_compare Z basis dc idx arith p q u v vf vg vv names lanes checked
      left right ll lr cl cu (vr a) (vr b') oa ob an bn
  have βo : M.IsOrdinal (o 4) := current.core.2.2.2.1
  have βo' : M.IsOrdinal (o' 4) := rival.core.2.2.2.1
  have to : M.IsOrdinal (o 6) := current.core.2.2.2.2.1
  have to' : M.IsOrdinal (o' 6) := rival.core.2.2.2.2.1
  exact gh_norm_earlier_slots_exact Z _ _ _ _ _ s ((adapt deg.1).trans b₁) ((adapt deg.2).trans b₂)
    (realcmp c (nt 4) c0 (ns 4) cell identity rival.lane current.lane rival.chart current.chart βo' βo (rival.values 4) (current.values 4))
    (realcmp c0 (ns 4) c (nt 4) identity cell current.lane rival.lane current.chart rival.chart βo βo' (current.values 4) (rival.values 4))
    (realcmp c (nt 6) c0 (ns 6) cell identity rival.lane current.lane rival.chart current.chart to' to (rival.values 6) (current.values 6))
    βo' βo

#print axioms gh_norm_earlier_at_exact
end UltimateL.Intro.RankMarker
