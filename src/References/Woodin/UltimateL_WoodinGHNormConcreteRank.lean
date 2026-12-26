import UltimateL_WoodinGHNormRankCheck
import UltimateL_WoodinGHNormFinalLanes
import UltimateL_WoodinGHNormPullbackChart
import UltimateL_WoodinGHNormRawAt

/-! The exact J checker with the fixed arithmetic interpretation and
the actual three-lane certificate. Only the main H enters the minima. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

noncomputable def ghNormConcreteJData_t {k} (p q : Fin k) (u : Fin 7 → Fin k) :
    Rt_form_m (k+2) :=
  ghNormPullbackChart_t p q (ghNormSignedAsk_t p q u)

def ghNormJEnv {k} (v : Fin k → M.Domain) (R O : M.Domain) : Env M (k+2) :=
  ((⟨v,fun _=>R⟩ : Env M k).push R).push O

noncomputable def ghNormConcreteJCheck_t {k} (p q : Fin k) (u : Fin 7 → Fin k) :
    Rt_form_m k :=
  ghNormJCheck_t (ghNormConcreteJData_t p q u) (ghNormPacketInput_t p q) (ghNormPacketRank_t p q) p q

noncomputable def ghNormConcreteJCompare_t {k} (p q : Fin k) : Rt_form_m (k+4) :=
  ghNormJCompare_t (ghNormPacketRank_t p q) p q

variable {k : Nat} {w R f g H A Q O C : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (p q : Fin k) (u : Fin 7 → Fin k) (v : Fin k → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i, M.mem (v i) R)

include real dc idx vf vg vr in
/-- Exact on arbitrary accepted outer packets: the real recursion
matrix and the true rank recursion refer to the very same O and Q. -/
theorem gh_norm_concrete_j_check_exact
    (lanes : GhNormThreeLanes (M:=M) w R f g H A Q O C) :
    Rt_truth_d C R (ghNormConcreteJCheck_t p q u) v ↔
      GhNormJCheck (ghNormJDataSchema (ghNormConcreteJData_t p q u))
        (ghNormJEnv v R O) w R f g Q := by
  have oR : M.MemberSubset O R := fun z hz => ((lanes.inner z).mp hz).1
  have reads z (zr : M.mem z R) :=
    gh_norm_packet_read_exact Z real idx oR lanes.rankSubset lanes.outer p q v vf vg zr
  subst f; subst g
  exact gh_norm_j_check_truth Z real dc idx vr (ghNormConcreteJData_t p q u)
    lanes.rankSubset (ghNormPacketInput_t p q) (ghNormPacketRank_t p q)
    (fun z zr => (reads z zr).1) (fun z zr => (reads z zr).2)

include real dc idx vf vg vr in
/-- Starting from a genuine H and arithmetic oracle A, construct the
actual aux Q and outer exact real packet. Does not impose a minimum
on either helper. -/
theorem gh_norm_concrete_j_packet_exists
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) :
    ∃ Q O C, GhNormThreeLanes (M:=M) w R f g H A Q O C ∧
      Rt_truth_d C R (ghNormThreeLanes_t p q) v ∧ Rt_truth_d C R (ghNormConcreteJCheck_t p q u) v := by
  let O := ghNormPackedLanes Z w R f g A H
  let data := ghNormConcreteJData_t p q u
  obtain ⟨Q,qR,check⟩ := gh_norm_j_exists Z (ghNormJDataSchema data) real idx (e:=ghNormJEnv v R O)
  obtain ⟨O',C,lanes⟩ := gh_norm_three_lanes_exists Z (w:=w) (f:=f) (g:=g) hR aR qR
  have eq : O'=O := gh_norm_three_lanes_ordinary Z lanes
  subst O'
  have cR : M.MemberSubset C R := fun z h => ((lanes.outer z).mp h).1
  exact ⟨Q,O,C,lanes,(gh_norm_three_lanes_exact Z real idx cR p q v vf vg vr).mpr ⟨H,A,Q,O,lanes⟩,
    (gh_norm_concrete_j_check_exact Z real dc idx p q u v vf vg vr lanes).mpr check⟩

/-- An actual signed pullback with a raw main lane supplies exactly its
data lane to J; garbage outside that tag never changes the graph. -/
theorem gh_norm_concrete_j_lane {b : Basis M} {R f g H A I K₀ c Y L : M.Domain}
    (basis : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (hR : M.MemberSubset H R) (arith : GhNormArithmeticDiagram Z b b.w R f g K₀ A I)
    (p q : Fin k) (u : Fin 7→Fin k) (v : Fin k→M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v i) R)
    (names : ∀ i,Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) I)
    (cell : GhNormSignedCodeCell (b:=b) R f g H c Y) (lane : GhNormMainLane (M:=M) b.w R f g Y L) :
    GhNormJData (ghNormJDataSchema (ghNormConcreteJData_t p q u))
      (ghNormJEnv v R (ghNormPackedLanes Z b.w R f g A H)) R c L := by
  refine ⟨lane.1,fun z zr => ?_⟩
  exact (gh_norm_pullback_chart_from_main_lane Z basis.reals idx hR arith.chart.sub zr lane cell p q v vf vg vr
    (gh_norm_concrete_cone_template Z arith basis.reals idx p q u v vf vg vr names)).symm.trans
    (gh_norm_j_data_schema Z (ghNormConcreteJData_t p q u) ⟨v,fun _=>R⟩ _ R z c).symm

/-- Direct lookup on any genuinely named ordinals in two actual signed
lanes of the fixed H. This uses original values, not a purported real
isomorphism between two ordinal codes. -/
theorem gh_norm_concrete_j_compare {b : Basis M} {R f g H A I K₀ O Q C l a r n Y₁ Y₂ L₁ L₂ T₁ T₂ G₁ G₂ α β : M.Domain}
    (basis : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g)
    (arith : GhNormArithmeticDiagram Z b b.w R f g K₀ A I)
    (p q : Fin k) (u : Fin 7→Fin k) (v : Fin k→M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v i) R)
    (names : ∀ i,Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) I)
    (lanes : GhNormThreeLanes (M:=M) b.w R f g H A Q O C)
    (checked : Rt_truth_d C R (ghNormConcreteJCheck_t p q u) v)
    (left : GhNormSignedCodeCell (b:=b) R f g H l Y₁)
    (right : GhNormSignedCodeCell (b:=b) R f g H r Y₂)
    (lane₁ : GhNormMainLane (M:=M) b.w R f g Y₁ L₁)
    (lane₂ : GhNormMainLane (M:=M) b.w R f g Y₂ L₂)
    (chart₁ : GhNormChartBase (M:=M) b.w R f g T₁ L₁ G₁)
    (chart₂ : GhNormChartBase (M:=M) b.w R f g T₂ L₂ G₂)
    (ar : M.mem a R) (nr : M.mem n R) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (aa : Rd_entry_d a α G₁) (nn : Rd_entry_d n β G₂) :
    Rt_truth_d C R (ghNormConcreteJCompare_t p q)
      (Fin.cases l (Fin.cases a (Fin.cases r (Fin.cases n v)))) ↔ M.mem α β := by
  have ck := (gh_norm_concrete_j_check_exact Z basis.reals dc idx p q u v vf vg vr lanes).mp checked
  have ld := gh_norm_concrete_j_lane Z basis idx lanes.mainSubset arith p q u v vf vg vr names left lane₁
  have rd := gh_norm_concrete_j_lane Z basis idx lanes.mainSubset arith p q u v vf vg vr names right lane₂
  have or' : M.MemberSubset O R := fun z h => ((lanes.inner z).mp h).1
  have readq z (zr : M.mem z R) := (gh_norm_packet_read_exact Z basis.reals idx
    or' lanes.rankSubset lanes.outer p q v vf vg zr).2
  rw [gh_norm_three_lanes_ordinary Z lanes] at ck
  subst f; subst g
  exact gh_norm_j_compare_actual Z basis.reals idx vr (ghNormConcreteJData_t p q u) lanes.rankSubset
    (ghNormPacketRank_t p q) readq ck left.1 ar right.1 nr ld rd chart₁ chart₂ oa ob aa nn

#print axioms gh_norm_concrete_j_check_exact
#print axioms gh_norm_concrete_j_packet_exists
#print axioms gh_norm_concrete_j_lane
#print axioms gh_norm_concrete_j_compare
end UltimateL.Intro.RankMarker
