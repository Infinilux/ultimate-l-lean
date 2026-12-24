import UltimateL_WoodinGHNormFirstMissingRank
import UltimateL_WoodinGHNormRealRank
import UltimateL_WoodinGHHfStage
import UltimateL_WoodinGHNormSuccessorDiagonal

/-! The first bad rank is measured against the actual Baire-space type
boundary. A single low genuine Jensen limit rules out every rank
through omega. Strictly above omega+1, all real sets of the larger
carrier already belong to the smaller carrier; the offending row itself
cannot have even a partial functional real naming graph in the larger
Jensen successor. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1100000

theorem gh_norm_rank_tear_above_hf {w R S b C T W a F i Y u : M.Domain}
    (real : Baire_d J w R) (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal b)
    (low : Ja_d S b C) (wb : M.mem w b) (rc : M.mem R C) (ct : M.MemberSubset C T)
    (tear : GhNormRankTear Z T W a F i Y u) : M.mem w i := by
  obtain ⟨V,vi,sub,_⟩ := tear.originalRank
  obtain ⟨H,hf⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  have impossible (le : M.MemberSubset i w) : False := tear.outside (ct u
    (gh_hf_powers Z real lim tr low wb rc hf (fun z zu=>ZF.v_mono_l J Z vi hf le z (sub z zu))))
  rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) (v_ordinal_l J vi) with eq|wi|iw
  · exact (impossible (eq ▸ fun _=>id)).elim
  · exact wi
  · exact (impossible ((real.1.isOrdinal K).transitive.memberSubset iw)).elim

theorem gh_norm_rank_tear_real_cut {w s R T W a F i Y u : M.Domain}
    (real : Baire_d J w R) (succ : M.SuccessorOf s w) (high : M.mem s i)
    (tT : M.TransitiveSet T) (tW : M.TransitiveSet W) (tw : M.MemberSubset T W)
    (yt : M.mem Y T) (tear : GhNormRankTear Z T W a F i Y u) :
    ∀ A, M.mem A W → M.MemberSubset A R → M.mem A Y ∧ M.mem A T := by
  obtain ⟨L,lv⟩ := ZF.v_exists_l J Z (tear.native.ordinal_l (tw _ yt))
  obtain ⟨H,hf⟩ := ZF.v_exists_l J Z (KP.successor_isOrdinal K (real.1.isOrdinal K) succ)
  have cut := gh_norm_native_rank_cut Z tW (tw _ yt) tear.native lv
  have rh : M.MemberSubset R H := fun x xr=>
    (ZF.rk_mem_l J Z (gh_norm_baire_graph_rank Z real.1 ((real.2 x).mp xr)) hf).mpr succ.predecessor_mem
  intro A aw ar
  have ay := (cut A aw).mpr ((ZF.v_unfold_l J Z lv A).mpr ⟨s,H,high,hf,fun x xa=>rh x (ar x xa)⟩)
  exact ⟨ay,tT Y yt A ay⟩

theorem gh_norm_high_rank_tear_unnameable {w s R V T W a F i Y u : M.Domain}
    (real : Baire_d J w R) (succ : M.SuccessorOf s w) (high : M.mem s i)
    (tV : M.TransitiveSet V) (step : Jh_step_d V W) (rw : M.mem R W)
    (tT : M.TransitiveSet T) (tw : M.MemberSubset T W) (yt : M.mem Y T)
    (tear : GhNormRankTear Z T W a F i Y u) :
    ∀ G, M.mem G W → ¬ GhNormPartialNames (M:=M) R Y G := by
  intro G gw names
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ghNormNamesDiag_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .neg (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))) }
  let ρ : Env M 2 := ⟨fun j=>[Y,G].get j,fun _=>R⟩
  obtain ⟨D,dw,eq⟩ := gh_norm_successor_separation Z tV step rw φ ρ
    (Fin.cases (tw _ yt) (Fin.cases gw (fun j=>j.elim0)))
  have law z : M.mem z D ↔ M.mem z R ∧ ¬∃ X, M.mem X Y ∧ Rd_entry_d z X G ∧ M.mem z X := by
    rw [eq]; apply and_congr_right; intro _
    simp only [φ,schema_eval,ghNormNamesDiag_sat_l Z.1];rfl
  have dy := (gh_norm_rank_tear_real_cut Z real succ high tT
    (jh_step_transitive_l (ZF.models_kpi_l Z) tV step) tw yt tear D dw (fun z zd=>((law z).mp zd).1)).1
  obtain ⟨r,rr,rd⟩ := names.1 D dy
  have no : ¬M.mem r D := fun yes=>((law r).mp yes).2 ⟨D,dy,rd,yes⟩
  apply no ((law r).mpr ⟨rr,?_⟩)
  rintro ⟨X,xy,rx,hit⟩
  exact no (names.unique Z rr xy dy rx rd ▸ hit)

#print axioms gh_norm_rank_tear_above_hf
#print axioms gh_norm_rank_tear_real_cut
#print axioms gh_norm_high_rank_tear_unnameable
end UltimateL.Intro.RankMarker
