import UltimateL_WoodinGHNormRawKeyProjection
import UltimateL_WoodinGHNormVirtualSignedReplies
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


/-- Unpack two actually present lanes: the whole packet inside the
arithmetic oracle, and the Mostowski relation inside that packet. -/
noncomputable def ghNormNamedChartAt {a m} (φ : Rt_form_m a) (ns : Fin a → Fin m)
    (p q : Fin m) : Rt_form_m m := ghNormMainLaneAt (ghNormMainLaneAt φ ns p q) id p q

theorem gh_norm_pack_main_lane {w R f g A H : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (hr : M.MemberSubset H R) (ar : M.MemberSubset A R) :
    GhNormMainLane (M:=M) w R f g (ghNormPackedLanes Z w R f g A H) H := by
  let tag := gh_norm_packed_lanes_law Z w R f g A H
  have sub : M.MemberSubset (ghNormPackedLanes Z w R f g A H) R := fun c ch=>((tag c).mp ch).1
  exact ⟨hr,fun z zr=>((gh_norm_lanes_read Z real idx hr ar tag).1 z zr).trans
    ((gh_real_edge_truth Z real idx.fst sub).trans (exists_congr fun _=>and_comm))⟩

theorem gh_norm_named_chart_at {a m} {w R f g A H L : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (hr : M.MemberSubset H R) (ar : M.MemberSubset A R)
    (lane : GhNormMainLane (M:=M) w R f g H L) (φ : Rt_form_m a) (ns : Fin a → Fin m)
    (p q : Fin m) (v : Fin m → M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R) :
    Rt_truth_d (ghNormPackedLanes Z w R f g A H) R (ghNormNamedChartAt φ ns p q) v ↔
      Rt_truth_d L R φ (v ∘ ns) := by
  let tag := gh_norm_packed_lanes_law Z w R f g A H
  have sub : M.MemberSubset (ghNormPackedLanes Z w R f g A H) R := fun c ch=>((tag c).mp ch).1
  exact (gh_norm_main_lane_at Z real idx sub (gh_norm_pack_main_lane Z real idx hr ar)
    _ id p q v vf vg vr).trans (gh_norm_main_lane_at Z real idx hr lane φ ns p q v vf vg (fun _=>vr _))

/-- Each of the two source names may denote a non-real set. -/
noncomputable def ghNormNamedEdge {k} (a b p q : Fin k) : Rt_form_m k :=
  ghNormNamedChartAt gh_real_edge_t (fun i=>[a,b,p,q].get i) p q
/-- The first argument is a literal real, not an object name. -/
noncomputable def ghNormNamedBit {k} (z n p q : Fin k) : Rt_form_m k :=
  ghNormNamedChartAt ghNormLiteralMember (fun i=>[z,n,p,q].get i) p q

section
variable {k} {w R f g A H T L G : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (hr : M.MemberSubset H R) (ar : M.MemberSubset A R)
    (lane : GhNormMainLane (M:=M) w R f g H L) (chart : GhNormChartBase (M:=M) w R f g T L G)
    (a b p q : Fin k) (v : Fin k→M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v i) R)
include Z real idx hr ar lane chart vf vg vr

theorem gh_norm_named_edge {X Y : M.Domain} (xv : Rd_entry_d (v a) X G) (yv : Rd_entry_d (v b) Y G) :
    Rt_truth_d (ghNormPackedLanes Z w R f g A H) R (ghNormNamedEdge a b p q) v ↔ M.mem X Y := by
  let s := fun i : Fin 4 => [a,b,p,q].get i
  have eq : v ∘ s = fun i=>[v a,v b,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases vf (Fin.cases vg (fun j=>j.elim0)))))
  obtain ⟨lr,_,Q,_,rd,edge,_⟩ := chart
  exact (gh_norm_named_chart_at Z real idx hr ar lane gh_real_edge_t s p q v vf vg vr).trans
    ((Iff.of_eq (congrArg (Rt_truth_d L R gh_real_edge_t) eq)).trans
      ((gh_real_edge_exact Z real idx lr rd (vr a) (vr b)).trans (edge _ _ _ _ xv yv)))

theorem gh_norm_named_bit {Y : M.Domain} (yv : Rd_entry_d (v b) Y G) :
    Rt_truth_d (ghNormPackedLanes Z w R f g A H) R (ghNormNamedBit a b p q) v ↔ M.mem (v a) Y := by
  let s := fun i : Fin 4 => [a,b,p,q].get i
  have eq : v ∘ s = fun i=>[v a,v b,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases vf (Fin.cases vg (fun j=>j.elim0)))))
  exact (gh_norm_named_chart_at Z real idx hr ar lane ghNormLiteralMember s p q v vf vg vr).trans
    ((Iff.of_eq (congrArg (Rt_truth_d L R ghNormLiteralMember) eq)).trans
      (gh_norm_literal_member Z real idx chart (vr b) yv (vr a)))
end

#print axioms gh_norm_named_edge
#print axioms gh_norm_named_bit
end UltimateL.Intro.RankMarker