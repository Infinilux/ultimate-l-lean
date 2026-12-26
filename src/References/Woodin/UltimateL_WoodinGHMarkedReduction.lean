import UltimateL_WoodinGHMarkedGraph

/-! Decoded real sets in the smaller collapse reduce continuously to
one trace of E. A single local UB certificate for that trace suffices. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Sealing.Reduction
variable {N : Structure.{0}} {D : N.Models ZF}
    {p : GhNameQueryData D} {q : GhNameQueryData Z} {e : FullMap N M}
    (c : GhHcComparison p q e)
include c

theorem gh_code_trace_read {E : N.Domain}
    (trace : ∀ x, N.mem x E ↔ N.mem x p.R ∧ M.mem (e.map x) q.E)
    (a b : N.Domain) : Rd_entry_d a b p.P ↔ N.mem a p.R ∧ N.mem b p.R ∧
      ∃ y, GhCodePair p.ω p.f p.g a b y ∧ N.mem y E := by
  rw [p.read]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun pair => ?_
  have yr := (p.real.2 y).mpr (fn0_function_l (ZF.modelsKP D) pair.1)
  have hit : N.mem y p.E ↔ M.mem (e.map y) q.E :=
    c.elem (.holds 0 : Kh_form_m 1) (fun _ => y) (fun _ => p.cover y yr)
  exact hit.trans ((and_iff_right yr).symm.trans (trace y).symm)

set_option maxHeartbeats 600000 in
theorem gh_marked_column_reduces {Y F : M.Domain} {U G B E : N.Domain}
    (counted : ∀ a, Kh_counted_d p.ω a → p.HC a)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP D)) p.ω p.f p.g)
    (choice : Rcc_d J q.ω q.R) (all : M.MemberSubset q.R Y)
    (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b q.P ↔ M.mem u v))
    (low : Wc_map_d p.R p.P U G) (bu : N.mem B U) (sub : N.MemberSubset B p.R)
    (mark : GhMarked Z q.ω q.R q.f q.g q.P)
    (trace : ∀ x, N.mem x E ↔ N.mem x p.R ∧ M.mem (e.map x) q.E) :
    Reduces (M := N) p.ω p.R B E := by
  obtain ⟨b,A,br,_,ba,read⟩ := gh_column_trace Z c counted idx choice all wf edge low bu sub
  obtain ⟨S,sec,red⟩ := gh_pair_section_reduces D p.real idx br (gh_code_trace_read Z c trace)
  apply reduces_trans D p.real _ red
  have fr := (p.real.2 p.f).mpr (fn0_function_l (ZF.modelsKP D) idx.fst)
  obtain ⟨h,m,hit⟩ := gh_pair_map D p.real idx fr
  refine ⟨h,m,fun x xr a ar xa => ?_⟩
  have pair : GhCodePair q.ω q.f q.g (e.map x) q.f (e.map a) := by
    rw [← c.omega,← c.fst,← c.snd]
    exact gh_code_pair_image D Z e (hit x a xa)
  have real := real_image Z e.inj e.full D p.real q.real xr
  rw [read,and_iff_right xr,sec,gh_hc_old_edge c ar br]
  exact (gh_marked_reads_real Z q.real choice all wf edge mark real pair ba).symm

#print axioms gh_code_trace_read
#print axioms gh_marked_column_reduces
end UltimateL.Intro.RankMarker
